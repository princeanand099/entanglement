/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerSOS

/-!
# Fast Pure-`Nat` Packed-Row SOS Positivity Engine

Replaces `IntTree` and `Int` arithmetic (neither of which is GMP-accelerated in Lean 4's kernel)
with pure `Nat` GMP-accelerated packed-row arithmetic (`Nat.add`, `Nat.sub`, `Nat.mul`, `Nat.div`,
`Nat.mod`, `Nat.shiftLeft`, `Nat.shiftRight`, `Nat.beq`, `Nat.ble`, `Nat.blt`).

All 92 (or 58) basis components are packed into a pair of `Nat`s `(accPos, accNeg)` in base `2^B_S`,
and each Gram row is computed in base `2^B_G` in `O(#terms)` GMP multiplications.
Uniqueness of base-`2^B` representation (with an explicit carry-free bound verified in `Nat`)
reduces the full matrix SOS identity to a single `Nat.beq` equality check.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace SymPower

/-! ### 1. Strict `Nat` Evaluation & Base-`2^B` Uniqueness -/

/-- Forces kernel reduction of `n : ℕ` to a literal before passing it to `f`,
preventing call-by-name zeta re-evaluation. Uses `Nat.add k 1` (never `Nat.succ k`)
so `whnf` reduces it to a pure GMP `Nat` literal for `reduce_nat`. -/
private def withNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.add k 1)

private lemma withNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : withNat n f = f n := by
  cases n <;> rfl

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_shiftLeft_eq (a b : ℕ) : Nat.shiftLeft a b = a * 2 ^ b := by
  change a <<< b = a * 2 ^ b; exact Nat.shiftLeft_eq a b
private lemma nat_shiftRight_eq (a b : ℕ) : Nat.shiftRight a b = a / 2 ^ b := by
  change a >>> b = a / 2 ^ b; exact Nat.shiftRight_eq_div_pow a b

private lemma sum_mul_pow_lt {N R : ℕ} (hR : 1 ≤ R) (f : ℕ → ℕ)
    (hf : ∀ i : ℕ, i < N → f i < R) :
    ∑ i ∈ Finset.range N, f i * R ^ i < R ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 : ∑ i ∈ Finset.range n, f i * R ^ i < R ^ n :=
      ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f n + 1 ≤ R := hf n (Nat.lt_succ_self n)
    calc (∑ i ∈ Finset.range n, f i * R ^ i) + f n * R ^ n
        < R ^ n + f n * R ^ n := Nat.add_lt_add_right h1 _
      _ = (f n + 1) * R ^ n := by ring
      _ ≤ R * R ^ n := Nat.mul_le_mul_right _ h2
      _ = R ^ n * R := by ring

private lemma div_pow_mod_sum_range {N R : ℕ} (hR : 1 ≤ R) (f : ℕ → ℕ)
    (hf : ∀ i : ℕ, i < N → f i < R) (k : ℕ) (hk : k < N) :
    ((∑ i ∈ Finset.range N, f i * R ^ i) / R ^ k) % R = f k := by
  have hsplit : ∑ i ∈ Finset.range N, f i * R ^ i =
      (∑ i ∈ Finset.range k, f i * R ^ i) +
      f k * R ^ k +
      (∑ j ∈ Finset.range (N - (k + 1)), f (k + 1 + j) * R ^ j) * R ^ (k + 1) := by
    have hN : k + 1 + (N - (k + 1)) = N := by omega
    conv_lhs => rw [← hN, Finset.sum_range_add, Finset.sum_range_succ]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [hsplit]
  have hlow : ∑ i ∈ Finset.range k, f i * R ^ i < R ^ k :=
    sum_mul_pow_lt hR f (fun i hi => hf i (by omega))
  have hRk_pos : 0 < R ^ k := Nat.pow_pos (by omega)
  have hrew : (∑ i ∈ Finset.range k, f i * R ^ i) + f k * R ^ k +
      (∑ j ∈ Finset.range (N - (k + 1)), f (k + 1 + j) * R ^ j) * R ^ (k + 1) =
      (∑ i ∈ Finset.range k, f i * R ^ i) +
      (f k + (∑ j ∈ Finset.range (N - (k + 1)), f (k + 1 + j) * R ^ j) * R) * R ^ k := by
    rw [pow_succ]; ring
  rw [hrew, Nat.add_mul_div_right _ _ hRk_pos, Nat.div_eq_of_lt hlow, zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hf k hk)]

private lemma div_pow_mod_sum_fin {N R : ℕ} (hR : 1 ≤ R) (f : Fin N → ℕ)
    (hf : ∀ c : Fin N, f c < R) (k : Fin N) :
    ((∑ c : Fin N, f c * R ^ c.1) / R ^ k.1) % R = f k := by
  let g : ℕ → ℕ := fun i => if h : i < N then f ⟨i, h⟩ else 0
  have hsum : ∑ c : Fin N, f c * R ^ c.1 = ∑ i ∈ Finset.range N, g i * R ^ i := by
    rw [Fin.sum_univ_eq_sum_range (fun i => g i * R ^ i)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [g, c.2]
  rw [hsum]
  have hg : ∀ i : ℕ, i < N → g i < R := fun i hi => by simp [g, hi, hf ⟨i, hi⟩]
  simpa [g, k.2] using div_pow_mod_sum_range hR g hg k.1 k.2

private lemma eq_of_sum_mul_pow_eq {N R : ℕ} (hR : 1 ≤ R) (f g : Fin N → ℕ)
    (hf : ∀ c : Fin N, f c < R) (hg : ∀ c : Fin N, g c < R)
    (heq : ∑ c : Fin N, f c * R ^ c.1 = ∑ c : Fin N, g c * R ^ c.1) :
    ∀ c : Fin N, f c = g c := by
  intro c
  rw [← div_pow_mod_sum_fin hR f hf c, ← div_pow_mod_sum_fin hR g hg c, heq]

/-! ### 2. Pure-`Nat` Packed Vector & Gram Row Engine -/

private def natListInRange (N : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (idx, _) :: rest => if Nat.ble (Nat.add idx 1) N then natListInRange N rest else false

private def natListSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (_, v) :: rest, acc => withNat (Nat.add acc v) fun acc' => natListSum rest acc'

private def natListCoeff (l : List (ℕ × ℕ)) (a : ℕ) : ℕ :=
  l.foldl (fun s p => if p.1 == a then s + p.2 else s) 0

private lemma natListCoeff_foldl_add (l : List (ℕ × ℕ)) (a init : ℕ) :
    l.foldl (fun s p => if p.1 == a then s + p.2 else s) init = init + natListCoeff l a := by
  induction l generalizing init with
  | nil => simp [natListCoeff]
  | cons p rest ih =>
    rcases p with ⟨x, nx⟩
    simp only [natListCoeff, List.foldl_cons]
    rw [ih, ih (if x == a then 0 + nx else 0)]
    split_ifs <;> omega

private lemma natListCoeff_cons (x nx : ℕ) (rest : List (ℕ × ℕ)) (a : ℕ) :
    natListCoeff ((x, nx) :: rest) a = (if x = a then nx else 0) + natListCoeff rest a := by
  calc natListCoeff ((x, nx) :: rest) a
      = rest.foldl (fun s p => if p.1 == a then s + p.2 else s) (if x == a then 0 + nx else 0) := rfl
    _ = (if x == a then 0 + nx else 0) + natListCoeff rest a := natListCoeff_foldl_add rest a _
    _ = (if x = a then nx else 0) + natListCoeff rest a := by
      by_cases hxa : x = a
      · rw [if_pos (beq_iff_eq.mpr hxa), if_pos hxa, zero_add]
      · rw [if_neg (by simp [beq_iff_eq, hxa]), if_neg hxa]

private lemma natListSum_eq (l : List (ℕ × ℕ)) (acc : ℕ) :
    natListSum l acc = acc + (l.map Prod.snd).sum := by
  induction l generalizing acc with
  | nil => simp [natListSum]
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    simp only [natListSum, withNat_eq, List.map_cons, List.sum_cons, ih]
    omega

private lemma natListCoeff_le_sum (l : List (ℕ × ℕ)) (a : ℕ) :
    natListCoeff l a ≤ (l.map Prod.snd).sum := by
  induction l with
  | nil => simp [natListCoeff]
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    rw [natListCoeff_cons, List.map_cons, List.sum_cons]
    split_ifs <;> omega

private def packNatList (B : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (idx, val) :: rest, acc =>
    withNat (Nat.add acc (Nat.shiftLeft val (Nat.mul B idx))) fun acc' =>
      packNatList B rest acc'

private lemma packNatList_eq {N B : ℕ} (l : List (ℕ × ℕ)) (acc : ℕ)
    (hrange : natListInRange N l = true) :
    packNatList B l acc = acc + ∑ c : Fin N, natListCoeff l c.1 * (2 ^ B) ^ c.1 := by
  induction l generalizing acc with
  | nil =>
    simp [packNatList, natListCoeff]
  | cons p rest ih =>
    rcases p with ⟨x, v⟩
    unfold natListInRange at hrange
    have hx : x < N := by
      by_cases hlt : Nat.ble (Nat.add x 1) N = true
      · exact Nat.le_of_ble_eq_true hlt
      · simp [hlt] at hrange
    have hrest : natListInRange N rest = true := by
      have hlt : Nat.ble (Nat.add x 1) N = true := Nat.ble_eq.mpr hx
      simpa [hlt] using hrange
    simp only [packNatList, withNat_eq, nat_add_eq, nat_mul_eq, ih _ hrest]
    simp_rw [natListCoeff_cons, add_mul, Finset.sum_add_distrib]
    have hsingle : ∑ c : Fin N, (if x = c.1 then v else 0) * (2 ^ B) ^ c.1 = v * (2 ^ B) ^ x := by
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro c _ hcx
        have hne : x ≠ c.1 := fun h => hcx (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsingle, nat_shiftLeft_eq, pow_mul]
    ring

private def strictPackTerms (N B_G R_G : ℕ) :
    List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) → ℕ → Bool × ℕ × List (ℕ × ℕ × ℕ)
  | [], gBound => (true, gBound, [])
  | (w, vP, vN) :: rest, gBound =>
    if natListInRange N vP && natListInRange N vN then
      withNat (natListSum vP 0) fun sP =>
      withNat (natListSum vN 0) fun sN =>
      if Nat.ble (Nat.add sP 1) R_G && Nat.ble (Nat.add sN 1) R_G then
        withNat (Nat.add sP sN) fun sTot =>
        withNat (Nat.add gBound (Nat.mul w (Nat.mul sTot sTot))) fun gBound' =>
        withNat (packNatList B_G vP 0) fun vp =>
        withNat (packNatList B_G vN 0) fun vn =>
          match strictPackTerms N B_G R_G rest gBound' with
          | (ok, gb, tail) => (ok, gb, (w, vp, vn) :: tail)
      else (false, 0, [])
    else (false, 0, [])

/-- Exact nonnegative positive/negative Gram matrix parts before subtraction. -/
private def gramPos (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) : ℕ :=
  terms.foldl (fun s (w, vP, vN) =>
    s + w * (natListCoeff vP a * natListCoeff vP b + natListCoeff vN a * natListCoeff vN b)) 0

private def gramNeg (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) : ℕ :=
  terms.foldl (fun s (w, vP, vN) =>
    s + w * (natListCoeff vP a * natListCoeff vN b + natListCoeff vN a * natListCoeff vP b)) 0

private lemma gramPos_foldl_add (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b init : ℕ) :
    terms.foldl (fun s (w, vP, vN) =>
      s + w * (natListCoeff vP a * natListCoeff vP b + natListCoeff vN a * natListCoeff vN b)) init =
    init + gramPos terms a b := by
  induction terms generalizing init with
  | nil => simp [gramPos]
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    simp only [gramPos, List.foldl_cons]
    rw [ih, ih (0 + _)]
    omega

private lemma gramNeg_foldl_add (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b init : ℕ) :
    terms.foldl (fun s (w, vP, vN) =>
      s + w * (natListCoeff vP a * natListCoeff vN b + natListCoeff vN a * natListCoeff vP b)) init =
    init + gramNeg terms a b := by
  induction terms generalizing init with
  | nil => simp [gramNeg]
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    simp only [gramNeg, List.foldl_cons]
    rw [ih, ih (0 + _)]
    omega

private lemma gramPos_cons (w : ℕ) (vP vN : List (ℕ × ℕ))
    (rest : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) :
    gramPos ((w, vP, vN) :: rest) a b =
    w * (natListCoeff vP a * natListCoeff vP b + natListCoeff vN a * natListCoeff vN b) +
      gramPos rest a b := by
  calc gramPos ((w, vP, vN) :: rest) a b
      = rest.foldl _ (0 + w * (natListCoeff vP a * natListCoeff vP b +
          natListCoeff vN a * natListCoeff vN b)) := rfl
    _ = _ := by rw [gramPos_foldl_add]; ring

private lemma gramNeg_cons (w : ℕ) (vP vN : List (ℕ × ℕ))
    (rest : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) :
    gramNeg ((w, vP, vN) :: rest) a b =
    w * (natListCoeff vP a * natListCoeff vN b + natListCoeff vN a * natListCoeff vP b) +
      gramNeg rest a b := by
  calc gramNeg ((w, vP, vN) :: rest) a b
      = rest.foldl _ (0 + w * (natListCoeff vP a * natListCoeff vN b +
          natListCoeff vN a * natListCoeff vP b)) := rfl
    _ = _ := by rw [gramNeg_foldl_add]; ring

private lemma gramPos_comm (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) :
    gramPos terms a b = gramPos terms b a := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    rw [gramPos_cons, gramPos_cons, ih]; ring

private lemma gramNeg_comm (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) :
    gramNeg terms a b = gramNeg terms b a := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    rw [gramNeg_cons, gramNeg_cons, ih]; ring

private def gramRowPacked (R_G shiftA : ℕ) : List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], rp, rn => (rp, rn)
  | (w, vp, vn) :: rest, rp, rn =>
    match Nat.mod (Nat.shiftRight vp shiftA) R_G with
    | 0 =>
      match Nat.mod (Nat.shiftRight vn shiftA) R_G with
      | 0 => gramRowPacked R_G shiftA rest rp rn
      | k2 + 1 =>
        withNat (Nat.mul w (Nat.add k2 1)) fun c2 =>
        withNat (Nat.add rp (Nat.mul c2 vn)) fun rp2 =>
        withNat (Nat.add rn (Nat.mul c2 vp)) fun rn2 =>
          gramRowPacked R_G shiftA rest rp2 rn2
    | k1 + 1 =>
      withNat (Nat.mul w (Nat.add k1 1)) fun c1 =>
      withNat (Nat.add rp (Nat.mul c1 vp)) fun rp1 =>
      withNat (Nat.add rn (Nat.mul c1 vn)) fun rn1 =>
        match Nat.mod (Nat.shiftRight vn shiftA) R_G with
        | 0 => gramRowPacked R_G shiftA rest rp1 rn1
        | k2 + 1 =>
          withNat (Nat.mul w (Nat.add k2 1)) fun c2 =>
          withNat (Nat.add rp1 (Nat.mul c2 vn)) fun rp2 =>
          withNat (Nat.add rn1 (Nat.mul c2 vp)) fun rn2 =>
            gramRowPacked R_G shiftA rest rp2 rn2

private lemma strictPackTerms_spec {N B_G : ℕ}
    (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (gBound : ℕ)
    (ok : Bool) (gb : ℕ) (packed : List (ℕ × ℕ × ℕ))
    (h : strictPackTerms N B_G (2 ^ B_G) terms gBound = (ok, gb, packed))
    (hok : ok = true) :
    (∀ a b : Fin N, gramPos terms a.1 b.1 ≤ gb - gBound ∧ gramNeg terms a.1 b.1 ≤ gb - gBound) ∧
    gBound ≤ gb ∧
    ∀ (a : Fin N) (rp0 rn0 : ℕ),
      gramRowPacked (2 ^ B_G) (B_G * a.1) packed rp0 rn0 =
      (rp0 + ∑ b : Fin N, gramPos terms a.1 b.1 * (2 ^ B_G) ^ b.1,
       rn0 + ∑ b : Fin N, gramNeg terms a.1 b.1 * (2 ^ B_G) ^ b.1) := by
  have hR : 1 ≤ 2 ^ B_G := Nat.one_le_two_pow
  induction terms generalizing gBound ok gb packed with
  | nil =>
    simp only [strictPackTerms, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    refine ⟨fun _ _ => by simp [gramPos, gramNeg], le_rfl, fun _ rp0 rn0 => ?_⟩
    simp [gramRowPacked, gramPos, gramNeg]
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    unfold strictPackTerms at h
    simp only [withNat_eq, nat_add_eq, nat_mul_eq] at h
    split_ifs at h with h1 h2
    · simp only [Bool.and_eq_true] at h1 h2
      have hP_lt : ∀ c : Fin N, natListCoeff vP c.1 < 2 ^ B_G := by
        intro c
        have hle := natListCoeff_le_sum vP c.1
        have hsum : natListSum vP 0 = (vP.map Prod.snd).sum := by rw [natListSum_eq, zero_add]
        have hlt := Nat.le_of_ble_eq_true h2.1
        omega
      have hN_lt : ∀ c : Fin N, natListCoeff vN c.1 < 2 ^ B_G := by
        intro c
        have hle := natListCoeff_le_sum vN c.1
        have hsum : natListSum vN 0 = (vN.map Prod.snd).sum := by rw [natListSum_eq, zero_add]
        have hlt := Nat.le_of_ble_eq_true h2.2
        omega
      let sTot := natListSum vP 0 + natListSum vN 0
      let gBound' := gBound + w * (sTot * sTot)
      let vp := packNatList B_G vP 0
      let vn := packNatList B_G vN 0
      have hvp : vp = ∑ b : Fin N, natListCoeff vP b.1 * (2 ^ B_G) ^ b.1 := by
        simpa [vp] using packNatList_eq (B := B_G) vP 0 h1.1
      have hvn : vn = ∑ b : Fin N, natListCoeff vN b.1 * (2 ^ B_G) ^ b.1 := by
        simpa [vn] using packNatList_eq (B := B_G) vN 0 h1.2
      generalize hrec : strictPackTerms N B_G (2 ^ B_G) rest gBound' = recRes at h
      rcases recRes with ⟨ok', gb', tail⟩
      simp only [Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      obtain ⟨hb_rest, hgb_le, hrow_rest⟩ := ih gBound' ok gb tail hrec hok
      have hgb_ge : gBound ≤ gb := le_trans (Nat.le_add_right _ _) hgb_le
      refine ⟨fun a b => ?_, hgb_ge, fun a rp0 rn0 => ?_⟩
      · obtain ⟨hp_r, hn_r⟩ := hb_rest a b
        have hcP_a : natListCoeff vP a.1 ≤ natListSum vP 0 := by
          rw [natListSum_eq, zero_add]; exact natListCoeff_le_sum vP a.1
        have hcP_b : natListCoeff vP b.1 ≤ natListSum vP 0 := by
          rw [natListSum_eq, zero_add]; exact natListCoeff_le_sum vP b.1
        have hcN_a : natListCoeff vN a.1 ≤ natListSum vN 0 := by
          rw [natListSum_eq, zero_add]; exact natListCoeff_le_sum vN a.1
        have hcN_b : natListCoeff vN b.1 ≤ natListSum vN 0 := by
          rw [natListSum_eq, zero_add]; exact natListCoeff_le_sum vN b.1
        have hprodP : natListCoeff vP a.1 * natListCoeff vP b.1 +
            natListCoeff vN a.1 * natListCoeff vN b.1 ≤ sTot * sTot := by
          have h1' : natListCoeff vP a.1 * natListCoeff vP b.1 ≤ natListSum vP 0 * natListSum vP 0 :=
            Nat.mul_le_mul hcP_a hcP_b
          have h2' : natListCoeff vN a.1 * natListCoeff vN b.1 ≤ natListSum vN 0 * natListSum vN 0 :=
            Nat.mul_le_mul hcN_a hcN_b
          have h3' : natListSum vP 0 * natListSum vP 0 + natListSum vN 0 * natListSum vN 0 ≤ sTot * sTot := by
            dsimp only [sTot]; nlinarith
          omega
        have hprodN : natListCoeff vP a.1 * natListCoeff vN b.1 +
            natListCoeff vN a.1 * natListCoeff vP b.1 ≤ sTot * sTot := by
          have h1' : natListCoeff vP a.1 * natListCoeff vN b.1 ≤ natListSum vP 0 * natListSum vN 0 :=
            Nat.mul_le_mul hcP_a hcN_b
          have h2' : natListCoeff vN a.1 * natListCoeff vP b.1 ≤ natListSum vN 0 * natListSum vP 0 :=
            Nat.mul_le_mul hcN_a hcP_b
          have h3' : natListSum vP 0 * natListSum vN 0 + natListSum vN 0 * natListSum vP 0 ≤ sTot * sTot := by
            dsimp only [sTot]; nlinarith
          omega
        have hwP : w * (natListCoeff vP a.1 * natListCoeff vP b.1 +
            natListCoeff vN a.1 * natListCoeff vN b.1) ≤ w * (sTot * sTot) :=
          Nat.mul_le_mul_left w hprodP
        have hwN : w * (natListCoeff vP a.1 * natListCoeff vN b.1 +
            natListCoeff vN a.1 * natListCoeff vP b.1) ≤ w * (sTot * sTot) :=
          Nat.mul_le_mul_left w hprodN
        rw [gramPos_cons, gramNeg_cons]
        dsimp only [gBound'] at hp_r hn_r hgb_le
        constructor <;> omega
      · have hvaP : Nat.mod (Nat.shiftRight vp (B_G * a.1)) (2 ^ B_G) = natListCoeff vP a.1 := by
          rw [nat_shiftRight_eq, pow_mul, hvp]
          exact div_pow_mod_sum_fin hR (fun b => natListCoeff vP b.1) hP_lt a
        have hvaN : Nat.mod (Nat.shiftRight vn (B_G * a.1)) (2 ^ B_G) = natListCoeff vN a.1 := by
          rw [nat_shiftRight_eq, pow_mul, hvn]
          exact div_pow_mod_sum_fin hR (fun b => natListCoeff vN b.1) hN_lt a
        have hstep : ∀ (x y rp rn : ℕ) (f : ℕ → ℕ → ℕ × ℕ),
            (match x with
              | 0 =>
                match y with
                | 0 => f rp rn
                | k2 + 1 =>
                  withNat (Nat.mul w (Nat.add k2 1)) fun c2 =>
                  withNat (Nat.add rp (Nat.mul c2 vn)) fun rp2 =>
                  withNat (Nat.add rn (Nat.mul c2 vp)) fun rn2 => f rp2 rn2
              | k1 + 1 =>
                withNat (Nat.mul w (Nat.add k1 1)) fun c1 =>
                withNat (Nat.add rp (Nat.mul c1 vp)) fun rp1 =>
                withNat (Nat.add rn (Nat.mul c1 vn)) fun rn1 =>
                  match y with
                  | 0 => f rp1 rn1
                  | k2 + 1 =>
                    withNat (Nat.mul w (Nat.add k2 1)) fun c2 =>
                    withNat (Nat.add rp1 (Nat.mul c2 vn)) fun rp2 =>
                    withNat (Nat.add rn1 (Nat.mul c2 vp)) fun rn2 => f rp2 rn2) =
            f (rp + w * x * vp + w * y * vn) (rn + w * x * vn + w * y * vp) := by
          intro x y rp rn f; cases x <;> cases y <;> simp [withNat_eq]
        simp only [gramRowPacked, hvaP, hvaN]
        rw [hstep (natListCoeff vP a.1) (natListCoeff vN a.1) rp0 rn0 (gramRowPacked (2 ^ B_G) (B_G * a.1) tail)]
        rw [hrow_rest a]
        simp only [Prod.mk.injEq]
        constructor
        · rw [hvp, hvn, Finset.mul_sum, Finset.mul_sum]
          simp_rw [gramPos_cons, add_mul, Finset.sum_add_distrib]
          have hcomb : ∑ b : Fin N, w * (natListCoeff vP a.1 * natListCoeff vP b.1 +
                natListCoeff vN a.1 * natListCoeff vN b.1) * (2 ^ B_G) ^ b.1 =
              (∑ b : Fin N, w * natListCoeff vP a.1 * (natListCoeff vP b.1 * (2 ^ B_G) ^ b.1)) +
              (∑ b : Fin N, w * natListCoeff vN a.1 * (natListCoeff vN b.1 * (2 ^ B_G) ^ b.1)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hcomb]; ring
        · rw [hvp, hvn, Finset.mul_sum, Finset.mul_sum]
          simp_rw [gramNeg_cons, add_mul, Finset.sum_add_distrib]
          have hcomb : ∑ b : Fin N, w * (natListCoeff vP a.1 * natListCoeff vN b.1 +
                natListCoeff vN a.1 * natListCoeff vP b.1) * (2 ^ B_G) ^ b.1 =
              (∑ b : Fin N, w * natListCoeff vP a.1 * (natListCoeff vN b.1 * (2 ^ B_G) ^ b.1)) +
              (∑ b : Fin N, w * natListCoeff vN a.1 * (natListCoeff vP b.1 * (2 ^ B_G) ^ b.1)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
          rw [hcomb]; ring
    · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩; exact absurd hok (by decide)
    · simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩; exact absurd hok (by decide)

/-! ### 3. Pure-`Nat` Multiplication Table Packing & Contraction -/

private def packMulSymAux {N : ℕ} (B_S : ℕ) (adj : Fin N → Fin N) :
    List (Fin N × ℤ) → ℕ → ℕ → Bool × ℕ × ℕ
  | [], acc, rowSum => (true, acc, rowSum)
  | (c, mc) :: rest, acc, rowSum =>
    match mc with
    | Int.ofNat m =>
      withNat (Nat.add acc (Nat.add (Nat.shiftLeft m (Nat.mul B_S c.1))
        (Nat.shiftLeft m (Nat.mul B_S (adj c).1)))) fun acc' =>
      withNat (Nat.add rowSum (Nat.shiftLeft m 1)) fun rowSum' =>
        packMulSymAux B_S adj rest acc' rowSum'
    | Int.negSucc _ => (false, 0, 0)

private def mulListCoeff {N : ℕ} (l : List (Fin N × ℤ)) (c : Fin N) : ℕ :=
  l.foldr (fun p acc => if p.1 = c then p.2.natAbs + acc else acc) 0

private lemma packMulSymAux_spec {N B_S : ℕ} (adj : Fin N → Fin N)
    (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (l : List (Fin N × ℤ)) (acc rowSum : ℕ)
    (ok : Bool) (outP outS : ℕ)
    (h : packMulSymAux B_S adj l acc rowSum = (ok, outP, outS)) (hok : ok = true) :
    (∀ p ∈ l, 0 ≤ p.2) ∧
    outP = acc + ∑ c : Fin N, (mulListCoeff l c + mulListCoeff l (adj c)) * (2 ^ B_S) ^ c.1 ∧
    outS = rowSum + ∑ c : Fin N, (mulListCoeff l c + mulListCoeff l (adj c)) := by
  induction l generalizing acc rowSum with
  | nil =>
    simp only [packMulSymAux, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    simp [mulListCoeff]
  | cons p rest ih =>
    rcases p with ⟨c0, mc⟩
    cases mc with
    | negSucc n =>
      simp only [packMulSymAux, Prod.mk.injEq] at h
      rcases h with ⟨rfl, _, _⟩
      exact absurd hok (by decide)
    | ofNat m =>
      simp only [packMulSymAux, withNat_eq, nat_add_eq, nat_mul_eq] at h
      obtain ⟨hnn, houtP, houtS⟩ := ih _ _ h
      refine ⟨?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact Int.natCast_nonneg m
        · exact hnn q hq'
      · rw [houtP]
        have hstep : ∀ c : Fin N,
            mulListCoeff ((c0, Int.ofNat m) :: rest) c =
            (if c0 = c then m else 0) + mulListCoeff rest c := fun c => by
          simp [mulListCoeff]
        simp_rw [hstep]
        have hsum1 : ∑ c : Fin N, (if c0 = c then m else 0) * (2 ^ B_S) ^ c.1 = m * (2 ^ B_S) ^ c0.1 := by
          rw [Finset.sum_eq_single c0]
          · simp
          · intro c _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsum2 : ∑ c : Fin N, (if c0 = adj c then m else 0) * (2 ^ B_S) ^ c.1 =
            m * (2 ^ B_S) ^ (adj c0).1 := by
          rw [Finset.sum_eq_single (adj c0)]
          · simp [hadj_inv]
          · intro c _ hne
            have hne' : c0 ≠ adj c := fun heq => hne (by rw [heq, hadj_inv])
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsplit : ∑ c : Fin N, ((if c0 = c then m else 0) + mulListCoeff rest c +
              ((if c0 = adj c then m else 0) + mulListCoeff rest (adj c))) * (2 ^ B_S) ^ c.1 =
            (∑ c : Fin N, (if c0 = c then m else 0) * (2 ^ B_S) ^ c.1) +
            (∑ c : Fin N, (if c0 = adj c then m else 0) * (2 ^ B_S) ^ c.1) +
            (∑ c : Fin N, (mulListCoeff rest c + mulListCoeff rest (adj c)) * (2 ^ B_S) ^ c.1) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hsplit, hsum1, hsum2, nat_shiftLeft_eq, nat_shiftLeft_eq, pow_mul, pow_mul]
        ring
      · rw [houtS]
        have hstep : ∀ c : Fin N,
            mulListCoeff ((c0, Int.ofNat m) :: rest) c =
            (if c0 = c then m else 0) + mulListCoeff rest c := fun c => by
          simp [mulListCoeff]
        simp_rw [hstep]
        have hsum1 : ∑ c : Fin N, (if c0 = c then m else 0) = m := by
          rw [Finset.sum_eq_single c0]
          · simp
          · intro c _ hne; simp [hne.symm]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsum2 : ∑ c : Fin N, (if c0 = adj c then m else 0) = m := by
          rw [Finset.sum_eq_single (adj c0)]
          · simp [hadj_inv]
          · intro c _ hne
            have hne' : c0 ≠ adj c := fun heq => hne (by rw [heq, hadj_inv])
            simp [hne']
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hsplit : ∑ c : Fin N, ((if c0 = c then m else 0) + mulListCoeff rest c +
              ((if c0 = adj c then m else 0) + mulListCoeff rest (adj c))) =
            (∑ c : Fin N, (if c0 = c then m else 0)) +
            (∑ c : Fin N, (if c0 = adj c then m else 0)) +
            (∑ c : Fin N, (mulListCoeff rest c + mulListCoeff rest (adj c))) := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by ring
        rw [hsplit, hsum1, hsum2, nat_shiftLeft_eq]
        ring

private lemma intLinComb_eq_sum_mulListCoeff {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (l : List (Fin N × ℤ)) (hnn : ∀ p ∈ l, 0 ≤ p.2) :
    intLinComb T l = ∑ c : Fin N, ((mulListCoeff l c : ℕ) : ℂ) • T c := by
  induction l with
  | nil => simp [intLinComb, mulListCoeff]
  | cons p rest ih =>
    rcases p with ⟨c0, mc⟩
    have hmc : 0 ≤ mc := hnn _ (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, 0 ≤ q.2 := fun q hq => hnn q (List.mem_cons_of_mem _ hq)
    simp only [intLinComb, List.foldr_cons, ih hrest]
    have hstep : ∀ c : Fin N,
        mulListCoeff ((c0, mc) :: rest) c = (if c0 = c then mc.natAbs else 0) + mulListCoeff rest c :=
      fun c => by simp [mulListCoeff]
    simp_rw [hstep, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single c0]
    · simp only [↓reduceIte]
      have hcast : ((mc.natAbs : ℕ) : ℂ) = (mc : ℂ) := by
        have h1 : (mc.natAbs : ℤ) = mc := Int.natAbs_of_nonneg hmc
        exact_mod_cast h1
      rw [hcast]
    · intro c _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

private def contractRow {N : ℕ} (B_G B_S R_G : ℕ) (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (a : Fin N) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | _, 0, _, _, accP, accN, bndP, bndN => (true, accP, accN, bndP, bndN)
  | bIdx, fuel + 1, rp, rn, accP, accN, bndP, bndN =>
    if hb : bIdx < N then
      withNat (Nat.mod rp R_G) fun gp =>
      withNat (Nat.mod rn R_G) fun gn =>
      withNat (Nat.shiftRight rp B_G) fun rp' =>
      withNat (Nat.shiftRight rn B_G) fun rn' =>
      if Nat.beq gp gn then
        contractRow B_G B_S R_G adj mulTable a (Nat.add bIdx 1) fuel rp' rn' accP accN bndP bndN
      else
        match packMulSymAux B_S adj (mulTable (adj a) ⟨bIdx, hb⟩) 0 0 with
        | (false, _, _) => (false, 0, 0, 0, 0)
        | (true, mPack, mSum) =>
          if Nat.ble gn gp then
            withNat (Nat.sub gp gn) fun diff =>
            withNat (if Nat.beq a.1 bIdx then diff else Nat.shiftLeft diff 1) fun fac =>
            withNat (Nat.add accP (Nat.mul fac mPack)) fun accP' =>
            withNat (Nat.add bndP (Nat.mul fac mSum)) fun bndP' =>
              contractRow B_G B_S R_G adj mulTable a (Nat.add bIdx 1) fuel rp' rn' accP' accN bndP' bndN
          else
            withNat (Nat.sub gn gp) fun diff =>
            withNat (if Nat.beq a.1 bIdx then diff else Nat.shiftLeft diff 1) fun fac =>
            withNat (Nat.add accN (Nat.mul fac mPack)) fun accN' =>
            withNat (Nat.add bndN (Nat.mul fac mSum)) fun bndN' =>
              contractRow B_G B_S R_G adj mulTable a (Nat.add bIdx 1) fuel rp' rn' accP accN' bndP bndN'
    else (true, accP, accN, bndP, bndN)

private def contractAll {N : ℕ} (B_G B_S R_G : ℕ) (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (packedTerms : List (ℕ × ℕ × ℕ)) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | _, 0, accP, accN, bndP, bndN => (true, accP, accN, bndP, bndN)
  | aIdx, fuel + 1, accP, accN, bndP, bndN =>
    if ha : aIdx < N then
      withNat (Nat.mul B_G aIdx) fun shiftA =>
      match gramRowPacked R_G shiftA packedTerms 0 0 with
      | (rp0, rn0) =>
        withNat (Nat.shiftRight rp0 shiftA) fun rp =>
        withNat (Nat.shiftRight rn0 shiftA) fun rn =>
        match contractRow B_G B_S R_G adj mulTable ⟨aIdx, ha⟩ aIdx (Nat.sub N aIdx) rp rn
            accP accN bndP bndN with
        | (false, _, _, _, _) => (false, 0, 0, 0, 0)
        | (true, accP', accN', bndP', bndN') =>
          contractAll B_G B_S R_G adj mulTable packedTerms (Nat.add aIdx 1) fuel
            accP' accN' bndP' bndN'
    else (true, accP, accN, bndP, bndN)

/-! ### 4. Target Packing & Full Checker -/

private def packTargetAux {N : ℕ} (B_S L : ℕ) (targetND : Fin N → ℤ × ℕ) :
    List (Fin N) → ℕ → ℕ → ℕ → ℕ → Bool × ℕ × ℕ × ℕ × ℕ
  | [], tP, tN, mP, mN => (true, tP, tN, mP, mN)
  | c :: rest, tP, tN, mP, mN =>
    let q := targetND c
    if Nat.beq (Nat.mod L q.2) 0 then
      withNat (Nat.div L q.2) fun mult =>
      match q.1 with
      | Int.ofNat m =>
        withNat (Nat.mul m mult) fun v =>
        withNat (Nat.add tP (Nat.shiftLeft v (Nat.mul B_S c.1))) fun tP' =>
        withNat (if Nat.ble mP v then v else mP) fun mP' =>
          packTargetAux B_S L targetND rest tP' tN mP' mN
      | Int.negSucc m =>
        withNat (Nat.mul (Nat.add m 1) mult) fun v =>
        withNat (Nat.add tN (Nat.shiftLeft v (Nat.mul B_S c.1))) fun tN' =>
        withNat (if Nat.ble mN v then v else mN) fun mN' =>
          packTargetAux B_S L targetND rest tP tN' mP mN'
    else (false, 0, 0, 0, 0)

/-- Fast pure-`Nat` GMP packed-row SOS checker. -/
def checkPackedNatSOS {N : ℕ}
    (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (intScaleDen commonDen B_G B_S : ℕ)
    (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (targetND : Fin N → ℤ × ℕ) : Bool :=
  withNat (Nat.shiftLeft 1 B_G) fun R_G =>
  withNat (Nat.shiftLeft 1 B_S) fun R_S =>
  match strictPackTerms N B_G R_G terms 0 with
  | (false, _, _) => false
  | (true, gramBound, packedTerms) =>
    if Nat.ble (Nat.add gramBound 1) R_G then
      match contractAll B_G B_S R_G adj mulTable packedTerms 0 N 0 0 0 0 with
      | (false, _, _, _, _) => false
      | (true, accP, accN, bndP, bndN) =>
        withNat (Nat.mul (Nat.mul 2 commonDen) intScaleDen) fun L =>
        match packTargetAux B_S L targetND (List.finRange N) 0 0 0 0 with
        | (false, _, _, _, _) => false
        | (true, tP, tN, mP, mN) =>
          Nat.ble (Nat.add (Nat.add bndP mN) 1) R_S &&
          Nat.ble (Nat.add (Nat.add bndN mP) 1) R_S &&
          Nat.beq (Nat.add accP tN) (Nat.add accN tP)
    else false

/-! ### 5. Soundness Proof -/

private def pairFacPos (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) : ℕ :=
  let gp := gramPos terms a b
  let gn := gramNeg terms a b
  if gn ≤ gp then (if a = b then gp - gn else 2 * (gp - gn)) else 0

private def pairFacNeg (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) : ℕ :=
  let gp := gramPos terms a b
  let gn := gramNeg terms a b
  if gn ≤ gp then 0 else (if a = b then gn - gp else 2 * (gn - gp))

private lemma pairFac_sub_eq (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (a b : ℕ) :
    ((pairFacPos terms a b : ℤ) - (pairFacNeg terms a b : ℤ)) =
    (if a = b then (1 : ℤ) else 2) * ((gramPos terms a b : ℤ) - (gramNeg terms a b : ℤ)) := by
  dsimp only [pairFacPos, pairFacNeg]
  by_cases hle : gramNeg terms a b ≤ gramPos terms a b
  · rw [if_pos hle, if_pos hle, Nat.cast_zero, sub_zero]
    split_ifs <;> push_cast [Nat.cast_sub hle] <;> ring
  · rw [if_neg hle, if_neg hle, Nat.cast_zero, zero_sub]
    have hlt : gramPos terms a b ≤ gramNeg terms a b := by omega
    split_ifs <;> push_cast [Nat.cast_sub hlt] <;> ring

private lemma contractRow_spec {N B_G B_S : ℕ}
    (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hbound : ∀ a b : Fin N, gramPos terms a.1 b.1 < 2 ^ B_G ∧ gramNeg terms a.1 b.1 < 2 ^ B_G)
    (a : Fin N) (bIdx fuel : ℕ) (hbf : bIdx + fuel ≤ N)
    (accP accN bndP bndN : ℕ)
    (ok : Bool) (outP outN outBP outBN : ℕ)
    (h : contractRow B_G B_S (2 ^ B_G) adj mulTable a bIdx fuel
      ((∑ b : Fin N, gramPos terms a.1 b.1 * (2 ^ B_G) ^ b.1) / (2 ^ B_G) ^ bIdx)
      ((∑ b : Fin N, gramNeg terms a.1 b.1 * (2 ^ B_G) ^ b.1) / (2 ^ B_G) ^ bIdx)
      accP accN bndP bndN = (ok, outP, outN, outBP, outBN))
    (hok : ok = true) :
    (∀ j : Fin fuel,
      let b : Fin N := ⟨bIdx + j.1, by omega⟩
      gramPos terms a.1 b.1 ≠ gramNeg terms a.1 b.1 →
      ∀ p ∈ mulTable (adj a) b, 0 ≤ p.2) ∧
    outP = accP + ∑ c : Fin N,
      (∑ j : Fin fuel,
        let b : Fin N := ⟨bIdx + j.1, by omega⟩
        pairFacPos terms a.1 b.1 *
          (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))) *
      (2 ^ B_S) ^ c.1 ∧
    outN = accN + ∑ c : Fin N,
      (∑ j : Fin fuel,
        let b : Fin N := ⟨bIdx + j.1, by omega⟩
        pairFacNeg terms a.1 b.1 *
          (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))) *
      (2 ^ B_S) ^ c.1 ∧
    (∀ c : Fin N,
      ∑ j : Fin fuel,
        let b : Fin N := ⟨bIdx + j.1, by omega⟩
        pairFacPos terms a.1 b.1 *
          (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c)) ≤
      outBP - bndP) ∧
    (∀ c : Fin N,
      ∑ j : Fin fuel,
        let b : Fin N := ⟨bIdx + j.1, by omega⟩
        pairFacNeg terms a.1 b.1 *
          (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c)) ≤
      outBN - bndN) ∧
    bndP ≤ outBP ∧ bndN ≤ outBN := by
  have hRG : 1 ≤ 2 ^ B_G := Nat.one_le_two_pow
  induction fuel generalizing bIdx accP accN bndP bndN with
  | zero =>
    simp only [contractRow, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
    refine ⟨fun j => Fin.elim0 j, by simp, by simp, fun _ => by simp, fun _ => by simp, le_rfl, le_rfl⟩
  | succ f ih =>
    have hb : bIdx < N := by omega
    let b0 : Fin N := ⟨bIdx, hb⟩
    have hgp : ((∑ b : Fin N, gramPos terms a.1 b.1 * (2 ^ B_G) ^ b.1) / (2 ^ B_G) ^ bIdx) % (2 ^ B_G) =
        gramPos terms a.1 b0.1 :=
      div_pow_mod_sum_fin hRG (fun b => gramPos terms a.1 b.1) (fun b => (hbound a b).1) b0
    have hgn : ((∑ b : Fin N, gramNeg terms a.1 b.1 * (2 ^ B_G) ^ b.1) / (2 ^ B_G) ^ bIdx) % (2 ^ B_G) =
        gramNeg terms a.1 b0.1 :=
      div_pow_mod_sum_fin hRG (fun b => gramNeg terms a.1 b.1) (fun b => (hbound a b).2) b0
    have hdivP : Nat.shiftRight ((∑ b : Fin N, gramPos terms a.1 b.1 * (2 ^ B_G) ^ b.1) / (2 ^ B_G) ^ bIdx) B_G =
        (∑ b : Fin N, gramPos terms a.1 b.1 * (2 ^ B_G) ^ b.1) / (2 ^ B_G) ^ (bIdx + 1) := by
      rw [nat_shiftRight_eq, Nat.div_div_eq_div_mul, ← pow_succ]
    have hdivN : Nat.shiftRight ((∑ b : Fin N, gramNeg terms a.1 b.1 * (2 ^ B_G) ^ b.1) / (2 ^ B_G) ^ bIdx) B_G =
        (∑ b : Fin N, gramNeg terms a.1 b.1 * (2 ^ B_G) ^ b.1) / (2 ^ B_G) ^ (bIdx + 1) := by
      rw [nat_shiftRight_eq, Nat.div_div_eq_div_mul, ← pow_succ]
    unfold contractRow at h
    simp only [dif_pos hb, withNat_eq, nat_add_eq, nat_sub_eq, nat_mul_eq, nat_mod_eq, hgp, hgn, hdivP, hdivN] at h
    by_cases hbeq : Nat.beq (gramPos terms a.1 b0.1) (gramNeg terms a.1 b0.1) = true
    · have heq : gramPos terms a.1 b0.1 = gramNeg terms a.1 b0.1 := Nat.eq_of_beq_eq_true hbeq
      rw [if_pos hbeq] at h
      obtain ⟨hnn_r, houtP, houtN, hbp_r, hbn_r, hbp_le, hbn_le⟩ :=
        ih (bIdx + 1) (by omega) accP accN bndP bndN h
      have hp0 : pairFacPos terms a.1 b0.1 = 0 := by simp [pairFacPos, heq]
      have hn0 : pairFacNeg terms a.1 b0.1 = 0 := by simp [pairFacNeg, heq]
      refine ⟨?_, ?_, ?_, ?_, ?_, hbp_le, hbn_le⟩
      · intro j hne
        cases j using Fin.cases with
        | zero => exact absurd heq hne
        | succ j' =>
          have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
            ext; dsimp only; omega
          rw [hidx] at hne ⊢
          exact hnn_r j' hne
      · rw [houtP]; congr 1; refine Finset.sum_congr rfl fun c _ => ?_; congr 1
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, hp0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
          ext; dsimp only; omega
        simp only [Fin.val_succ, hidx]
      · rw [houtN]; congr 1; refine Finset.sum_congr rfl fun c _ => ?_; congr 1
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, hn0, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
          ext; dsimp only; omega
        simp only [Fin.val_succ, hidx]
      · intro c
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, hp0, zero_mul, zero_add]
        convert hbp_r c using 1
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
          ext; dsimp only; omega
        simp only [Fin.val_succ, hidx]
      · intro c
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero, hn0, zero_mul, zero_add]
        convert hbn_r c using 1
        refine Finset.sum_congr rfl fun j' _ => ?_
        have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
          ext; dsimp only; omega
        simp only [Fin.val_succ, hidx]
    · rw [if_neg hbeq] at h
      generalize hpk : packMulSymAux B_S adj (mulTable (adj a) b0) 0 0 = pkRes at h
      rcases pkRes with ⟨okPk, mPack, mSum⟩
      cases okPk with
      | false =>
        dsimp only at h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _, _, _⟩; exact absurd hok (by decide)
      | true =>
        dsimp only at h
        obtain ⟨hnn0, hmPack, hmSum⟩ := packMulSymAux_spec adj hadj_inv _ 0 0 true mPack mSum hpk rfl
        rw [zero_add] at hmPack hmSum
        have hrow_le : ∀ c : Fin N,
            mulListCoeff (mulTable (adj a) b0) c + mulListCoeff (mulTable (adj a) b0) (adj c) ≤ mSum := by
          intro c; rw [hmSum]
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
        by_cases hble : Nat.ble (gramNeg terms a.1 b0.1) (gramPos terms a.1 b0.1) = true
        · have hle : gramNeg terms a.1 b0.1 ≤ gramPos terms a.1 b0.1 := Nat.le_of_ble_eq_true hble
          rw [if_pos hble] at h
          let fac := if Nat.beq a.1 bIdx then gramPos terms a.1 b0.1 - gramNeg terms a.1 b0.1
                     else Nat.shiftLeft (gramPos terms a.1 b0.1 - gramNeg terms a.1 b0.1) 1
          have hfac : fac = pairFacPos terms a.1 b0.1 := by
            dsimp only [fac, pairFacPos]
            rw [if_pos hle]
            by_cases hab : a.1 = bIdx
            · rw [if_pos (Nat.beq_eq.mpr hab), if_pos hab]
            · rw [if_neg (by intro he; exact hab (Nat.eq_of_beq_eq_true he)), if_neg hab,
                nat_shiftLeft_eq]; ring
          have hn0 : pairFacNeg terms a.1 b0.1 = 0 := by simp [pairFacNeg, hle]
          obtain ⟨hnn_r, houtP, houtN, hbp_r, hbn_r, hbp_le, hbn_le⟩ :=
            ih (bIdx + 1) (by omega) (accP + fac * mPack) accN (bndP + fac * mSum) bndN h
          refine ⟨?_, ?_, ?_, ?_, ?_, le_trans (Nat.le_add_right _ _) hbp_le, hbn_le⟩
          · intro j hne
            cases j using Fin.cases with
            | zero => exact hnn0
            | succ j' =>
              have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
                ext; dsimp only; omega
              rw [hidx] at hne ⊢; exact hnn_r j' hne
          · rw [houtP, hmPack, Finset.mul_sum, add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Fin.sum_univ_succ, add_mul]
            simp only [Fin.val_zero, add_zero, ← hfac, mul_assoc]
            congr 2
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
              ext; dsimp only; omega
            simp only [Fin.val_succ, hidx]
          · rw [houtN]; congr 1; refine Finset.sum_congr rfl fun c _ => ?_; congr 1
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, add_zero, hn0, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
              ext; dsimp only; omega
            simp only [Fin.val_succ, hidx]
          · intro c
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, add_zero, ← hfac]
            have h1 : fac * (mulListCoeff (mulTable (adj a) b0) c +
                mulListCoeff (mulTable (adj a) b0) (adj c)) ≤ fac * mSum :=
              Nat.mul_le_mul_left fac (hrow_le c)
            have h2 := hbp_r c
            have hconv : ∑ j' : Fin f,
                pairFacPos terms a.1 (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N).1 *
                  (mulListCoeff (mulTable (adj a) ⟨bIdx + (j'.1 + 1), by omega⟩) c +
                   mulListCoeff (mulTable (adj a) ⟨bIdx + (j'.1 + 1), by omega⟩) (adj c)) ≤
                outBP - (bndP + fac * mSum) := by
              convert h2 using 1
              refine Finset.sum_congr rfl fun j' _ => ?_
              have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
                ext; dsimp only; omega
              simp only [hidx]
            simp only [Fin.val_succ]
            omega
          · intro c
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, add_zero, hn0, zero_mul, zero_add]
            convert hbn_r c using 1
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
              ext; dsimp only; omega
            simp only [Fin.val_succ, hidx]
        · have hnotle : ¬ gramNeg terms a.1 b0.1 ≤ gramPos terms a.1 b0.1 :=
            fun hle => hble (Nat.ble_eq.mpr hle)
          rw [if_neg hble] at h
          let fac := if Nat.beq a.1 bIdx then gramNeg terms a.1 b0.1 - gramPos terms a.1 b0.1
                     else Nat.shiftLeft (gramNeg terms a.1 b0.1 - gramPos terms a.1 b0.1) 1
          have hfac : fac = pairFacNeg terms a.1 b0.1 := by
            dsimp only [fac, pairFacNeg]
            rw [if_neg hnotle]
            by_cases hab : a.1 = bIdx
            · rw [if_pos (Nat.beq_eq.mpr hab), if_pos hab]
            · rw [if_neg (by intro he; exact hab (Nat.eq_of_beq_eq_true he)), if_neg hab,
                nat_shiftLeft_eq]; ring
          have hp0 : pairFacPos terms a.1 b0.1 = 0 := by simp [pairFacPos, hnotle]
          obtain ⟨hnn_r, houtP, houtN, hbp_r, hbn_r, hbp_le, hbn_le⟩ :=
            ih (bIdx + 1) (by omega) accP (accN + fac * mPack) bndP (bndN + fac * mSum) h
          refine ⟨?_, ?_, ?_, ?_, ?_, hbp_le, le_trans (Nat.le_add_right _ _) hbn_le⟩
          · intro j hne
            cases j using Fin.cases with
            | zero => exact hnn0
            | succ j' =>
              have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
                ext; dsimp only; omega
              rw [hidx] at hne ⊢; exact hnn_r j' hne
          · rw [houtP]; congr 1; refine Finset.sum_congr rfl fun c _ => ?_; congr 1
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, add_zero, hp0, zero_mul, zero_add]
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
              ext; dsimp only; omega
            simp only [Fin.val_succ, hidx]
          · rw [houtN, hmPack, Finset.mul_sum, add_assoc]
            congr 1
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Fin.sum_univ_succ, add_mul]
            simp only [Fin.val_zero, add_zero, ← hfac, mul_assoc]
            congr 2
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
              ext; dsimp only; omega
            simp only [Fin.val_succ, hidx]
          · intro c
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, add_zero, hp0, zero_mul, zero_add]
            convert hbp_r c using 1
            refine Finset.sum_congr rfl fun j' _ => ?_
            have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
              ext; dsimp only; omega
            simp only [Fin.val_succ, hidx]
          · intro c
            rw [Fin.sum_univ_succ]
            simp only [Fin.val_zero, add_zero, ← hfac]
            have h1 : fac * (mulListCoeff (mulTable (adj a) b0) c +
                mulListCoeff (mulTable (adj a) b0) (adj c)) ≤ fac * mSum :=
              Nat.mul_le_mul_left fac (hrow_le c)
            have h2 := hbn_r c
            have hconv : ∑ j' : Fin f,
                pairFacNeg terms a.1 (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N).1 *
                  (mulListCoeff (mulTable (adj a) ⟨bIdx + (j'.1 + 1), by omega⟩) c +
                   mulListCoeff (mulTable (adj a) ⟨bIdx + (j'.1 + 1), by omega⟩) (adj c)) ≤
                outBN - (bndN + fac * mSum) := by
              convert h2 using 1
              refine Finset.sum_congr rfl fun j' _ => ?_
              have hidx : (⟨bIdx + (j'.1 + 1), by omega⟩ : Fin N) = ⟨bIdx + 1 + j'.1, by omega⟩ := by
                ext; dsimp only; omega
              simp only [hidx]
            simp only [Fin.val_succ]
            omega

private lemma contractAll_spec {N B_G B_S : ℕ}
    (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (packedTerms : List (ℕ × ℕ × ℕ))
    (hbound : ∀ a b : Fin N, gramPos terms a.1 b.1 < 2 ^ B_G ∧ gramNeg terms a.1 b.1 < 2 ^ B_G)
    (hrow : ∀ (a : Fin N) (rp0 rn0 : ℕ),
      gramRowPacked (2 ^ B_G) (B_G * a.1) packedTerms rp0 rn0 =
      (rp0 + ∑ b : Fin N, gramPos terms a.1 b.1 * (2 ^ B_G) ^ b.1,
       rn0 + ∑ b : Fin N, gramNeg terms a.1 b.1 * (2 ^ B_G) ^ b.1))
    (aIdx fuel : ℕ) (haf : aIdx + fuel ≤ N)
    (accP accN bndP bndN : ℕ)
    (ok : Bool) (outP outN outBP outBN : ℕ)
    (h : contractAll B_G B_S (2 ^ B_G) adj mulTable packedTerms aIdx fuel accP accN bndP bndN =
      (ok, outP, outN, outBP, outBN))
    (hok : ok = true) :
    (∀ i : Fin fuel, ∀ b : Fin N,
      let a : Fin N := ⟨aIdx + i.1, by omega⟩
      a.1 ≤ b.1 → gramPos terms a.1 b.1 ≠ gramNeg terms a.1 b.1 →
      ∀ p ∈ mulTable (adj a) b, 0 ≤ p.2) ∧
    outP = accP + ∑ c : Fin N,
      (∑ i : Fin fuel,
        let a : Fin N := ⟨aIdx + i.1, by omega⟩
        ∑ b : Fin N, if a.1 ≤ b.1 then
          pairFacPos terms a.1 b.1 *
            (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))
        else 0) * (2 ^ B_S) ^ c.1 ∧
    outN = accN + ∑ c : Fin N,
      (∑ i : Fin fuel,
        let a : Fin N := ⟨aIdx + i.1, by omega⟩
        ∑ b : Fin N, if a.1 ≤ b.1 then
          pairFacNeg terms a.1 b.1 *
            (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))
        else 0) * (2 ^ B_S) ^ c.1 ∧
    (∀ c : Fin N,
      ∑ i : Fin fuel,
        let a : Fin N := ⟨aIdx + i.1, by omega⟩
        ∑ b : Fin N, if a.1 ≤ b.1 then
          pairFacPos terms a.1 b.1 *
            (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))
        else 0 ≤ outBP - bndP) ∧
    (∀ c : Fin N,
      ∑ i : Fin fuel,
        let a : Fin N := ⟨aIdx + i.1, by omega⟩
        ∑ b : Fin N, if a.1 ≤ b.1 then
          pairFacNeg terms a.1 b.1 *
            (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))
        else 0 ≤ outBN - bndN) ∧
    bndP ≤ outBP ∧ bndN ≤ outBN := by
  have hsum_sub : ∀ (a : Fin N) (f : Fin N → ℕ),
      ∑ j : Fin (N - a.1), f ⟨a.1 + j.1, by omega⟩ = ∑ b : Fin N, if a.1 ≤ b.1 then f b else 0 := by
    intro a f
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (j : Fin (N - a.1)) _ => (⟨a.1 + j.1, by omega⟩ : Fin N)) ?_ ?_ ?_ ?_
    · intro j _; simp [Fin.le_def]
    · intro j1 _ j2 _ heq; ext; have := congrArg Fin.val heq; dsimp only at this; omega
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
      refine ⟨⟨b.1 - a.1, by omega⟩, Finset.mem_univ _, ?_⟩
      ext; dsimp only; omega
    · intro _ _; rfl
  induction fuel generalizing aIdx accP accN bndP bndN with
  | zero =>
    simp only [contractAll, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
    refine ⟨fun i => Fin.elim0 i, by simp, by simp, fun _ => by simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le], fun _ => by simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.zero_le], le_rfl, le_rfl⟩
  | succ f ih =>
    have ha : aIdx < N := by omega
    let a0 : Fin N := ⟨aIdx, ha⟩
    unfold contractAll at h
    simp only [dif_pos ha, withNat_eq, nat_add_eq, nat_sub_eq, nat_mul_eq] at h
    have hrow0 := hrow a0 0 0
    simp only [a0, zero_add] at hrow0
    rw [hrow0] at h
    dsimp only at h
    simp only [nat_shiftRight_eq, pow_mul] at h
    generalize hcr : contractRow B_G B_S (2 ^ B_G) adj mulTable a0 aIdx (N - aIdx) _ _ accP accN bndP bndN = crRes at h
    rcases crRes with ⟨okCr, accP', accN', bndP', bndN'⟩
    cases okCr with
    | false =>
      dsimp only at h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _, _, _⟩; exact absurd hok (by decide)
    | true =>
      dsimp only at h
      obtain ⟨hnn0, hP0, hN0, hBP0, hBN0, hbp_le0, hbn_le0⟩ :=
        contractRow_spec adj hadj_inv mulTable terms hbound a0 aIdx (N - aIdx) (by omega)
          accP accN bndP bndN true accP' accN' bndP' bndN' hcr rfl
      obtain ⟨hnn_r, hP_r, hN_r, hBP_r, hBN_r, hbp_ler, hbn_ler⟩ :=
        ih (aIdx + 1) (by omega) accP' accN' bndP' bndN' h
      refine ⟨?_, ?_, ?_, ?_, ?_, le_trans hbp_le0 hbp_ler, le_trans hbn_le0 hbn_ler⟩
      · intro i b hab hne
        cases i using Fin.cases with
        | zero =>
          have hsub : b = ⟨aIdx + (b.1 - aIdx), by omega⟩ := by ext; dsimp only at hab ⊢; omega
          rw [hsub] at hne ⊢
          exact hnn0 ⟨b.1 - aIdx, by omega⟩ hne
        | succ i' =>
          have hidx : (⟨aIdx + (i'.1 + 1), by omega⟩ : Fin N) = ⟨aIdx + 1 + i'.1, by omega⟩ := by
            ext; dsimp only; omega
          simp only [Fin.val_succ] at hab hne ⊢
          rw [hidx] at hab hne ⊢
          exact hnn_r i' b hab hne
      · rw [hP_r, hP0, add_assoc]
        congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← add_mul, Fin.sum_univ_succ]
        congr 1
        simp only [Fin.val_zero, add_zero]
        rw [hsum_sub a0]
        congr 1
        refine Finset.sum_congr rfl fun i' _ => ?_
        have hidx : (⟨aIdx + (i'.1 + 1), by omega⟩ : Fin N) = ⟨aIdx + 1 + i'.1, by omega⟩ := by
          ext; dsimp only; omega
        simp only [Fin.val_succ, hidx]
      · rw [hN_r, hN0, add_assoc]
        congr 1; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [← add_mul, Fin.sum_univ_succ]
        congr 1
        simp only [Fin.val_zero, add_zero]
        rw [hsum_sub a0]
        congr 1
        refine Finset.sum_congr rfl fun i' _ => ?_
        have hidx : (⟨aIdx + (i'.1 + 1), by omega⟩ : Fin N) = ⟨aIdx + 1 + i'.1, by omega⟩ := by
          ext; dsimp only; omega
        simp only [Fin.val_succ, hidx]
      · intro c
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero]
        have h1 : (∑ b : Fin N, if a0.1 ≤ b.1 then
            pairFacPos terms a0.1 b.1 *
              (mulListCoeff (mulTable (adj a0) b) c + mulListCoeff (mulTable (adj a0) b) (adj c))
          else 0) ≤ bndP' - bndP := by
          rw [← hsum_sub a0]; exact hBP0 c
        have h2 := hBP_r c
        have hconv : (∑ i' : Fin f,
            let a : Fin N := ⟨aIdx + (i'.1 + 1), by omega⟩
            ∑ b : Fin N, if a.1 ≤ b.1 then
              pairFacPos terms a.1 b.1 *
                (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))
            else 0) ≤ outBP - bndP' := by
          convert h2 using 1
          refine Finset.sum_congr rfl fun i' _ => ?_
          have hidx : (⟨aIdx + (i'.1 + 1), by omega⟩ : Fin N) = ⟨aIdx + 1 + i'.1, by omega⟩ := by
            ext; dsimp only; omega
          simp only [hidx]
        simp only [Fin.val_succ]
        omega
      · intro c
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, add_zero]
        have h1 : (∑ b : Fin N, if a0.1 ≤ b.1 then
            pairFacNeg terms a0.1 b.1 *
              (mulListCoeff (mulTable (adj a0) b) c + mulListCoeff (mulTable (adj a0) b) (adj c))
          else 0) ≤ bndN' - bndN := by
          rw [← hsum_sub a0]; exact hBN0 c
        have h2 := hBN_r c
        have hconv : (∑ i' : Fin f,
            let a : Fin N := ⟨aIdx + (i'.1 + 1), by omega⟩
            ∑ b : Fin N, if a.1 ≤ b.1 then
              pairFacNeg terms a.1 b.1 *
                (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))
            else 0) ≤ outBN - bndN' := by
          convert h2 using 1
          refine Finset.sum_congr rfl fun i' _ => ?_
          have hidx : (⟨aIdx + (i'.1 + 1), by omega⟩ : Fin N) = ⟨aIdx + 1 + i'.1, by omega⟩ := by
            ext; dsimp only; omega
          simp only [hidx]
        simp only [Fin.val_succ]
        omega

private def targetPosCoeff {N : ℕ} (L : ℕ) (targetND : Fin N → ℤ × ℕ) (c : Fin N) : ℕ :=
  match (targetND c).1 with
  | Int.ofNat m => m * (L / (targetND c).2)
  | Int.negSucc _ => 0

private def targetNegCoeff {N : ℕ} (L : ℕ) (targetND : Fin N → ℤ × ℕ) (c : Fin N) : ℕ :=
  match (targetND c).1 with
  | Int.ofNat _ => 0
  | Int.negSucc m => (m + 1) * (L / (targetND c).2)

private lemma packTargetAux_spec {N B_S L : ℕ} (targetND : Fin N → ℤ × ℕ)
    (l : List (Fin N)) (hnodup : l.Nodup) (tP tN mP mN : ℕ)
    (ok : Bool) (outP outN outMP outMN : ℕ)
    (h : packTargetAux B_S L targetND l tP tN mP mN = (ok, outP, outN, outMP, outMN))
    (hok : ok = true) :
    (∀ c ∈ l, (targetND c).2 ∣ L) ∧
    outP = tP + ∑ c ∈ l.toFinset, targetPosCoeff L targetND c * (2 ^ B_S) ^ c.1 ∧
    outN = tN + ∑ c ∈ l.toFinset, targetNegCoeff L targetND c * (2 ^ B_S) ^ c.1 ∧
    (∀ c ∈ l, targetPosCoeff L targetND c ≤ outMP) ∧
    (∀ c ∈ l, targetNegCoeff L targetND c ≤ outMN) ∧
    mP ≤ outMP ∧ mN ≤ outMN := by
  induction l generalizing tP tN mP mN with
  | nil =>
    simp only [packTargetAux, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl, rfl, rfl⟩
    simp
  | cons c0 rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    unfold packTargetAux at h
    simp only [withNat_eq, nat_add_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at h
    by_cases hmod : Nat.beq (L % (targetND c0).2) 0 = true
    · have hdvd0 : (targetND c0).2 ∣ L := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hmod)
      rw [if_pos hmod] at h
      have hfinset : (c0 :: rest).toFinset = insert c0 rest.toFinset := by
        ext x; simp
      have hnotmem_fs : c0 ∉ rest.toFinset := by simpa using hnotmem
      cases hnum : (targetND c0).1 with
      | ofNat m =>
        rw [hnum] at h; dsimp only at h
        let v := m * (L / (targetND c0).2)
        let mP' := if Nat.ble mP v then v else mP
        have hmP_le : mP ≤ mP' := by
          dsimp only [mP']; split_ifs with hble
          · exact Nat.le_of_ble_eq_true hble
          · exact le_rfl
        have hv_le : v ≤ mP' := by
          dsimp only [mP']; split_ifs with hble
          · exact le_rfl
          · have : ¬ mP ≤ v := fun hle => hble (Nat.ble_eq.mpr hle); omega
        obtain ⟨hdvd_r, hP_r, hN_r, hmp_r, hmn_r, hmp_le, hmn_le⟩ :=
          ih hnodup' (tP + Nat.shiftLeft v (B_S * c0.1)) tN mP' mN h
        have hpos0 : targetPosCoeff L targetND c0 = v := by simp [targetPosCoeff, hnum, v]
        have hneg0 : targetNegCoeff L targetND c0 = 0 := by simp [targetNegCoeff, hnum]
        refine ⟨?_, ?_, ?_, ?_, ?_, le_trans hmP_le hmp_le, hmn_le⟩
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exacts [hdvd0, hdvd_r c hc']
        · rw [hP_r, hfinset, Finset.sum_insert hnotmem_fs, hpos0, nat_shiftLeft_eq, pow_mul]; ring
        · rw [hN_r, hfinset, Finset.sum_insert hnotmem_fs, hneg0, zero_mul, zero_add]
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · rw [hpos0]; exact le_trans hv_le hmp_le
          · exact hmp_r c hc'
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · rw [hneg0]; exact Nat.zero_le _
          · exact hmn_r c hc'
      | negSucc m =>
        rw [hnum] at h; dsimp only at h
        let v := (m + 1) * (L / (targetND c0).2)
        let mN' := if Nat.ble mN v then v else mN
        have hmN_le : mN ≤ mN' := by
          dsimp only [mN']; split_ifs with hble
          · exact Nat.le_of_ble_eq_true hble
          · exact le_rfl
        have hv_le : v ≤ mN' := by
          dsimp only [mN']; split_ifs with hble
          · exact le_rfl
          · have : ¬ mN ≤ v := fun hle => hble (Nat.ble_eq.mpr hle); omega
        obtain ⟨hdvd_r, hP_r, hN_r, hmp_r, hmn_r, hmp_le, hmn_le⟩ :=
          ih hnodup' tP (tN + Nat.shiftLeft v (B_S * c0.1)) mP mN' h
        have hpos0 : targetPosCoeff L targetND c0 = 0 := by simp [targetPosCoeff, hnum]
        have hneg0 : targetNegCoeff L targetND c0 = v := by simp [targetNegCoeff, hnum, v]
        refine ⟨?_, ?_, ?_, ?_, ?_, hmp_le, le_trans hmN_le hmn_le⟩
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'; exacts [hdvd0, hdvd_r c hc']
        · rw [hP_r, hfinset, Finset.sum_insert hnotmem_fs, hpos0, zero_mul, zero_add]
        · rw [hN_r, hfinset, Finset.sum_insert hnotmem_fs, hneg0, nat_shiftLeft_eq, pow_mul]; ring
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · rw [hpos0]; exact Nat.zero_le _
          · exact hmp_r c hc'
        · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
          · rw [hneg0]; exact le_trans hv_le hmn_le
          · exact hmn_r c hc'
    · rw [if_neg hmod] at h
      simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _, _, _⟩; exact absurd hok (by decide)

/-- Main fast packed-`Nat` SOS positivity theorem: proves `(∑ c, target c • T c).PosSemidef`
from a single pure-`Nat` GMP `checkPackedNatSOS ... = true` kernel check. -/
theorem linComb_posSemidef_of_packedNatSOS {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (intScale : ℚ) (intScaleDen : ℕ) (hintDen_pos : 0 < intScaleDen)
    (hintScale_eq : intScale = 1 / (intScaleDen : ℚ))
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (commonDen B_G B_S : ℕ) (hden : 0 < commonDen)
    (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (targetND : Fin N → ℤ × ℕ)
    (htarget_pos : ∀ c : Fin N, 0 < (targetND c).2)
    (target : Fin N → ℚ)
    (htarget_eq : ∀ c : Fin N, target c = ((targetND c).1 : ℚ) / ((targetND c).2 : ℚ))
    (hmatch : checkPackedNatSOS adj mulTable intScaleDen commonDen B_G B_S terms targetND = true) :
    (∑ c : Fin N, ((target c : ℚ) : ℂ) • T c).PosSemidef := by
  have hRG_eq : Nat.shiftLeft 1 B_G = 2 ^ B_G := by rw [nat_shiftLeft_eq, one_mul]
  have hRS_eq : Nat.shiftLeft 1 B_S = 2 ^ B_S := by rw [nat_shiftLeft_eq, one_mul]
  have hRS_ge : 1 ≤ 2 ^ B_S := Nat.one_le_two_pow
  unfold checkPackedNatSOS at hmatch
  simp only [withNat_eq, nat_add_eq, nat_mul_eq, hRG_eq, hRS_eq] at hmatch
  generalize hsp : strictPackTerms N B_G (2 ^ B_G) terms 0 = spRes at hmatch
  rcases spRes with ⟨okSp, gramBound, packedTerms⟩
  cases okSp with
  | false => dsimp only at hmatch; exact absurd hmatch (by decide)
  | true =>
    dsimp only at hmatch
    by_cases hgb : Nat.ble (gramBound + 1) (2 ^ B_G) = true
    · rw [if_pos hgb] at hmatch
      have hgb_lt : gramBound < 2 ^ B_G := Nat.le_of_ble_eq_true hgb
      obtain ⟨hgram_le, _, hrow⟩ := strictPackTerms_spec terms 0 true gramBound packedTerms hsp rfl
      have hgram_lt : ∀ a b : Fin N, gramPos terms a.1 b.1 < 2 ^ B_G ∧ gramNeg terms a.1 b.1 < 2 ^ B_G :=
        fun a b => ⟨lt_of_le_of_lt (by simpa using (hgram_le a b).1) hgb_lt,
                    lt_of_le_of_lt (by simpa using (hgram_le a b).2) hgb_lt⟩
      generalize hca : contractAll B_G B_S (2 ^ B_G) adj mulTable packedTerms 0 N 0 0 0 0 = caRes at hmatch
      rcases caRes with ⟨okCa, accP, accN, bndP, bndN⟩
      cases okCa with
      | false => dsimp only at hmatch; exact absurd hmatch (by decide)
      | true =>
        dsimp only at hmatch
        obtain ⟨hnn_mul, haccP, haccN, hbP_le, hbN_le, _, _⟩ :=
          contractAll_spec adj hadj_inv mulTable terms packedTerms hgram_lt hrow 0 N (by omega)
            0 0 0 0 true accP accN bndP bndN hca rfl
        let L := 2 * commonDen * intScaleDen
        generalize hpt : packTargetAux B_S L targetND (List.finRange N) 0 0 0 0 = ptRes at hmatch
        rcases ptRes with ⟨okPt, tP, tN, mP, mN⟩
        cases okPt with
        | false => dsimp only at hmatch; exact absurd hmatch (by decide)
        | true =>
          dsimp only at hmatch
          obtain ⟨hdvd_L, htP, htN, hmP_le, hmN_le, _, _⟩ :=
            packTargetAux_spec targetND (List.finRange N) (List.nodup_finRange N) 0 0 0 0
              true tP tN mP mN hpt rfl
          simp only [Bool.and_eq_true] at hmatch
          obtain ⟨⟨hltP, hltN⟩, hbeq⟩ := hmatch
          have hltP' : bndP + mN < 2 ^ B_S := Nat.le_of_ble_eq_true hltP
          have hltN' : bndN + mP < 2 ^ B_S := Nat.le_of_ble_eq_true hltN
          have heqNat : accP + tN = accN + tP := Nat.eq_of_beq_eq_true hbeq
          have huniv : (List.finRange N).toFinset = Finset.univ := by
            ext x; simp [List.mem_finRange]
          let AP : Fin N → ℕ := fun c =>
            ∑ a : Fin N, ∑ b : Fin N, if a.1 ≤ b.1 then
              pairFacPos terms a.1 b.1 *
                (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))
            else 0
          let AN : Fin N → ℕ := fun c =>
            ∑ a : Fin N, ∑ b : Fin N, if a.1 ≤ b.1 then
              pairFacNeg terms a.1 b.1 *
                (mulListCoeff (mulTable (adj a) b) c + mulListCoeff (mulTable (adj a) b) (adj c))
            else 0
          have haccP' : accP = ∑ c : Fin N, AP c * (2 ^ B_S) ^ c.1 := by
            rw [haccP, zero_add]; refine Finset.sum_congr rfl fun c _ => ?_; congr 1
            refine Finset.sum_congr rfl fun a _ => ?_; simp [Fin.eta]
          have haccN' : accN = ∑ c : Fin N, AN c * (2 ^ B_S) ^ c.1 := by
            rw [haccN, zero_add]; refine Finset.sum_congr rfl fun c _ => ?_; congr 1
            refine Finset.sum_congr rfl fun a _ => ?_; simp [Fin.eta]
          have htP' : tP = ∑ c : Fin N, targetPosCoeff L targetND c * (2 ^ B_S) ^ c.1 := by
            rw [htP, zero_add, huniv]
          have htN' : tN = ∑ c : Fin N, targetNegCoeff L targetND c * (2 ^ B_S) ^ c.1 := by
            rw [htN, zero_add, huniv]
          have hsumEq : ∑ c : Fin N, (AP c + targetNegCoeff L targetND c) * (2 ^ B_S) ^ c.1 =
              ∑ c : Fin N, (AN c + targetPosCoeff L targetND c) * (2 ^ B_S) ^ c.1 := by
            simp_rw [add_mul, Finset.sum_add_distrib]
            rw [← haccP', ← htN', ← haccN', ← htP']
            exact heqNat
          have hAP_lt : ∀ c : Fin N, AP c + targetNegCoeff L targetND c < 2 ^ B_S := by
            intro c
            have h1 : AP c ≤ bndP := by
              have := hbP_le c; simpa [AP, Fin.eta] using this
            have h2 : targetNegCoeff L targetND c ≤ mN := hmN_le c (List.mem_finRange c)
            omega
          have hAN_lt : ∀ c : Fin N, AN c + targetPosCoeff L targetND c < 2 ^ B_S := by
            intro c
            have h1 : AN c ≤ bndN := by
              have := hbN_le c; simpa [AN, Fin.eta] using this
            have h2 : targetPosCoeff L targetND c ≤ mP := hmP_le c (List.mem_finRange c)
            omega
          have hcoeff_eq : ∀ c : Fin N,
              AP c + targetNegCoeff L targetND c = AN c + targetPosCoeff L targetND c :=
            eq_of_sum_mul_pow_eq hRS_ge _ _ hAP_lt hAN_lt hsumEq
          -- Now relate `AP c - AN c` to the PSD SOS sum `P`
          let P : Matrix ι ι ℂ :=
            terms.foldr (fun (w, vP, vN) acc =>
              let V : Matrix ι ι ℂ :=
                ∑ a : Fin N, (((natListCoeff vP a.1 : ℤ) - (natListCoeff vN a.1 : ℤ) : ℤ) : ℂ) • T a
              ((w : ℕ) : ℂ) • (Vᴴ * V) + acc) 0
          have hP_psd : P.PosSemidef := by
            dsimp only [P]
            induction terms with
            | nil => exact Matrix.PosSemidef.zero
            | cons t rest ih =>
              rcases t with ⟨w, vP, vN⟩
              simp only [List.foldr_cons]
              have hterm : (((w : ℕ) : ℂ) •
                  ((∑ a : Fin N, (((natListCoeff vP a.1 : ℤ) - (natListCoeff vN a.1 : ℤ) : ℤ) : ℂ) • T a)ᴴ *
                   (∑ a : Fin N, (((natListCoeff vP a.1 : ℤ) - (natListCoeff vN a.1 : ℤ) : ℤ) : ℂ) • T a))).PosSemidef := by
                have hcast : ((w : ℕ) : ℂ) = (((w : ℕ) : ℝ) : ℂ) := by norm_cast
                rw [hcast, ← Complex.real_smul]
                exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (Nat.cast_nonneg w)
              exact hterm.add ih
          have hP_expand : P = ∑ a : Fin N, ∑ b : Fin N,
              (((gramPos terms a.1 b.1 : ℤ) - (gramNeg terms a.1 b.1 : ℤ) : ℤ) : ℂ) • (T (adj a) * T b) := by
            dsimp only [P]
            induction terms with
            | nil => simp [gramPos, gramNeg]
            | cons t rest ih =>
              rcases t with ⟨w, vP, vN⟩
              simp only [List.foldr_cons, ih]
              let f : Fin N → ℤ := fun a => (natListCoeff vP a.1 : ℤ) - (natListCoeff vN a.1 : ℤ)
              have hVh : (∑ a : Fin N, ((f a : ℤ) : ℂ) • T a)ᴴ =
                  ∑ a : Fin N, ((f a : ℤ) : ℂ) • T (adj a) := by
                rw [Matrix.conjTranspose_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Matrix.conjTranspose_smul, hadj a, Complex.star_def, Complex.conj_intCast]
              have hprod : ((w : ℕ) : ℂ) • ((∑ a : Fin N, ((f a : ℤ) : ℂ) • T a)ᴴ *
                    (∑ b : Fin N, ((f b : ℤ) : ℂ) • T b)) =
                  ∑ a : Fin N, ∑ b : Fin N,
                    (((w : ℤ) * f a * f b : ℤ) : ℂ) • (T (adj a) * T b) := by
                rw [hVh, Finset.sum_mul, Finset.smul_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum, Finset.smul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
                congr 1; push_cast; ring
              rw [hprod, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [← add_smul, ← Int.cast_add]
              congr 2
              rw [gramPos_cons, gramNeg_cons]
              dsimp only [f]
              push_cast; ring
          have hP_herm : Pᴴ = P := hP_psd.isHermitian
          let H : Matrix ι ι ℂ :=
            ∑ a : Fin N, ∑ b : Fin N, if a.1 ≤ b.1 then
              ((if a.1 = b.1 then (1 : ℤ) else 2) *
                ((gramPos terms a.1 b.1 : ℤ) - (gramNeg terms a.1 b.1 : ℤ)) : ℂ) •
                (T (adj a) * T b)
            else 0
          have hH_plus_Hh : H + Hᴴ = (2 : ℂ) • P := by
            have hHh : Hᴴ = ∑ a : Fin N, ∑ b : Fin N, if b.1 ≤ a.1 then
                ((if b.1 = a.1 then (1 : ℤ) else 2) *
                  ((gramPos terms a.1 b.1 : ℤ) - (gramNeg terms a.1 b.1 : ℤ)) : ℂ) •
                  (T (adj a) * T b)
              else 0 := by
              dsimp only [H]
              rw [Matrix.conjTranspose_sum]
              simp_rw [Matrix.conjTranspose_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              split_ifs with hba
              · rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hadj, hadj, hadj_inv,
                  gramPos_comm terms b.1 a.1, gramNeg_comm terms b.1 a.1]
                congr 1
                rw [Complex.star_def, map_mul]
                have h1 : (starRingEnd ℂ) (if b.1 = a.1 then (1 : ℂ) else 2) =
                    if b.1 = a.1 then 1 else 2 := by split_ifs <;> simp
                rw [h1]
                simp [Complex.conj_intCast]
              · simp
            rw [hHh]
            dsimp only [H]
            rw [← Finset.sum_add_distrib, hP_expand, Finset.smul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib, Finset.smul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hab : a.1 = b.1
            · have hle1 : a.1 ≤ b.1 := by omega
              have hle2 : b.1 ≤ a.1 := by omega
              rw [if_pos hle1, if_pos hle2, if_pos hab, if_pos hab.symm, ← add_smul, smul_smul]
              congr 1; push_cast; ring
            · by_cases hlt : a.1 < b.1
              · have hle1 : a.1 ≤ b.1 := by omega
                have hnot2 : ¬ b.1 ≤ a.1 := by omega
                rw [if_pos hle1, if_neg hnot2, if_neg hab, add_zero, smul_smul]
                congr 1; push_cast; ring
              · have hnot1 : ¬ a.1 ≤ b.1 := by omega
                have hle2 : b.1 ≤ a.1 := by omega
                have hne2 : b.1 ≠ a.1 := fun h => hab h.symm
                rw [if_neg hnot1, if_pos hle2, if_neg hne2, zero_add, smul_smul]
                congr 1; push_cast; ring
          have hH_expand : H + Hᴴ = ((intScale : ℚ) : ℂ) •
              ∑ c : Fin N, (((AP c : ℤ) - (AN c : ℤ) : ℤ) : ℂ) • T c := by
            have hH_mul : H = ((intScale : ℚ) : ℂ) •
                ∑ c : Fin N,
                  ((∑ a : Fin N, ∑ b : Fin N, if a.1 ≤ b.1 then
                    ((pairFacPos terms a.1 b.1 : ℤ) - (pairFacNeg terms a.1 b.1 : ℤ)) *
                      (mulListCoeff (mulTable (adj a) b) c : ℤ)
                  else 0 : ℤ) : ℂ) • T c := by
              dsimp only [H]
              have hterm : ∀ a b : Fin N,
                  (if a.1 ≤ b.1 then
                    ((if a.1 = b.1 then (1 : ℤ) else 2) *
                      ((gramPos terms a.1 b.1 : ℤ) - (gramNeg terms a.1 b.1 : ℤ)) : ℂ) •
                      (T (adj a) * T b)
                  else 0) =
                  ((intScale : ℚ) : ℂ) • ∑ c : Fin N,
                    (if a.1 ≤ b.1 then
                      (((pairFacPos terms a.1 b.1 : ℤ) - (pairFacNeg terms a.1 b.1 : ℤ)) *
                        (mulListCoeff (mulTable (adj a) b) c : ℤ) : ℂ)
                    else 0) • T c := by
                intro a b
                by_cases hab : a.1 ≤ b.1
                · rw [if_pos hab]
                  by_cases hgn : gramPos terms a.1 b.1 = gramNeg terms a.1 b.1
                  · have hpf0 : pairFacPos terms a.1 b.1 = 0 := by simp [pairFacPos, hgn]
                    have hnf0 : pairFacNeg terms a.1 b.1 = 0 := by simp [pairFacNeg, hgn]
                    simp [hgn, hpf0, hnf0]
                  · have hnn_ab : ∀ p ∈ mulTable (adj a) b, 0 ≤ p.2 := by
                      have := hnn_mul a b (by simpa using hab) (by simpa using hgn)
                      simpa [Fin.eta] using this
                    rw [hmul (adj a) b, intLinComb_eq_sum_mulListCoeff T _ hnn_ab,
                      smul_comm, Finset.smul_sum]
                    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
                    rw [if_pos hab, smul_smul]
                    congr 1
                    have hpf := pairFac_sub_eq terms a.1 b.1
                    have hpfC : (((pairFacPos terms a.1 b.1 : ℤ) - (pairFacNeg terms a.1 b.1 : ℤ) : ℤ) : ℂ) =
                        ((if a.1 = b.1 then (1 : ℤ) else 2) *
                          ((gramPos terms a.1 b.1 : ℤ) - (gramNeg terms a.1 b.1 : ℤ)) : ℂ) := by
                      exact_mod_cast hpf
                    push_cast at hpfC ⊢
                    rw [hpfC]
                · rw [if_neg hab]
                  simp [hab]
              simp_rw [hterm, ← Finset.smul_sum]
              congr 1
              conv_lhs =>
                arg 2; ext a
                rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c _ => ?_
              simp_rw [Int.cast_sum, Finset.sum_smul]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              split_ifs <;> simp
            have hHh_mul : Hᴴ = ((intScale : ℚ) : ℂ) •
                ∑ c : Fin N,
                  ((∑ a : Fin N, ∑ b : Fin N, if a.1 ≤ b.1 then
                    ((pairFacPos terms a.1 b.1 : ℤ) - (pairFacNeg terms a.1 b.1 : ℤ)) *
                      (mulListCoeff (mulTable (adj a) b) (adj c) : ℤ)
                  else 0 : ℤ) : ℂ) • T c := by
              rw [hH_mul, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ratCast,
                Matrix.conjTranspose_sum]
              congr 1
              let eAdj : Fin N ≃ Fin N := ⟨adj, adj, hadj_inv, hadj_inv⟩
              rw [← Fintype.sum_equiv eAdj _ _ (fun c => by
                rw [Matrix.conjTranspose_smul, hadj c, Complex.star_def, Complex.conj_intCast]
                simp only [eAdj, Equiv.coe_fn_mk, hadj_inv])]
            rw [hHh_mul, hH_mul, ← smul_add, ← Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [← add_smul]
            congr 1
            dsimp only [AP, AN]
            push_cast
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            split_ifs <;> push_cast <;> ring
          -- Now connect `((intScale : ℚ) : ℂ) • ∑ c, (AP c - AN c) • T c` to `target`
          have htarget_mat : (2 * (commonDen : ℂ)) • ∑ c : Fin N, ((target c : ℚ) : ℂ) • T c =
              (2 : ℂ) • P := by
            rw [← hH_plus_Hh, hH_expand, Finset.smul_sum, Finset.smul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [smul_smul, smul_smul]
            congr 1
            have hc := hcoeff_eq c
            have hsubZ : (AP c : ℤ) - (AN c : ℤ) =
                (targetPosCoeff L targetND c : ℤ) - (targetNegCoeff L targetND c : ℤ) := by omega
            have htZ : (targetPosCoeff L targetND c : ℤ) - (targetNegCoeff L targetND c : ℤ) =
                (targetND c).1 * ((L / (targetND c).2 : ℕ) : ℤ) := by
              cases hnum : (targetND c).1 with
              | ofNat m => simp [targetPosCoeff, targetNegCoeff, hnum]
              | negSucc m =>
                simp [targetPosCoeff, targetNegCoeff, hnum]
                have : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
                rw [this]; push_cast; ring
            rw [hsubZ, htZ, htarget_eq c, hintScale_eq]
            have hden_ne : ((targetND c).2 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (htarget_pos c).ne'
            have hint_ne : (intScaleDen : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hintDen_pos.ne'
            have hdiv : ((L / (targetND c).2 : ℕ) : ℂ) * ((targetND c).2 : ℂ) = (L : ℂ) := by
              exact_mod_cast Nat.div_mul_cancel (hdvd_L c (List.mem_finRange c))
            have hL_cast : (L : ℂ) = 2 * (commonDen : ℂ) * (intScaleDen : ℂ) := by
              dsimp only [L]; push_cast; ring
            have hdiv' : ((L / (targetND c).2 : ℕ) : ℂ) * ((targetND c).2 : ℂ) =
                2 * (commonDen : ℂ) * (intScaleDen : ℂ) := hdiv.trans hL_cast
            push_cast
            have h1 : (2 * (commonDen : ℂ)) * (((targetND c).1 : ℂ) / ((targetND c).2 : ℂ)) =
                (1 / (intScaleDen : ℂ)) * (((targetND c).1 : ℂ) * ((L / (targetND c).2 : ℕ) : ℂ)) := by
              field_simp [hden_ne, hint_ne]
              linear_combination ((targetND c).1 : ℂ) * hdiv'.symm
            exact h1
          have hfinal : ∑ c : Fin N, ((target c : ℚ) : ℂ) • T c =
              (((1 / (commonDen : ℝ)) : ℝ) : ℂ) • P := by
            have hcd_ne : (commonDen : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hden.ne'
            have h2_ne : (2 : ℂ) ≠ 0 := by norm_num
            have h2cd_ne : 2 * (commonDen : ℂ) ≠ 0 := mul_ne_zero h2_ne hcd_ne
            apply smul_right_injective (Matrix ι ι ℂ) h2cd_ne
            dsimp only
            rw [htarget_mat, smul_smul]
            congr 1
            push_cast
            field_simp [hcd_ne]
          have hinvD_nn : (0 : ℂ) ≤ (((1 / (commonDen : ℝ)) : ℝ) : ℂ) := by
            rw [Complex.le_def]
            exact ⟨by positivity, by simp⟩
          rw [hfinal]
          exact hP_psd.smul hinvD_nn
    · rw [if_neg hgb] at hmatch; exact absurd hmatch (by decide)

end SymPower

end Entanglement
