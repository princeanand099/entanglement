/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerMul

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace SymPower

/-! ### 6. Pure-`Nat` Packed-Permutation Kernel Engine (Zero `Equiv.Perm` in `decide`) -/

/-- Extract 3-bit entry `x` from a base-8 packed `Nat` permutation (`n ≤ 8`) using C-primitive `Nat` ops. -/
def pGet3 (p x : ℕ) : ℕ := (p / 8 ^ x) % 8

/-- Extract 4-bit entry `x` from a base-16 packed `Nat` table (`val < 16`) using C-primitive `Nat` ops. -/
def pGet4 (p x : ℕ) : ℕ := (p / 16 ^ x) % 16

/-- Pack `n` 3-bit entries `f 0, ..., f (n-1)` into a single `Nat` using C-primitive `Nat` ops. -/
def pPack3 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => pPack3 n f + (f n % 8) * 8 ^ n

/-- Pack `n` 4-bit entries `f 0, ..., f (n-1)` into a single `Nat` using C-primitive `Nat` ops. -/
def pPack4 : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => pPack4 n f + (f n % 16) * 16 ^ n

/-- Pure `Nat` universal check over `0, ..., n - 1` (avoids `List.finRange`). -/
def allRange : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allRange n f

/-- Pure `Nat` search over `0, ..., n - 1`. -/
def findRange : ℕ → (ℕ → Bool) → Option ℕ
  | 0, _ => none
  | n + 1, f => if f n then some n else findRange n f

lemma allRange_eq_true (n : ℕ) (f : ℕ → Bool) :
    allRange n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allRange]
  | succ n ih =>
    simp only [allRange, Bool.and_eq_true, ih]
    constructor
    · intro ⟨hn, hlt⟩ i hi
      by_cases h : i = n
      · subst h; exact hn
      · exact hlt i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

lemma findRange_lt (n : ℕ) (f : ℕ → Bool) (r : ℕ) (h : findRange n f = some r) : r < n := by
  induction n with
  | zero => simp [findRange] at h
  | succ n ih =>
    simp only [findRange] at h
    split at h
    · cases h; omega
    · have := ih h; omega

private lemma pPack3_lt (n : ℕ) (f : ℕ → ℕ) : pPack3 n f < 8 ^ n := by
  induction n with
  | zero => simp [pPack3]
  | succ n ih =>
    simp only [pPack3, Nat.pow_succ]
    have hm : f n % 8 < 8 := Nat.mod_lt _ (by omega)
    have h1 : (f n % 8) * 8 ^ n ≤ 7 * 8 ^ n := Nat.mul_le_mul_right _ (by omega)
    omega

lemma pGet3_pPack3 (n : ℕ) (f : ℕ → ℕ) (hb : ∀ i < n, f i < 8) (i : ℕ) (hi : i < n) :
    pGet3 (pPack3 n f) i = f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [pGet3, pPack3]
    by_cases hin : i = n
    · subst hin
      have hlt : pPack3 i f < 8 ^ i := pPack3_lt i f
      have hpos : 0 < 8 ^ i := Nat.pow_pos (by omega)
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
      rw [Nat.mod_eq_of_lt (hb i hi), Nat.mod_eq_of_lt (hb i hi)]
    · have hilt : i < n := by omega
      have hsplit : 8 ^ n = 8 ^ (n - i - 1) * 8 * 8 ^ i := by
        rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
      have hpos : 0 < 8 ^ i := Nat.pow_pos (by omega)
      have hmul : (f n % 8) * 8 ^ n = ((f n % 8) * 8 ^ (n - i - 1) * 8) * 8 ^ i := by
        rw [hsplit]; ring
      rw [hmul, Nat.add_mul_div_right _ _ hpos, Nat.add_mul_mod_self_right]
      exact ih (fun j hj => hb j (by omega)) hilt

def symDualNat (k x : ℕ) : Bool := decide (k ≤ x) && decide (x < 2 * k)

lemma symDualNat_eq (k : ℕ) (x : Fin (2 * k + 2)) : symDualNat k x.1 = symDual k x := by
  simp [symDualNat, symDual]

def symBlockNat (k x : ℕ) : ℕ :=
  if x < k then 0 else if x < 2 * k then 1 else if x == 2 * k then 2 else 3

def embedHNat (k p0 p1 x : ℕ) : ℕ :=
  if x < k then pGet3 p0 x
  else if x < 2 * k then k + pGet3 p1 (x - k)
  else x

lemma embedHNat_eq {k : ℕ} (p0 p1 : ℕ) (q0 q1 : Equiv.Perm (Fin k))
    (h0 : ∀ x : Fin k, pGet3 p0 x.1 = (q0 x).1)
    (h1 : ∀ x : Fin k, pGet3 p1 x.1 = (q1 x).1)
    (x : Fin (2 * k + 2)) :
    embedHNat k p0 p1 x.1 = (embedH k q0 q1 x).1 := by
  simp only [embedHNat, embedH, Equiv.coe_fn_mk]
  split_ifs with hx0 hx1
  · exact h0 ⟨x.1, hx0⟩
  · simp only [h1 ⟨x.1 - k, by omega⟩]
  · rfl

private lemma embedH_inv_eq {k : ℕ} (q0 q1 : Equiv.Perm (Fin k)) :
    (embedH k q0 q1)⁻¹ = embedH k q0⁻¹ q1⁻¹ := by
  ext x; rfl

def wbStep1Nat (k p1f p1b t m : ℕ) : ℕ × ℕ :=
  if t == 0 then
    if symDualNat k m then
      let y := pGet3 p1b m; (if symDualNat k y then 2 else 0, y)
    else
      let y := pGet3 p1f m; (if symDualNat k y then 0 else 2, y)
  else if t == 1 then (1, m)
  else
    if symDualNat k m then
      let y := pGet3 p1f m; (if symDualNat k y then 0 else 2, y)
    else
      let y := pGet3 p1b m; (if symDualNat k y then 2 else 0, y)

def wbStep2Nat (k p2f p2b t m : ℕ) : ℕ × ℕ :=
  if t == 0 then (0, m)
  else if t == 1 then
    if symDualNat k m then
      let y := pGet3 p2f m; (if symDualNat k y then 2 else 1, y)
    else
      let y := pGet3 p2b m; (if symDualNat k y then 1 else 2, y)
  else
    if symDualNat k m then
      let y := pGet3 p2b m; (if symDualNat k y then 1 else 2, y)
    else
      let y := pGet3 p2f m; (if symDualNat k y then 2 else 1, y)

lemma wbStep1Nat_eq {k : ℕ} (p1f p1b : ℕ) (π1 : Equiv.Perm (Fin (2 * k + 2)))
    (hf : ∀ m : Fin (2 * k + 2), pGet3 p1f m.1 = (π1 m).1)
    (hb : ∀ m : Fin (2 * k + 2), pGet3 p1b m.1 = (π1⁻¹ m).1)
    (u : WBVert (2 * k + 2)) :
    wbStep1Nat k p1f p1b u.1.1 u.2.1 =
      ((wbStep1 (symDual k) π1 u).1.1, (wbStep1 (symDual k) π1 u).2.1) := by
  rcases u with ⟨t, m⟩
  fin_cases t
  · simp only [wbStep1Nat, wbStep1, Fin.val_zero, beq_self_eq_true, ↓reduceIte, symDualNat_eq]
    cases hd : symDual k m
    · simp only [Bool.false_eq_true, ↓reduceIte, hf m, symDualNat_eq]
      cases symDual k (π1 m) <;> rfl
    · simp only [↓reduceIte, hb m, symDualNat_eq]
      cases symDual k (π1⁻¹ m) <;> rfl
  · simp [wbStep1Nat, wbStep1]
  · simp only [wbStep1Nat, wbStep1, (rfl : ((2 : Fin 3) : ℕ) = 2), (by decide : (2 == 0) = false),
      (by decide : (2 == 1) = false), Bool.false_eq_true, ↓reduceIte, symDualNat_eq]
    cases hd : symDual k m
    · simp only [Bool.false_eq_true, ↓reduceIte, hb m, symDualNat_eq]
      cases symDual k (π1⁻¹ m) <;> rfl
    · simp only [↓reduceIte, hf m, symDualNat_eq]
      cases symDual k (π1 m) <;> rfl

lemma wbStep2Nat_eq {k : ℕ} (p2f p2b : ℕ) (π2 : Equiv.Perm (Fin (2 * k + 2)))
    (hf : ∀ m : Fin (2 * k + 2), pGet3 p2f m.1 = (π2 m).1)
    (hb : ∀ m : Fin (2 * k + 2), pGet3 p2b m.1 = (π2⁻¹ m).1)
    (u : WBVert (2 * k + 2)) :
    wbStep2Nat k p2f p2b u.1.1 u.2.1 =
      ((wbStep2 (symDual k) π2 u).1.1, (wbStep2 (symDual k) π2 u).2.1) := by
  rcases u with ⟨t, m⟩
  fin_cases t
  · simp [wbStep2Nat, wbStep2]
  · simp only [wbStep2Nat, wbStep2, Fin.val_one, (by decide : (1 == 0) = false),
      beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, symDualNat_eq]
    cases hd : symDual k m
    · simp only [Bool.false_eq_true, ↓reduceIte, hb m, symDualNat_eq]
      cases symDual k (π2⁻¹ m) <;> rfl
    · simp only [↓reduceIte, hf m, symDualNat_eq]
      cases symDual k (π2 m) <;> rfl
  · simp only [wbStep2Nat, wbStep2, (rfl : ((2 : Fin 3) : ℕ) = 2), (by decide : (2 == 0) = false),
      (by decide : (2 == 1) = false), Bool.false_eq_true, ↓reduceIte, symDualNat_eq]
    cases hd : symDual k m
    · simp only [Bool.false_eq_true, ↓reduceIte, hf m, symDualNat_eq]
      cases symDual k (π2 m) <;> rfl
    · simp only [↓reduceIte, hb m, symDualNat_eq]
      cases symDual k (π2⁻¹ m) <;> rfl

def wbWalkToOutNat (k p1f p1b p2f p2b : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ
  | 0, _, _, m => m
  | fuel + 1, use2, t, m =>
    if t != 2 then m
    else
      let nxt := if use2 then wbStep2Nat k p2f p2b t m else wbStep1Nat k p1f p1b t m
      wbWalkToOutNat k p1f p1b p2f p2b fuel (!use2) nxt.1 nxt.2

def wbWalkClassifyMidNat (k p1f p1b p2f p2b : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, minM => 32 + minM
  | fuel + 1, use2, t, m, minM =>
    if t != 2 then t * 16 + m
    else
      let minM' := if m < minM then m else minM
      let nxt := if use2 then wbStep2Nat k p2f p2b t m else wbStep1Nat k p1f p1b t m
      wbWalkClassifyMidNat k p1f p1b p2f p2b fuel (!use2) nxt.1 nxt.2 minM'

def wbWalkReachesNat (k p1f p1b p2f p2b : ℕ) : ℕ → Bool → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, ut, um, tt, tm => (ut == tt) && (um == tm)
  | fuel + 1, use2, ut, um, tt, tm =>
    if (ut == tt) && (um == tm) then true
    else if ut != 2 then false
    else
      let nxt := if use2 then wbStep2Nat k p2f p2b ut um else wbStep1Nat k p1f p1b ut um
      wbWalkReachesNat k p1f p1b p2f p2b fuel (!use2) nxt.1 nxt.2 tt tm

def wbWalkFromNat (k p1f p1b p2f p2b fuel : ℕ) (use2 : Bool) (ut um tt tm : ℕ) : Bool :=
  if (ut == tt) && (um == tm) then true
  else
    let nxt := if use2 then wbStep2Nat k p2f p2b ut um else wbStep1Nat k p1f p1b ut um
    wbWalkReachesNat k p1f p1b p2f p2b fuel (!use2) nxt.1 nxt.2 tt tm

private lemma wbVert_beq_nat {n : ℕ} (u target : WBVert n) :
    ((u.1.1 == target.1.1) && (u.2.1 == target.2.1)) = (u == target) := by
  rcases u with ⟨ut, um⟩; rcases target with ⟨tt, tm⟩
  apply Bool.eq_iff_iff.mpr
  simp [Fin.ext_iff]

lemma wbWalkReachesNat_imp {k : ℕ} (p1f p1b p2f p2b : ℕ)
    (π1 π2 : Equiv.Perm (Fin (2 * k + 2)))
    (hf1 : ∀ m : Fin (2 * k + 2), pGet3 p1f m.1 = (π1 m).1)
    (hb1 : ∀ m : Fin (2 * k + 2), pGet3 p1b m.1 = (π1⁻¹ m).1)
    (hf2 : ∀ m : Fin (2 * k + 2), pGet3 p2f m.1 = (π2 m).1)
    (hb2 : ∀ m : Fin (2 * k + 2), pGet3 p2b m.1 = (π2⁻¹ m).1) :
    ∀ (fuel : ℕ) (use2 : Bool) (u target : WBVert (2 * k + 2)),
      wbWalkReachesNat k p1f p1b p2f p2b fuel use2 u.1.1 u.2.1 target.1.1 target.2.1 = true →
      wbWalkReachesFastAux (symDual k) π1 π2 fuel use2 u target = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro use2 u target h
    simpa [wbWalkReachesNat, wbWalkReachesFastAux, wbVert_beq_nat] using h
  | succ fuel ih =>
    intro use2 u target h
    simp only [wbWalkReachesNat, wbVert_beq_nat] at h
    simp only [wbWalkReachesFastAux]
    by_cases heq : (u == target) = true
    · simp [heq]
    · rw [if_neg heq] at h ⊢
      have hne2 : ∀ t : Fin 3, (t.1 != 2) = (t != (2 : Fin 3)) := by decide
      rw [hne2 u.1] at h
      by_cases hout : (u.1 != (2 : Fin 3)) = true
      · rw [if_pos hout] at h; exact absurd h (by decide)
      · rw [if_neg hout] at h ⊢
        cases use2
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          rw [wbStep1Nat_eq p1f p1b π1 hf1 hb1 u] at h
          exact ih true (wbStep1 (symDual k) π1 u) target h
        · simp only [↓reduceIte] at h ⊢
          rw [wbStep2Nat_eq p2f p2b π2 hf2 hb2 u] at h
          exact ih false (wbStep2 (symDual k) π2 u) target h

lemma wbWalkFromNat_imp {k : ℕ} (p1f p1b p2f p2b : ℕ)
    (π1 π2 : Equiv.Perm (Fin (2 * k + 2)))
    (hf1 : ∀ m : Fin (2 * k + 2), pGet3 p1f m.1 = (π1 m).1)
    (hb1 : ∀ m : Fin (2 * k + 2), pGet3 p1b m.1 = (π1⁻¹ m).1)
    (hf2 : ∀ m : Fin (2 * k + 2), pGet3 p2f m.1 = (π2 m).1)
    (hb2 : ∀ m : Fin (2 * k + 2), pGet3 p2b m.1 = (π2⁻¹ m).1)
    (fuel : ℕ) (use2 : Bool) (u target : WBVert (2 * k + 2))
    (h : wbWalkFromNat k p1f p1b p2f p2b fuel use2 u.1.1 u.2.1 target.1.1 target.2.1 = true) :
    wbWalkFromFast (symDual k) π1 π2 fuel use2 u target = true := by
  simp only [wbWalkFromNat, wbVert_beq_nat] at h
  simp only [wbWalkFromFast]
  by_cases heq : (u == target) = true
  · simp [heq]
  · rw [if_neg heq] at h ⊢
    cases use2
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      rw [wbStep1Nat_eq p1f p1b π1 hf1 hb1 u] at h
      exact wbWalkReachesNat_imp p1f p1b p2f p2b π1 π2 hf1 hb1 hf2 hb2 fuel true _ target h
    · simp only [↓reduceIte] at h ⊢
      rw [wbStep2Nat_eq p2f p2b π2 hf2 hb2 u] at h
      exact wbWalkReachesNat_imp p1f p1b p2f p2b π1 π2 hf1 hb1 hf2 hb2 fuel false _ target h

def checkWBMulNat (k L fuel p1f p1b p2f p2b pcf pcb midLbls loopPack : ℕ) : Bool :=
  let n := 2 * k + 2
  let lblOf := fun (t m : ℕ) =>
    if t == 0 then if symDualNat k m then pGet3 pcb m else m
    else if t == 1 then if symDualNat k m then m else pGet3 pcb m
    else pGet4 midLbls m
  allRange n (fun m => decide (pGet4 midLbls m < n + L)) &&
  allRange L (fun ℓ => decide (pGet3 loopPack ℓ < n)) &&
  allRange n (fun m => lblOf (if symDualNat k m then 1 else 0) m == m) &&
  allRange n (fun m =>
    let y := pGet3 pcf m
    lblOf (if symDualNat k y then 0 else 1) y == m) &&
  allRange L (fun ℓ => lblOf 2 (pGet3 loopPack ℓ) == n + ℓ) &&
  allRange n (fun m =>
    let y := pGet3 p1f m
    lblOf (if symDualNat k m then 2 else 0) m ==
    lblOf (if symDualNat k y then 0 else 2) y) &&
  allRange n (fun m =>
    let y := pGet3 p2f m
    lblOf (if symDualNat k m then 1 else 2) m ==
    lblOf (if symDualNat k y then 2 else 1) y) &&
  allRange n (fun m =>
    let y := pGet3 pcf m
    wbWalkFromNat k p1f p1b p2f p2b fuel (symDualNat k m)
      (if symDualNat k m then 1 else 0) m
      (if symDualNat k y then 0 else 1) y) &&
  allRange n (fun m =>
    let lv := pGet4 midLbls m
    let tt := if lv < n then (if symDualNat k lv then 1 else 0) else 2
    let tm := if lv < n then lv else pGet3 loopPack (lv - n)
    wbWalkFromNat k p1f p1b p2f p2b fuel false 2 m tt tm ||
    wbWalkFromNat k p1f p1b p2f p2b fuel true 2 m tt tm)

lemma wbOp_mul_of_checkWBMulNat {d k L : ℕ} (fuel p1f p1b p2f p2b pcf pcb midLbls loopPack : ℕ)
    (π1 π2 τ : Equiv.Perm (Fin (2 * k + 2)))
    (hf1 : ∀ m : Fin (2 * k + 2), pGet3 p1f m.1 = (π1 m).1)
    (hb1 : ∀ m : Fin (2 * k + 2), pGet3 p1b m.1 = (π1⁻¹ m).1)
    (hf2 : ∀ m : Fin (2 * k + 2), pGet3 p2f m.1 = (π2 m).1)
    (hb2 : ∀ m : Fin (2 * k + 2), pGet3 p2b m.1 = (π2⁻¹ m).1)
    (hfc : ∀ m : Fin (2 * k + 2), pGet3 pcf m.1 = (τ m).1)
    (hbc : ∀ m : Fin (2 * k + 2), pGet3 pcb m.1 = (τ⁻¹ m).1)
    (h : checkWBMulNat k L fuel p1f p1b p2f p2b pcf pcb midLbls loopPack = true) :
    wbOp (d := d) (symDual k) π1 * wbOp (d := d) (symDual k) π2 =
      (d : ℂ) ^ L • wbOp (d := d) (symDual k) τ := by
  simp only [checkWBMulNat, Bool.and_eq_true, allRange_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hmid, hlp⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  let lblOf : ℕ → ℕ → ℕ := fun t m =>
    if t == 0 then if symDualNat k m then pGet3 pcb m else m
    else if t == 1 then if symDualNat k m then m else pGet3 pcb m
    else pGet4 midLbls m
  let loopRep : Fin L → Fin (2 * k + 2) := fun ℓ => ⟨pGet3 loopPack ℓ.1, hlp ℓ.1 ℓ.2⟩
  have hlbl_lt : ∀ v : WBVert (2 * k + 2), lblOf v.1.1 v.2.1 < 2 * k + 2 + L := by
    rintro ⟨t, m⟩
    fin_cases t
    · simp only [lblOf, Fin.val_zero, beq_self_eq_true, ↓reduceIte]
      cases hd : symDualNat k m.1
      · simp only [Bool.false_eq_true, ↓reduceIte]; have := m.2; omega
      · simp only [↓reduceIte, hbc m]; have := (τ⁻¹ m).2; omega
    · simp only [lblOf, Fin.val_one, (by decide : (1 == 0) = false), beq_self_eq_true,
        Bool.false_eq_true, ↓reduceIte]
      cases hd : symDualNat k m.1
      · simp only [Bool.false_eq_true, ↓reduceIte, hbc m]; have := (τ⁻¹ m).2; omega
      · simp only [↓reduceIte]; have := m.2; omega
    · simp only [lblOf, (rfl : ((2 : Fin 3) : ℕ) = 2), (by decide : (2 == 0) = false),
        (by decide : (2 == 1) = false), Bool.false_eq_true, ↓reduceIte]
      exact hmid m.1 m.2
  let label : WBVert (2 * k + 2) → Fin (2 * k + 2 + L) := fun v => ⟨lblOf v.1.1 v.2.1, hlbl_lt v⟩
  refine wbOp_mul_of_fast_witness (fuel + 1) (symDual k) π1 π2 τ label loopRep ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m
    apply Fin.ext
    have hm := h1 m.1 m.2
    simp only [label, lblOf, wbAOut, symDualNat_eq] at hm ⊢
    cases hd : symDual k m <;> simpa [hd] using hm
  · intro m
    apply Fin.ext
    have hm := h2 m.1 m.2
    simp only [label, lblOf, wbBOut, hfc m, symDualNat_eq] at hm ⊢
    cases hd : symDual k (τ m) <;> simpa [hd] using hm
  · intro ℓ
    apply Fin.ext
    simpa [label, lblOf, loopRep] using h3 ℓ.1 ℓ.2
  · intro m
    apply Fin.ext
    have hm := h4 m.1 m.2
    simp only [label, lblOf, hf1 m, symDualNat_eq] at hm ⊢
    cases hd1 : symDual k m <;> cases hd2 : symDual k (π1 m) <;> simpa [hd1, hd2] using hm
  · intro m
    apply Fin.ext
    have hm := h5 m.1 m.2
    simp only [label, lblOf, hf2 m, symDualNat_eq] at hm ⊢
    cases hd1 : symDual k m <;> cases hd2 : symDual k (π2 m) <;> simpa [hd1, hd2] using hm
  · intro m
    have hm := h6 m.1 m.2
    simp only [hfc m, symDualNat_eq] at hm
    have hfast : wbWalkFromFast (symDual k) π1 π2 fuel (symDual k m)
        (wbAOut (symDual k) m) (wbBOut (symDual k) (τ m)) = true := by
      apply wbWalkFromNat_imp p1f p1b p2f p2b π1 π2 hf1 hb1 hf2 hb2 fuel (symDual k m)
      simp only [wbAOut, wbBOut]
      cases hd1 : symDual k m <;> cases hd2 : symDual k (τ m) <;> simpa [hd1, hd2] using hm
    exact wbWalkFromFast_imp_reaches (symDual k) π1 π2 fuel (symDual k m) _ _ hfast
  · intro m
    have hm := h7 m.1 m.2
    have hcanon :
        let lv := pGet4 midLbls m.1
        let tt := if lv < 2 * k + 2 then (if symDualNat k lv then 1 else 0) else 2
        let tm := if lv < 2 * k + 2 then lv else pGet3 loopPack (lv - (2 * k + 2))
        (tt, tm) = ((wbCanonVert (symDual k) loopRep (label (2, m))).1.1,
                    (wbCanonVert (symDual k) loopRep (label (2, m))).2.1) := by
      have hlv : (label (2, m)).1 = pGet4 midLbls m.1 := by
        simp [label, lblOf]
      simp only [wbCanonVert, hlv]
      by_cases hlt : pGet4 midLbls m.1 < 2 * k + 2
      · simp only [hlt, ↓reduceIte, wbAOut, ← symDualNat_eq k ⟨pGet4 midLbls m.1, hlt⟩]
        cases symDualNat k (pGet4 midLbls m.1) <;> rfl
      · simp only [hlt, ↓reduceIte]; rfl
    rcases hm with hwf | hwt
    · have hfast : wbWalkFromFast (symDual k) π1 π2 fuel false (2, m)
          (wbCanonVert (symDual k) loopRep (label (2, m))) = true := by
        apply wbWalkFromNat_imp p1f p1b p2f p2b π1 π2 hf1 hb1 hf2 hb2 fuel false (2, m)
        have h1' := congr_arg Prod.fst hcanon
        have h2' := congr_arg Prod.snd hcanon
        dsimp only at h1' h2'
        rw [← h1', ← h2']
        exact hwf
      exact wbWalkFromFast_imp_reaches (symDual k) π1 π2 fuel false _ _ hfast
    · have hfast : wbWalkFromFast (symDual k) π1 π2 fuel true (2, m)
          (wbCanonVert (symDual k) loopRep (label (2, m))) = true := by
        apply wbWalkFromNat_imp p1f p1b p2f p2b π1 π2 hf1 hb1 hf2 hb2 fuel true (2, m)
        have h1' := congr_arg Prod.fst hcanon
        have h2' := congr_arg Prod.snd hcanon
        dsimp only at h1' h2'
        rw [← h1', ← h2']
        exact hwt
      exact wbWalkFromFast_imp_reaches (symDual k) π1 π2 fuel true _ _ hfast

def computeMidWitnessNat (k L fuel p1f p1b p2f p2b pcb : ℕ) : Bool × ℕ × ℕ :=
  let n := 2 * k + 2
  if L == 0 then
    let midLbls := pPack4 n (fun m =>
      let res := wbWalkClassifyMidNat k p1f p1b p2f p2b fuel false 2 m m
      if res < 32 then
        let ot := res / 16
        let om := res % 16
        if ot == 0 then if symDualNat k om then pGet3 pcb om else om
        else if symDualNat k om then om else pGet3 pcb om
      else 0)
    (true, 0, midLbls)
  else
    let rawCls := (List.range n).map (fun m => wbWalkClassifyMidNat k p1f p1b p2f p2b fuel false 2 m m)
    let loops := (rawCls.filterMap (fun res => if res ≥ 32 then some (res - 32) else none)).eraseDups
    if loops.length == L then
      let loopPack := pPack3 L (fun ℓ => loops.getD ℓ 0)
      let midLbls := pPack4 n (fun m =>
        let res := rawCls.getD m 0
        if res < 32 then
          let ot := res / 16
          let om := res % 16
          if ot == 0 then if symDualNat k om then pGet3 pcb om else om
          else if symDualNat k om then om else pGet3 pcb om
        else n + loops.idxOf (res - 32))
      (true, loopPack, midLbls)
    else (false, 0, 0)

def verifySingleHStepNat (k M : ℕ) (sFwd sBwd repFwd repBwd : Array ℕ)
    (a b c h0i h1i L : ℕ) : Bool :=
  let n := 2 * k + 2
  let fuel := 2 * k + 3
  let idS := pPack3 k (fun i => i)
  let p1f := repFwd.getD a 0
  let p1b := repBwd.getD a 0
  let pbf := repFwd.getD b 0
  let pbb := repBwd.getD b 0
  let h0f := sFwd.getD h0i 0
  let h0b := sBwd.getD h0i 0
  let h1f := sFwd.getD h1i 0
  let h1b := sBwd.getD h1i 0
  let p2f := pPack3 n (fun x => embedHNat k idS h1f (pGet3 pbf (embedHNat k h0f idS x)))
  let p2b := pPack3 n (fun x => embedHNat k h0b idS (pGet3 pbb (embedHNat k idS h1b x)))
  let tauVal := pPack3 n (fun m =>
    if symDualNat k m then
      let step := wbStep2Nat k p2f p2b 1 m
      wbWalkToOutNat k p1f p1b p2f p2b fuel false step.1 step.2
    else
      let step := wbStep1Nat k p1f p1b 0 m
      wbWalkToOutNat k p1f p1b p2f p2b fuel true step.1 step.2)
  let pcf0 := repFwd.getD c 0
  let pcb0 := repBwd.getD c 0
  match findRange M (fun i =>
    let si := sFwd.getD i 0
    allRange k (fun m => symBlockNat k (pGet3 pcf0 (pGet3 si m)) == symBlockNat k (pGet3 tauVal m))) with
  | none => false
  | some q0 =>
    match findRange M (fun i =>
      let si := sFwd.getD i 0
      allRange k (fun m => symBlockNat k (pGet3 pcf0 (k + pGet3 si m)) == symBlockNat k (pGet3 tauVal (k + m)))) with
    | none => false
    | some q1 =>
      let sq0f := sFwd.getD q0 0
      let sq1f := sFwd.getD q1 0
      let pcq := pPack3 n (fun m => pGet3 pcf0 (embedHNat k sq0f sq1f m))
      match findRange M (fun i =>
        let si := sFwd.getD i 0
        allRange n (fun m =>
          let y := pGet3 pcq m
          if y < k then pGet3 si y == pGet3 tauVal m else true)) with
      | none => false
      | some p0 =>
        match findRange M (fun i =>
          let si := sFwd.getD i 0
          allRange n (fun m =>
            let y := pGet3 pcq m
            if k ≤ y ∧ y < 2 * k then k + pGet3 si (y - k) == pGet3 tauVal m else true)) with
        | none => false
        | some p1 =>
          let sp0f := sFwd.getD p0 0
          let sp1f := sFwd.getD p1 0
          let sp0b := sBwd.getD p0 0
          let sp1b := sBwd.getD p1 0
          let sq0b := sBwd.getD q0 0
          let sq1b := sBwd.getD q1 0
          let pcf := pPack3 n (fun x => embedHNat k sp0f sp1f (pGet3 pcq x))
          let pcb := pPack3 n (fun x => embedHNat k sq0b sq1b (pGet3 pcb0 (embedHNat k sp0b sp1b x)))
          let w := computeMidWitnessNat k L fuel p1f p1b p2f p2b pcb
          w.1 && checkWBMulNat k L fuel p1f p1b p2f p2b pcf pcb w.2.2 w.2.1

lemma symProj_wbOp_mul_of_verifySingleHStepNat {k d M N : ℕ} (hk : k ≤ 3)
    (sPerm : Fin M → Equiv.Perm (Fin k))
    (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (sFwd sBwd repFwd repBwd : Array ℕ)
    (hsf : ∀ i : Fin M, ∀ x : Fin k, pGet3 (sFwd.getD i.1 0) x.1 = (sPerm i x).1)
    (hsb : ∀ i : Fin M, ∀ x : Fin k, pGet3 (sBwd.getD i.1 0) x.1 = ((sPerm i)⁻¹ x).1)
    (hrf : ∀ a : Fin N, ∀ x : Fin (2 * k + 2), pGet3 (repFwd.getD a.1 0) x.1 = (π a x).1)
    (hrb : ∀ a : Fin N, ∀ x : Fin (2 * k + 2), pGet3 (repBwd.getD a.1 0) x.1 = ((π a)⁻¹ x).1)
    (a b c : Fin N) (h0i h1i : Fin M) (L : ℕ)
    (h : verifySingleHStepNat k M sFwd sBwd repFwd repBwd a.1 b.1 c.1 h0i.1 h1i.1 L = true) :
    symProj k d * (wbOp (d := d) (symDual k) (π a) *
      (wbOp (d := d) (symDual k) (embedH k (sPerm h0i) (sPerm h1i)) *
       wbOp (d := d) (symDual k) (π b))) * symProj k d =
    (d : ℂ) ^ L • (symProj k d * wbOp (d := d) (symDual k) (π c) * symProj k d) := by
  rw [wbOp_embedH_mul_any k d (sPerm h0i) (sPerm h1i) (π b)]
  have hid : ∀ x : Fin k, pGet3 (pPack3 k (fun i => i)) x.1 = ((1 : Equiv.Perm (Fin k)) x).1 := by
    intro x
    rw [pGet3_pPack3 k (fun i => i) (fun i hi => by omega) x.1 x.2]
    rfl
  let π2 := embedH k 1 (sPerm h1i) * π b * embedH k (sPerm h0i) 1
  have hp2f_eq : ∀ x : Fin (2 * k + 2),
      embedHNat k (pPack3 k (fun i => i)) (sFwd.getD h1i.1 0)
        (pGet3 (repFwd.getD b.1 0) (embedHNat k (sFwd.getD h0i.1 0) (pPack3 k (fun i => i)) x.1)) =
      (π2 x).1 := by
    intro x
    rw [embedHNat_eq _ _ (sPerm h0i) 1 (hsf h0i) hid x]
    rw [hrf b (embedH k (sPerm h0i) 1 x)]
    rw [embedHNat_eq _ _ 1 (sPerm h1i) hid (hsf h1i) (π b (embedH k (sPerm h0i) 1 x))]
    rfl
  have hp2b_eq : ∀ x : Fin (2 * k + 2),
      embedHNat k (sBwd.getD h0i.1 0) (pPack3 k (fun i => i))
        (pGet3 (repBwd.getD b.1 0) (embedHNat k (pPack3 k (fun i => i)) (sBwd.getD h1i.1 0) x.1)) =
      (π2⁻¹ x).1 := by
    intro x
    rw [embedHNat_eq _ _ 1 (sPerm h1i)⁻¹ hid (hsb h1i) x]
    rw [hrb b (embedH k 1 (sPerm h1i)⁻¹ x)]
    rw [embedHNat_eq _ _ (sPerm h0i)⁻¹ 1 (hsb h0i) hid ((π b)⁻¹ (embedH k 1 (sPerm h1i)⁻¹ x))]
    have hinv : π2⁻¹ = embedH k (sPerm h0i)⁻¹ 1 * (π b)⁻¹ * embedH k 1 (sPerm h1i)⁻¹ := by
      simp only [π2, mul_inv_rev, embedH_inv_eq, inv_one, mul_assoc]
    rw [hinv]; rfl
  have hp2f : ∀ x : Fin (2 * k + 2),
      pGet3 (pPack3 (2 * k + 2) (fun i =>
        embedHNat k (pPack3 k (fun j => j)) (sFwd.getD h1i.1 0)
          (pGet3 (repFwd.getD b.1 0) (embedHNat k (sFwd.getD h0i.1 0) (pPack3 k (fun j => j)) i)))) x.1 =
      (π2 x).1 := by
    intro x
    rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
      rw [hp2f_eq ⟨i, hi⟩]; have := (π2 ⟨i, hi⟩).2; omega) x.1 x.2]
    exact hp2f_eq x
  have hp2b : ∀ x : Fin (2 * k + 2),
      pGet3 (pPack3 (2 * k + 2) (fun i =>
        embedHNat k (sBwd.getD h0i.1 0) (pPack3 k (fun j => j))
          (pGet3 (repBwd.getD b.1 0) (embedHNat k (pPack3 k (fun j => j)) (sBwd.getD h1i.1 0) i)))) x.1 =
      (π2⁻¹ x).1 := by
    intro x
    rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
      rw [hp2b_eq ⟨i, hi⟩]; have := (π2⁻¹ ⟨i, hi⟩).2; omega) x.1 x.2]
    exact hp2b_eq x
  unfold verifySingleHStepNat at h
  dsimp only at h
  split at h
  · exact absurd h (by decide)
  · rename_i q0 hq0
    have hq0_lt : q0 < M := findRange_lt M _ q0 hq0
    split at h
    · exact absurd h (by decide)
    · rename_i q1 hq1
      have hq1_lt : q1 < M := findRange_lt M _ q1 hq1
      split at h
      · exact absurd h (by decide)
      · rename_i p0 hp0
        have hp0_lt : p0 < M := findRange_lt M _ p0 hp0
        split at h
        · exact absurd h (by decide)
        · rename_i p1 hp1
          have hp1_lt : p1 < M := findRange_lt M _ p1 hp1
          rw [Bool.and_eq_true] at h
          let q0f : Fin M := ⟨q0, hq0_lt⟩
          let q1f : Fin M := ⟨q1, hq1_lt⟩
          let p0f : Fin M := ⟨p0, hp0_lt⟩
          let p1f : Fin M := ⟨p1, hp1_lt⟩
          let τ' := embedH k (sPerm p0f) (sPerm p1f) * π c * embedH k (sPerm q0f) (sPerm q1f)
          have hpcq_eq : ∀ x : Fin (2 * k + 2),
              pGet3 (repFwd.getD c.1 0) (embedHNat k (sFwd.getD q0 0) (sFwd.getD q1 0) x.1) =
              ((π c * embedH k (sPerm q0f) (sPerm q1f)) x).1 := by
            intro x
            rw [embedHNat_eq _ _ (sPerm q0f) (sPerm q1f) (hsf q0f) (hsf q1f) x]
            exact hrf c (embedH k (sPerm q0f) (sPerm q1f) x)
          have hpcq : ∀ x : Fin (2 * k + 2),
              pGet3 (pPack3 (2 * k + 2) (fun m =>
                pGet3 (repFwd.getD c.1 0) (embedHNat k (sFwd.getD q0 0) (sFwd.getD q1 0) m))) x.1 =
              ((π c * embedH k (sPerm q0f) (sPerm q1f)) x).1 := by
            intro x
            rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
              rw [hpcq_eq ⟨i, hi⟩]; have := ((π c * embedH k (sPerm q0f) (sPerm q1f)) ⟨i, hi⟩).2; omega) x.1 x.2]
            exact hpcq_eq x
          have hpcf_eq : ∀ x : Fin (2 * k + 2),
              embedHNat k (sFwd.getD p0 0) (sFwd.getD p1 0)
                (pGet3 (pPack3 (2 * k + 2) (fun m =>
                  pGet3 (repFwd.getD c.1 0) (embedHNat k (sFwd.getD q0 0) (sFwd.getD q1 0) m))) x.1) =
              (τ' x).1 := by
            intro x
            rw [hpcq x]
            rw [embedHNat_eq _ _ (sPerm p0f) (sPerm p1f) (hsf p0f) (hsf p1f)
              ((π c * embedH k (sPerm q0f) (sPerm q1f)) x)]
            rfl
          have hpcf : ∀ x : Fin (2 * k + 2),
              pGet3 (pPack3 (2 * k + 2) (fun i =>
                embedHNat k (sFwd.getD p0 0) (sFwd.getD p1 0)
                  (pGet3 (pPack3 (2 * k + 2) (fun m =>
                    pGet3 (repFwd.getD c.1 0) (embedHNat k (sFwd.getD q0 0) (sFwd.getD q1 0) m))) i))) x.1 =
              (τ' x).1 := by
            intro x
            rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
              rw [hpcf_eq ⟨i, hi⟩]; have := (τ' ⟨i, hi⟩).2; omega) x.1 x.2]
            exact hpcf_eq x
          have hpcb_eq : ∀ x : Fin (2 * k + 2),
              embedHNat k (sBwd.getD q0 0) (sBwd.getD q1 0)
                (pGet3 (repBwd.getD c.1 0) (embedHNat k (sBwd.getD p0 0) (sBwd.getD p1 0) x.1)) =
              (τ'⁻¹ x).1 := by
            intro x
            rw [embedHNat_eq _ _ (sPerm p0f)⁻¹ (sPerm p1f)⁻¹ (hsb p0f) (hsb p1f) x]
            rw [hrb c (embedH k (sPerm p0f)⁻¹ (sPerm p1f)⁻¹ x)]
            rw [embedHNat_eq _ _ (sPerm q0f)⁻¹ (sPerm q1f)⁻¹ (hsb q0f) (hsb q1f)
              ((π c)⁻¹ (embedH k (sPerm p0f)⁻¹ (sPerm p1f)⁻¹ x))]
            have hinv : τ'⁻¹ = embedH k (sPerm q0f)⁻¹ (sPerm q1f)⁻¹ * (π c)⁻¹ *
                embedH k (sPerm p0f)⁻¹ (sPerm p1f)⁻¹ := by
              simp only [τ', mul_inv_rev, embedH_inv_eq, mul_assoc]
            rw [hinv]; rfl
          have hpcb : ∀ x : Fin (2 * k + 2),
              pGet3 (pPack3 (2 * k + 2) (fun i =>
                embedHNat k (sBwd.getD q0 0) (sBwd.getD q1 0)
                  (pGet3 (repBwd.getD c.1 0) (embedHNat k (sBwd.getD p0 0) (sBwd.getD p1 0) i)))) x.1 =
              (τ'⁻¹ x).1 := by
            intro x
            rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
              rw [hpcb_eq ⟨i, hi⟩]; have := (τ'⁻¹ ⟨i, hi⟩).2; omega) x.1 x.2]
            exact hpcb_eq x
          have hmul := wbOp_mul_of_checkWBMulNat (d := d) (2 * k + 3) _ _ _ _ _ _ _ _
            (π a) π2 τ' (hrf a) (hrb a) hp2f hp2b hpcf hpcb h.2
          rw [hmul, Matrix.mul_smul, Matrix.smul_mul]
          congr 1
          exact symProj_wbOp_double_coset k d (sPerm p0f) (sPerm p1f) (sPerm q0f) (sPerm q1f) (π c)

def verifySingleHStepWitNat (k M : ℕ) (sFwd sBwd : Array ℕ)
    (p1f p1b pbf pbb pcf0 pcb0 : ℕ)
    (h0i h1i L wit : ℕ) : Bool :=
  let n := 2 * k + 2
  let fuel := 2 * k + 3
  let idS := pPack3 k (fun i => i)
  let p1 := wit % M
  let w1 := wit / M
  let p0 := w1 % M
  let w2 := w1 / M
  let q1 := w2 % M
  let q0 := w2 / M
  if hq : q0 < M then
    let h0f := sFwd.getD h0i 0
    let h0b := sBwd.getD h0i 0
    let h1f := sFwd.getD h1i 0
    let h1b := sBwd.getD h1i 0
    let sq0f := sFwd.getD q0 0
    let sq1f := sFwd.getD q1 0
    let sp0f := sFwd.getD p0 0
    let sp1f := sFwd.getD p1 0
    let sq0b := sBwd.getD q0 0
    let sq1b := sBwd.getD q1 0
    let sp0b := sBwd.getD p0 0
    let sp1b := sBwd.getD p1 0
    let p2f := pPack3 n (fun x => embedHNat k idS h1f (pGet3 pbf (embedHNat k h0f idS x)))
    let p2b := pPack3 n (fun x => embedHNat k h0b idS (pGet3 pbb (embedHNat k idS h1b x)))
    let pcf := pPack3 n (fun x => embedHNat k sp0f sp1f (pGet3 pcf0 (embedHNat k sq0f sq1f x)))
    let pcb := pPack3 n (fun x => embedHNat k sq0b sq1b (pGet3 pcb0 (embedHNat k sp0b sp1b x)))
    let w := computeMidWitnessNat k L fuel p1f p1b p2f p2b pcb
    w.1 && checkWBMulNat k L fuel p1f p1b p2f p2b pcf pcb w.2.2 w.2.1
  else false

lemma symProj_wbOp_mul_of_verifySingleHStepWitNat {k d M N : ℕ} (hk : k ≤ 3) (hM : 0 < M)
    (sPerm : Fin M → Equiv.Perm (Fin k))
    (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (sFwd sBwd repFwd repBwd : Array ℕ)
    (hsf : ∀ i : Fin M, ∀ x : Fin k, pGet3 (sFwd.getD i.1 0) x.1 = (sPerm i x).1)
    (hsb : ∀ i : Fin M, ∀ x : Fin k, pGet3 (sBwd.getD i.1 0) x.1 = ((sPerm i)⁻¹ x).1)
    (hrf : ∀ a : Fin N, ∀ x : Fin (2 * k + 2), pGet3 (repFwd.getD a.1 0) x.1 = (π a x).1)
    (hrb : ∀ a : Fin N, ∀ x : Fin (2 * k + 2), pGet3 (repBwd.getD a.1 0) x.1 = ((π a)⁻¹ x).1)
    (a b c : Fin N) (h0i h1i : Fin M) (L wit : ℕ)
    (h : verifySingleHStepWitNat k M sFwd sBwd
      (repFwd.getD a.1 0) (repBwd.getD a.1 0)
      (repFwd.getD b.1 0) (repBwd.getD b.1 0)
      (repFwd.getD c.1 0) (repBwd.getD c.1 0)
      h0i.1 h1i.1 L wit = true) :
    symProj k d * (wbOp (d := d) (symDual k) (π a) *
      (wbOp (d := d) (symDual k) (embedH k (sPerm h0i) (sPerm h1i)) *
       wbOp (d := d) (symDual k) (π b))) * symProj k d =
    (d : ℂ) ^ L • (symProj k d * wbOp (d := d) (symDual k) (π c) * symProj k d) := by
  rw [wbOp_embedH_mul_any k d (sPerm h0i) (sPerm h1i) (π b)]
  have hid : ∀ x : Fin k, pGet3 (pPack3 k (fun i => i)) x.1 = ((1 : Equiv.Perm (Fin k)) x).1 := by
    intro x
    rw [pGet3_pPack3 k (fun i => i) (fun i hi => by omega) x.1 x.2]
    rfl
  let π2 := embedH k 1 (sPerm h1i) * π b * embedH k (sPerm h0i) 1
  have hp2f_eq : ∀ x : Fin (2 * k + 2),
      embedHNat k (pPack3 k (fun i => i)) (sFwd.getD h1i.1 0)
        (pGet3 (repFwd.getD b.1 0) (embedHNat k (sFwd.getD h0i.1 0) (pPack3 k (fun i => i)) x.1)) =
      (π2 x).1 := by
    intro x
    rw [embedHNat_eq _ _ (sPerm h0i) 1 (hsf h0i) hid x]
    rw [hrf b (embedH k (sPerm h0i) 1 x)]
    rw [embedHNat_eq _ _ 1 (sPerm h1i) hid (hsf h1i) (π b (embedH k (sPerm h0i) 1 x))]
    rfl
  have hp2b_eq : ∀ x : Fin (2 * k + 2),
      embedHNat k (sBwd.getD h0i.1 0) (pPack3 k (fun i => i))
        (pGet3 (repBwd.getD b.1 0) (embedHNat k (pPack3 k (fun i => i)) (sBwd.getD h1i.1 0) x.1)) =
      (π2⁻¹ x).1 := by
    intro x
    rw [embedHNat_eq _ _ 1 (sPerm h1i)⁻¹ hid (hsb h1i) x]
    rw [hrb b (embedH k 1 (sPerm h1i)⁻¹ x)]
    rw [embedHNat_eq _ _ (sPerm h0i)⁻¹ 1 (hsb h0i) hid ((π b)⁻¹ (embedH k 1 (sPerm h1i)⁻¹ x))]
    have hinv : π2⁻¹ = embedH k (sPerm h0i)⁻¹ 1 * (π b)⁻¹ * embedH k 1 (sPerm h1i)⁻¹ := by
      simp only [π2, mul_inv_rev, embedH_inv_eq, inv_one, mul_assoc]
    rw [hinv]; rfl
  have hp2f : ∀ x : Fin (2 * k + 2),
      pGet3 (pPack3 (2 * k + 2) (fun i =>
        embedHNat k (pPack3 k (fun j => j)) (sFwd.getD h1i.1 0)
          (pGet3 (repFwd.getD b.1 0) (embedHNat k (sFwd.getD h0i.1 0) (pPack3 k (fun j => j)) i)))) x.1 =
      (π2 x).1 := by
    intro x
    rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
      rw [hp2f_eq ⟨i, hi⟩]; have := (π2 ⟨i, hi⟩).2; omega) x.1 x.2]
    exact hp2f_eq x
  have hp2b : ∀ x : Fin (2 * k + 2),
      pGet3 (pPack3 (2 * k + 2) (fun i =>
        embedHNat k (sBwd.getD h0i.1 0) (pPack3 k (fun j => j))
          (pGet3 (repBwd.getD b.1 0) (embedHNat k (pPack3 k (fun j => j)) (sBwd.getD h1i.1 0) i)))) x.1 =
      (π2⁻¹ x).1 := by
    intro x
    rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
      rw [hp2b_eq ⟨i, hi⟩]; have := (π2⁻¹ ⟨i, hi⟩).2; omega) x.1 x.2]
    exact hp2b_eq x
  unfold verifySingleHStepWitNat at h
  dsimp only at h
  split_ifs at h with hq0
  · dsimp only at h
    rw [Bool.and_eq_true] at h
    let p1f : Fin M := ⟨wit % M, Nat.mod_lt _ hM⟩
    let p0f : Fin M := ⟨(wit / M) % M, Nat.mod_lt _ hM⟩
    let q1f : Fin M := ⟨((wit / M) / M) % M, Nat.mod_lt _ hM⟩
    let q0f : Fin M := ⟨((wit / M) / M) / M, hq0⟩
    let τ' := embedH k (sPerm p0f) (sPerm p1f) * π c * embedH k (sPerm q0f) (sPerm q1f)
    have hpcf_eq : ∀ x : Fin (2 * k + 2),
        embedHNat k (sFwd.getD p0f.1 0) (sFwd.getD p1f.1 0)
          (pGet3 (repFwd.getD c.1 0) (embedHNat k (sFwd.getD q0f.1 0) (sFwd.getD q1f.1 0) x.1)) =
        (τ' x).1 := by
      intro x
      rw [embedHNat_eq _ _ (sPerm q0f) (sPerm q1f) (hsf q0f) (hsf q1f) x]
      rw [hrf c (embedH k (sPerm q0f) (sPerm q1f) x)]
      rw [embedHNat_eq _ _ (sPerm p0f) (sPerm p1f) (hsf p0f) (hsf p1f)
        (π c (embedH k (sPerm q0f) (sPerm q1f) x))]
      rfl
    have hpcf : ∀ x : Fin (2 * k + 2),
        pGet3 (pPack3 (2 * k + 2) (fun i =>
          embedHNat k (sFwd.getD p0f.1 0) (sFwd.getD p1f.1 0)
            (pGet3 (repFwd.getD c.1 0) (embedHNat k (sFwd.getD q0f.1 0) (sFwd.getD q1f.1 0) i)))) x.1 =
        (τ' x).1 := by
      intro x
      rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
        rw [hpcf_eq ⟨i, hi⟩]; have := (τ' ⟨i, hi⟩).2; omega) x.1 x.2]
      exact hpcf_eq x
    have hpcb_eq : ∀ x : Fin (2 * k + 2),
        embedHNat k (sBwd.getD q0f.1 0) (sBwd.getD q1f.1 0)
          (pGet3 (repBwd.getD c.1 0) (embedHNat k (sBwd.getD p0f.1 0) (sBwd.getD p1f.1 0) x.1)) =
        (τ'⁻¹ x).1 := by
      intro x
      rw [embedHNat_eq _ _ (sPerm p0f)⁻¹ (sPerm p1f)⁻¹ (hsb p0f) (hsb p1f) x]
      rw [hrb c (embedH k (sPerm p0f)⁻¹ (sPerm p1f)⁻¹ x)]
      rw [embedHNat_eq _ _ (sPerm q0f)⁻¹ (sPerm q1f)⁻¹ (hsb q0f) (hsb q1f)
        ((π c)⁻¹ (embedH k (sPerm p0f)⁻¹ (sPerm p1f)⁻¹ x))]
      have hinv : τ'⁻¹ = embedH k (sPerm q0f)⁻¹ (sPerm q1f)⁻¹ * (π c)⁻¹ *
          embedH k (sPerm p0f)⁻¹ (sPerm p1f)⁻¹ := by
        simp only [τ', mul_inv_rev, embedH_inv_eq, mul_assoc]
      rw [hinv]; rfl
    have hpcb : ∀ x : Fin (2 * k + 2),
        pGet3 (pPack3 (2 * k + 2) (fun i =>
          embedHNat k (sBwd.getD q0f.1 0) (sBwd.getD q1f.1 0)
            (pGet3 (repBwd.getD c.1 0) (embedHNat k (sBwd.getD p0f.1 0) (sBwd.getD p1f.1 0) i)))) x.1 =
        (τ'⁻¹ x).1 := by
      intro x
      rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
        rw [hpcb_eq ⟨i, hi⟩]; have := (τ'⁻¹ ⟨i, hi⟩).2; omega) x.1 x.2]
      exact hpcb_eq x
    have hmul := wbOp_mul_of_checkWBMulNat (d := d) (2 * k + 3) _ _ _ _ _ _ _ _
      (π a) π2 τ' (hrf a) (hrb a) hp2f hp2b hpcf hpcb h.2
    rw [hmul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    exact symProj_wbOp_double_coset k d (sPerm p0f) (sPerm p1f) (sPerm q0f) (sPerm q1f) (π c)
  · exact absurd h (by decide)

lemma symOp_mul_of_hListNat {k d M N : ℕ} (hk : k ≤ 3)
    (sPerm : Fin M → Equiv.Perm (Fin k))
    (scale : Fin N → ℚ) (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (sFwd sBwd repFwd repBwd : Array ℕ)
    (hsf : ∀ i : Fin M, ∀ x : Fin k, pGet3 (sFwd.getD i.1 0) x.1 = (sPerm i x).1)
    (hsb : ∀ i : Fin M, ∀ x : Fin k, pGet3 (sBwd.getD i.1 0) x.1 = ((sPerm i)⁻¹ x).1)
    (hrf : ∀ a : Fin N, ∀ x : Fin (2 * k + 2), pGet3 (repFwd.getD a.1 0) x.1 = (π a x).1)
    (hrb : ∀ a : Fin N, ∀ x : Fin (2 * k + 2), pGet3 (repBwd.getD a.1 0) x.1 = ((π a)⁻¹ x).1)
    (hscale_ne : ∀ c : Fin N, scale c ≠ 0)
    (a b : Fin N)
    (hIdx : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → Fin M × Fin M)
    (hIdx_eq : ∀ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      sPerm (hIdx h).1 = h.1 ∧ sPerm (hIdx h).2 = h.2)
    (hOut : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → Fin N × ℕ)
    (hstep : ∀ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      verifySingleHStepNat k M sFwd sBwd repFwd repBwd a.1 b.1 (hOut h).1.1
        (hIdx h).1.1 (hIdx h).2.1 (hOut h).2 = true)
    (intScale : ℚ) (entries : List (Fin N × ℤ))
    (hcoeff : ∀ c : Fin N,
      (scale a * scale b / ((Nat.factorial k : ℚ) * (Nat.factorial k : ℚ))) *
        (∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          if (hOut h).1 = c then ((d : ℚ) ^ (hOut h).2) / scale c else 0) =
      intScale * (entries.foldr (fun (p : Fin N × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0)) :
    symOp k d (scale a) (π a) * symOp k d (scale b) (π b) =
    ((intScale : ℚ) : ℂ) • intLinComb (fun c => symOp k d (scale c) (π c)) entries := by
  rw [symOp_mul_eq_sum_H]
  have hsum : ∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      symProj k d * (wbOp (d := d) (symDual k) (π a) *
        (wbOp (d := d) (symDual k) (embedH k h.1 h.2) * wbOp (d := d) (symDual k) (π b))) * symProj k d =
      ∑ c : Fin N,
        ((∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          if (hOut h).1 = c then (((d : ℚ) ^ (hOut h).2 / scale c : ℚ) : ℂ) else 0)) •
        symOp k d (scale c) (π c) := by
    have hterm : ∀ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        symProj k d * (wbOp (d := d) (symDual k) (π a) *
          (wbOp (d := d) (symDual k) (embedH k h.1 h.2) * wbOp (d := d) (symDual k) (π b))) * symProj k d =
        ∑ c : Fin N,
          (if (hOut h).1 = c then (((d : ℚ) ^ (hOut h).2 / scale c : ℚ) : ℂ) else 0) •
            symOp k d (scale c) (π c) := by
      intro h
      have hmul := symProj_wbOp_mul_of_verifySingleHStepNat (d := d) hk sPerm π sFwd sBwd repFwd repBwd
        hsf hsb hrf hrb a b (hOut h).1 (hIdx h).1 (hIdx h).2 (hOut h).2 (hstep h)
      rw [(hIdx_eq h).1, (hIdx_eq h).2] at hmul
      rw [hmul, Finset.sum_eq_single (hOut h).1]
      · simp only [↓reduceIte, symOp, smul_smul]
        congr 1
        have hne : ((scale (hOut h).1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hscale_ne (hOut h).1
        push_cast; field_simp [hne]
      · intro c _ hc; simp [Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
  rw [hsum, Finset.smul_sum]
  have hrhs : ((intScale : ℚ) : ℂ) • intLinComb (fun c => symOp k d (scale c) (π c)) entries =
      ∑ c : Fin N,
        (((intScale * (entries.foldr (fun (p : Fin N × ℤ) (acc : ℚ) =>
            if p.1 = c then (p.2 : ℚ) + acc else acc) 0) : ℚ) : ℂ)) •
          symOp k d (scale c) (π c) := by
    have hlin : ∀ (l : List (Fin N × ℤ)), intLinComb (fun c => symOp k d (scale c) (π c)) l =
        ∑ c : Fin N,
          ((l.foldr (fun (p : Fin N × ℤ) (acc : ℚ) =>
              if p.1 = c then (p.2 : ℚ) + acc else acc) 0 : ℚ) : ℂ) •
            symOp k d (scale c) (π c) := by
      intro l
      induction l with
      | nil => simp [intLinComb]
      | cons p rest ih =>
        rcases p with ⟨c0, m0⟩
        simp only [intLinComb, List.foldr_cons] at ih ⊢
        rw [ih]
        have hsingle : ((m0 : ℤ) : ℂ) • symOp k d (scale c0) (π c0) =
            ∑ c : Fin N, (if c0 = c then ((m0 : ℤ) : ℂ) else 0) • symOp k d (scale c) (π c) := by
          rw [Finset.sum_eq_single c0]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : c0 = c
        · subst h; simp only [↓reduceIte, ← add_smul]; congr 1; push_cast; ring
        · simp [h]
    rw [hlin entries, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [smul_smul]; congr 1; push_cast; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul]
  congr 1
  have hc := congr_arg (fun q : ℚ => (q : ℂ)) (hcoeff c)
  simpa only [Rat.cast_mul, Rat.cast_sum, apply_ite (fun q : ℚ => (q : ℂ)), Rat.cast_zero] using hc

def checkDoubleCosetEqNat (k M : ℕ) (sFwd : Array ℕ) (p1f p2f : ℕ) : Bool :=
  let n := 2 * k + 2
  match findRange M (fun i =>
    let si := sFwd.getD i 0
    allRange k (fun m => symBlockNat k (pGet3 p2f (pGet3 si m)) == symBlockNat k (pGet3 p1f m))) with
  | none => false
  | some q0 =>
    match findRange M (fun i =>
      let si := sFwd.getD i 0
      allRange k (fun m => symBlockNat k (pGet3 p2f (k + pGet3 si m)) == symBlockNat k (pGet3 p1f (k + m)))) with
    | none => false
    | some q1 =>
      let sq0f := sFwd.getD q0 0
      let sq1f := sFwd.getD q1 0
      let pcq := pPack3 n (fun m => pGet3 p2f (embedHNat k sq0f sq1f m))
      match findRange M (fun i =>
        let si := sFwd.getD i 0
        allRange n (fun m =>
          let y := pGet3 pcq m
          if y < k then pGet3 si y == pGet3 p1f m else true)) with
      | none => false
      | some p0 =>
        match findRange M (fun i =>
          let si := sFwd.getD i 0
          allRange n (fun m =>
            let y := pGet3 pcq m
            if k ≤ y ∧ y < 2 * k then k + pGet3 si (y - k) == pGet3 p1f m else true)) with
        | none => false
        | some p1 =>
          let sp0f := sFwd.getD p0 0
          let sp1f := sFwd.getD p1 0
          allRange n (fun m => embedHNat k sp0f sp1f (pGet3 pcq m) == pGet3 p1f m)

def swap01Nat (k x : ℕ) : ℕ :=
  if x < k then k + x else if x < 2 * k then x - k else x

lemma swap01Nat_eq {k : ℕ} (x : Fin (2 * k + 2)) :
    swap01Nat k x.1 = (swap01Perm k x).1 := by
  simp only [swap01Nat, swap01Perm, Equiv.coe_fn_mk]
  split_ifs <;> rfl

def conjSwap01Pack (k : ℕ) (pf : ℕ) : ℕ :=
  pPack3 (2 * k + 2) (fun i => swap01Nat k (pGet3 pf (swap01Nat k i)))

lemma symOp_eq_of_checkDoubleCosetEqNat {k d M : ℕ} (hk : k ≤ 3) (s : ℚ)
    (sPerm : Fin M → Equiv.Perm (Fin k)) (sFwd : Array ℕ)
    (hsf : ∀ i : Fin M, ∀ x : Fin k, pGet3 (sFwd.getD i.1 0) x.1 = (sPerm i x).1)
    (π1 π2 : Equiv.Perm (Fin (2 * k + 2))) (p1f p2f : ℕ)
    (hf1 : ∀ x : Fin (2 * k + 2), pGet3 p1f x.1 = (π1 x).1)
    (hf2 : ∀ x : Fin (2 * k + 2), pGet3 p2f x.1 = (π2 x).1)
    (h : checkDoubleCosetEqNat k M sFwd p1f p2f = true) :
    symOp k d s π1 = symOp k d s π2 := by
  unfold checkDoubleCosetEqNat at h
  dsimp only at h
  split at h
  · exact absurd h (by decide)
  · rename_i q0 hq0
    have hq0_lt : q0 < M := findRange_lt M _ q0 hq0
    split at h
    · exact absurd h (by decide)
    · rename_i q1 hq1
      have hq1_lt : q1 < M := findRange_lt M _ q1 hq1
      split at h
      · exact absurd h (by decide)
      · rename_i p0 hp0
        have hp0_lt : p0 < M := findRange_lt M _ p0 hp0
        split at h
        · exact absurd h (by decide)
        · rename_i p1 hp1
          have hp1_lt : p1 < M := findRange_lt M _ p1 hp1
          rw [allRange_eq_true] at h
          let q0f : Fin M := ⟨q0, hq0_lt⟩
          let q1f : Fin M := ⟨q1, hq1_lt⟩
          let p0f : Fin M := ⟨p0, hp0_lt⟩
          let p1f' : Fin M := ⟨p1, hp1_lt⟩
          have hEq : embedH k (sPerm p0f) (sPerm p1f') * π2 * embedH k (sPerm q0f) (sPerm q1f) = π1 := by
            ext x
            have hx := h x.1 x.2
            rw [beq_iff_eq] at hx
            have hpcq_eq : ∀ y : Fin (2 * k + 2),
                pGet3 p2f (embedHNat k (sFwd.getD q0 0) (sFwd.getD q1 0) y.1) =
                ((π2 * embedH k (sPerm q0f) (sPerm q1f)) y).1 := by
              intro y
              rw [embedHNat_eq _ _ (sPerm q0f) (sPerm q1f) (hsf q0f) (hsf q1f) y]
              exact hf2 (embedH k (sPerm q0f) (sPerm q1f) y)
            rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
              rw [hpcq_eq ⟨i, hi⟩]; have := ((π2 * embedH k (sPerm q0f) (sPerm q1f)) ⟨i, hi⟩).2; omega) x.1 x.2] at hx
            rw [hpcq_eq x, embedHNat_eq _ _ (sPerm p0f) (sPerm p1f') (hsf p0f) (hsf p1f')
              ((π2 * embedH k (sPerm q0f) (sPerm q1f)) x), hf1 x] at hx
            exact hx
          simp only [symOp]
          rw [← hEq, symProj_wbOp_double_coset]

lemma conjSwap01Pack_eq {k : ℕ} (hk : k ≤ 3) (π : Equiv.Perm (Fin (2 * k + 2))) (pf : ℕ)
    (hf : ∀ x : Fin (2 * k + 2), pGet3 pf x.1 = (π x).1) (x : Fin (2 * k + 2)) :
    pGet3 (conjSwap01Pack k pf) x.1 = ((swap01Perm k * π * swap01Perm k) x).1 := by
  have hfn : ∀ i (hi : i < 2 * k + 2),
      swap01Nat k (pGet3 pf (swap01Nat k i)) = ((swap01Perm k * π * swap01Perm k) ⟨i, hi⟩).1 := by
    intro i hi
    rw [swap01Nat_eq ⟨i, hi⟩, hf (swap01Perm k ⟨i, hi⟩), swap01Nat_eq (π (swap01Perm k ⟨i, hi⟩))]
    rfl
  simp only [conjSwap01Pack]
  rw [pGet3_pPack3 (2 * k + 2) _ (fun i hi => by
    rw [hfn i hi]; have := ((swap01Perm k * π * swap01Perm k) ⟨i, hi⟩).2; omega) x.1 x.2]
  exact hfn x.1 x.2

def checkDoubleCosetWitNat (k M : ℕ) (sFwd : Array ℕ) (p1f p2f wit : ℕ) : Bool :=
  let n := 2 * k + 2
  let p1 := wit % M
  let r1 := wit / M
  let p0 := r1 % M
  let r2 := r1 / M
  let q1 := r2 % M
  let q0 := (r2 / M) % M
  let sp0 := sFwd.getD p0 0
  let sp1 := sFwd.getD p1 0
  let sq0 := sFwd.getD q0 0
  let sq1 := sFwd.getD q1 0
  allRange n (fun m => embedHNat k sp0 sp1 (pGet3 p2f (embedHNat k sq0 sq1 m)) == pGet3 p1f m)

lemma symOp_eq_of_checkDoubleCosetWitNat {k d M : ℕ} (hM : 0 < M) (s : ℚ)
    (sPerm : Fin M → Equiv.Perm (Fin k)) (sFwd : Array ℕ)
    (hsf : ∀ i : Fin M, ∀ x : Fin k, pGet3 (sFwd.getD i.1 0) x.1 = (sPerm i x).1)
    (π1 π2 : Equiv.Perm (Fin (2 * k + 2))) (p1f p2f wit : ℕ)
    (hf1 : ∀ x : Fin (2 * k + 2), pGet3 p1f x.1 = (π1 x).1)
    (hf2 : ∀ x : Fin (2 * k + 2), pGet3 p2f x.1 = (π2 x).1)
    (h : checkDoubleCosetWitNat k M sFwd p1f p2f wit = true) :
    symOp k d s π1 = symOp k d s π2 := by
  unfold checkDoubleCosetWitNat at h
  rw [allRange_eq_true] at h
  let p1f' : Fin M := ⟨wit % M, Nat.mod_lt _ hM⟩
  let p0f : Fin M := ⟨(wit / M) % M, Nat.mod_lt _ hM⟩
  let q1f : Fin M := ⟨((wit / M) / M) % M, Nat.mod_lt _ hM⟩
  let q0f : Fin M := ⟨(((wit / M) / M) / M) % M, Nat.mod_lt _ hM⟩
  have hEq : embedH k (sPerm p0f) (sPerm p1f') * π2 * embedH k (sPerm q0f) (sPerm q1f) = π1 := by
    ext x
    have hx := h x.1 x.2
    rw [beq_iff_eq] at hx
    rw [embedHNat_eq _ _ (sPerm q0f) (sPerm q1f) (hsf q0f) (hsf q1f) x] at hx
    rw [hf2 (embedH k (sPerm q0f) (sPerm q1f) x)] at hx
    rw [embedHNat_eq _ _ (sPerm p0f) (sPerm p1f') (hsf p0f) (hsf p1f')
      (π2 (embedH k (sPerm q0f) (sPerm q1f) x))] at hx
    rw [hf1 x] at hx
    exact hx
  simp only [symOp]
  rw [← hEq, symProj_wbOp_double_coset]

end SymPower

end Entanglement
