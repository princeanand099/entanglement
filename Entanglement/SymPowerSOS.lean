/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerChannel

/-!
# Fast Pure-Nat GMP Gram-Collapsed SOS Positivity & Affine Annihilation Engine

Provides:
1. `haff_of_mul_swap01Perm`: reduces the Section 3 affine annihilation condition
   `∑ b, M (a, i) (b, j) * maxEntVec (d^k) b = 0` directly to the algebraic identity
   `M * symOp k d 1 (swap01Perm k) = 0`.
2. `linComb_posSemidef_of_scaledIntSOS`: pure-`Nat` GMP-accelerated, automatically
   GCD-reduced & support-grouped Gram-collapsed SOS positivity theorem using O(log N)
   strict balanced `NatPairTree` accumulation (zero `Int` arithmetic in kernel reduction,
   zero `Rat.add`, zero big-integer `Nat.pow`).
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace SymPower

/-! ### 1. Affine Annihilation via Right Multiplication by `swap01Perm k` -/

lemma symProj_apply_constZero (k d : ℕ) (hd : 0 < d) (j : Fin d × Fin d)
    (w : Fin (2 * k + 2) → Fin d) :
    let z0 : Fin (2 * k + 2) → Fin d := eK k d ((fun _ => ⟨0, hd⟩, fun _ => ⟨0, hd⟩), j)
    symProj k d w z0 = if w = z0 then 1 else 0 := by
  intro z0
  simp only [symProj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hterm : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      wbOp (d := d) (symDual k) (embedH k p.1 p.2) w z0 = if w = z0 then 1 else 0 := by
    intro ⟨p0, p1⟩
    simp only [wbOp, Matrix.of_apply]
    have hiff :
        (∀ m : Fin (2 * k + 2),
          (if symDual k m then z0 m else w m) =
          (if symDual k (embedH k p0 p1 m) then w (embedH k p0 p1 m) else z0 (embedH k p0 p1 m))) ↔ w = z0 := by
      have hz_inv : ∀ m : Fin (2 * k + 2), z0 (embedH k p0 p1 m) = z0 m := by
        intro m
        by_cases h0 : m.1 < k
        · have hp := (p0 ⟨m.1, h0⟩).2; simp [z0, eK, embedH, h0, hp]
        · by_cases h1 : m.1 < 2 * k
          · have hp1 : ¬ (k + (p1 ⟨m.1 - k, by omega⟩).1 < k) := by omega
            have hp2 : k + (p1 ⟨m.1 - k, by omega⟩).1 < 2 * k := by
              have := (p1 ⟨m.1 - k, by omega⟩).2; omega
            simp [z0, eK, embedH, h0, h1, hp1, hp2]
          · simp [z0, eK, embedH, h0, h1]
      constructor
      · intro h; funext m
        have hm := h m
        rw [symDual_embedH] at hm
        cases hdm : symDual k m
        · rw [hdm] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm; exact hm.trans (hz_inv m)
        · have hcancel : embedH k p0 p1 ((embedH k p0 p1)⁻¹ m) = m := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          have hm' := h ((embedH k p0 p1)⁻¹ m)
          rw [symDual_embedH, hcancel] at hm'
          have hdm' : symDual k ((embedH k p0 p1)⁻¹ m) = true := by
            have := symDual_embedH k p0 p1 ((embedH k p0 p1)⁻¹ m)
            rw [hcancel] at this; exact this.symm.trans hdm
          rw [hdm'] at hm'; simp only [↓reduceIte] at hm'
          have hz' := hz_inv ((embedH k p0 p1)⁻¹ m)
          rw [hcancel] at hz'
          exact hm'.symm.trans hz'.symm
      · rintro rfl m
        rw [symDual_embedH]
        cases hdm : symDual k m <;> simp [hdm, hz_inv m]
    by_cases h : w = z0
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hne : ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  by_cases h : w = z0
  · rw [if_pos h, mul_one]; push_cast; exact one_div_mul_cancel hne
  · simp [h]

lemma haff_of_mul_swap01Perm {k d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin (2 * k + 2) → Fin d) (Fin (2 * k + 2) → Fin d) ℂ)
    (hM_proj : M * symProj k d = M)
    (hM_zero : M * symOp k d 1 (swap01Perm k) = 0) :
    ∀ (a : Fin (d ^ k) × Fin (d ^ k)) (i j : Fin d × Fin d),
      ∑ b : Fin (d ^ k) × Fin (d ^ k),
        (M.submatrix (eKFin k d) (eKFin k d)) (a, i) (b, j) * maxEntVec (d ^ k) b = 0 := by
  intro a i j
  let x : Fin (2 * k + 2) → Fin d := eKFin k d (a, i)
  let z0 : Fin (2 * k + 2) → Fin d := eK k d ((fun _ => ⟨0, hd⟩, fun _ => ⟨0, hd⟩), j)
  have h0 : (M * wbOp (d := d) (symDual k) (swap01Perm k) * symProj k d) x z0 = 0 := by
    have heq : M * symOp k d 1 (swap01Perm k) =
        M * wbOp (d := d) (symDual k) (swap01Perm k) * symProj k d := by
      simp only [symOp, show ((1 : ℚ) : ℂ) = 1 by norm_num, one_smul]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hM_proj]
    rw [← heq, hM_zero]; rfl
  have hstep1 : (M * wbOp (d := d) (symDual k) (swap01Perm k) * symProj k d) x z0 =
      (M * wbOp (d := d) (symDual k) (swap01Perm k)) x z0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single z0]
    · rw [symProj_apply_constZero k d hd j z0, if_pos rfl, mul_one]
    · intro w _ hw; rw [symProj_apply_constZero k d hd j w, if_neg hw, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hstep1] at h0
  rw [← h0]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  -- Reindex `∑ y` via `eKFin k d`
  symm
  rw [Fintype.sum_equiv (eKFin k d).symm _
    (fun p : (Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d) =>
      M x (eKFin k d p) * wbOp (d := d) (symDual k) (swap01Perm k) (eKFin k d p) z0)
    (fun y => by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [wbOp, Matrix.of_apply, maxEntVec]
    have hiff :
        (∀ m : Fin (2 * k + 2),
          (if symDual k m then z0 m else eKFin k d (b, j) m) =
          (if symDual k (swap01Perm k m) then eKFin k d (b, j) (swap01Perm k m) else z0 (swap01Perm k m))) ↔ b.1 = b.2 := by
      constructor
      · intro h
        apply (finPowEquiv k d).injective
        funext r
        have hm := h ⟨r.1, by omega⟩
        have h1 : symDual k ⟨r.1, by omega⟩ = false := by simp [symDual, r.2]
        have h2 : swap01Perm k ⟨r.1, by omega⟩ = ⟨k + r.1, by omega⟩ := by
          ext; simp [swap01Perm, r.2]
        have h3 : symDual k ⟨k + r.1, by omega⟩ = true := by simp [symDual]; omega
        rw [h1, h2, h3] at hm
        have hlt1 : ¬ (k + r.1 < k) := by omega
        have hlt2 : k + r.1 < 2 * k := by omega
        have hsub : k + r.1 - k = r.1 := by omega
        simpa [eKFin, eK, hlt1, hlt2, hsub, r.2] using hm
      · intro hb m
        by_cases h1 : m.1 < k
        · have hd1 : symDual k m = false := by simp [symDual]; omega
          have hsw : swap01Perm k m = ⟨k + m.1, by omega⟩ := by ext; simp [swap01Perm, h1]
          have hd2 : symDual k (swap01Perm k m) = true := by rw [hsw]; simp [symDual]; omega
          rw [hd1, hd2, hsw]
          have hlt1 : ¬ (k + m.1 < k) := by omega
          have hlt2 : k + m.1 < 2 * k := by omega
          have hsub : k + m.1 - k = m.1 := by omega
          simp [eKFin, eK, h1, hlt1, hlt2, hsub, hb]
        · by_cases h2 : m.1 < 2 * k
          · have hd1 : symDual k m = true := by simp [symDual]; omega
            have hsw : swap01Perm k m = ⟨m.1 - k, by omega⟩ := by ext; simp [swap01Perm, h1, h2]
            have hd2 : symDual k (swap01Perm k m) = false := by rw [hsw]; simp [symDual]; omega
            rw [hd1, hd2, hsw]
            have hlt : m.1 - k < k := by omega
            simp [z0, eK, h1, h2, hlt]
          · have hd1 : symDual k m = false := by simp [symDual]; omega
            have hsw : swap01Perm k m = m := by ext; simp [swap01Perm, h1, h2]
            rw [hd1, hsw]
            have h2k : ¬ (2 * k < k) := by omega
            by_cases h3 : m.1 = 2 * k
            · simp [eKFin, eK, z0, h1, h2, h3, h2k]
            · simp [eKFin, eK, z0, h1, h2, h3]
    by_cases hb : b.1 = b.2
    · rw [if_pos (hiff.mpr hb), if_pos hb]
    · rw [if_neg (fun h' => hb (hiff.mp h')), if_neg hb]
  · intro j' _ hj'
    suffices h0' : wbOp (d := d) (symDual k) (swap01Perm k) (eKFin k d (b, j')) z0 = 0 by
      rw [h0', mul_zero]
    simp only [wbOp, Matrix.of_apply]
    suffices hnot : ¬ ∀ m : Fin (2 * k + 2),
        (if symDual k m then z0 m else eKFin k d (b, j') m) =
        (if symDual k (swap01Perm k m) then eKFin k d (b, j') (swap01Perm k m) else z0 (swap01Perm k m)) by simp [hnot]
    intro h
    apply hj'; apply Prod.ext
    · have hm := h ⟨2 * k, by omega⟩
      have hlt1 : ¬ (2 * k < k) := by omega
      have hlt2 : ¬ (2 * k < 2 * k) := by omega
      have hsw : swap01Perm k ⟨2 * k, by omega⟩ = ⟨2 * k, by omega⟩ := by ext; simp [swap01Perm, hlt1, hlt2]
      have hd1 : symDual k ⟨2 * k, by omega⟩ = false := by simp [symDual, hlt1, hlt2]
      rw [hsw, hd1] at hm; simpa [eKFin, eK, z0, hlt1, hlt2] using hm
    · have hm := h ⟨2 * k + 1, by omega⟩
      have hlt1 : ¬ (2 * k + 1 < k) := by omega
      have hlt2 : ¬ (2 * k + 1 < 2 * k) := by omega
      have hne : 2 * k + 1 ≠ 2 * k := by omega
      have hsw : swap01Perm k ⟨2 * k + 1, by omega⟩ = ⟨2 * k + 1, by omega⟩ := by ext; simp [swap01Perm, hlt1, hlt2]
      have hd1 : symDual k ⟨2 * k + 1, by omega⟩ = false := by simp [symDual, hlt1, hlt2]
      rw [hsw, hd1] at hm; simpa [eKFin, eK, z0, hlt1, hlt2, hne] using hm
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Pure-Nat GMP-Accelerated 4-Way Tree (`NatPairQTree`) SOS Positivity Engine -/

/-- Sum of `List (Fin N × ℤ)` against basis matrices `T`. -/
def intLinComb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (v : List (Fin N × ℤ)) : Matrix ι ι ℂ :=
  v.foldr (fun (a, na) acc => ((na : ℤ) : ℂ) • T a + acc) 0

/-- Forces WHNF evaluation of a `Nat` to a canonical GMP literal before passing it to `f`,
preventing call-by-name re-evaluation inside Lean 4's kernel. -/
private def forceNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.add k 1)

private lemma forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

/-- Balanced 4-way tree of `(pos, neg) : ℕ × ℕ` pairs for O(log_4 N) kernel updates
using 100% GMP-accelerated `Nat` arithmetic and zero `ite` in the hot path:
depth 3 covers `N ≤ 64`, depth 4 covers `N ≤ 256`. -/
private inductive NatPairQTree
  | leaf (p n : ℕ)
  | node4 (c0 c1 c2 c3 : NatPairQTree)

private def forceTree {α : Type*} : NatPairQTree → (NatPairQTree → α) → α
  | .leaf p n, f => f (.leaf p n)
  | .node4 c0 c1 c2 c3, f => f (.node4 c0 c1 c2 c3)

private lemma forceTree_eq {α : Type*} (t : NatPairQTree) (f : NatPairQTree → α) :
    forceTree t f = f t := by
  cases t <;> rfl

private def NatPairQTree.zero : ℕ → NatPairQTree
  | 0 => .leaf 0 0
  | d + 1 =>
    let t := NatPairQTree.zero d
    .node4 t t t t

private def NatPairQTree.mkLeafP (n : ℕ) : ℕ → NatPairQTree
  | 0 => .leaf 0 n
  | k + 1 => .leaf (Nat.add k 1) n

private def NatPairQTree.mkLeafN (p : ℕ) : ℕ → NatPairQTree
  | 0 => .leaf p 0
  | k + 1 => .leaf p (Nat.add k 1)

private def NatPairQTree.mkLeafPN : ℕ → ℕ → NatPairQTree
  | 0, 0 => .leaf 0 0
  | 0, m + 1 => .leaf 0 (Nat.add m 1)
  | k + 1, 0 => .leaf (Nat.add k 1) 0
  | k + 1, m + 1 => .leaf (Nat.add k 1) (Nat.add m 1)

private lemma NatPairQTree.mkLeafP_eq (n p : ℕ) : NatPairQTree.mkLeafP n p = .leaf p n := by
  cases p <;> rfl

private lemma NatPairQTree.mkLeafN_eq (p n : ℕ) : NatPairQTree.mkLeafN p n = .leaf p n := by
  cases n <;> rfl

private lemma NatPairQTree.mkLeafPN_eq (p n : ℕ) : NatPairQTree.mkLeafPN p n = .leaf p n := by
  cases p <;> cases n <;> rfl

private def NatPairQTree.getP : NatPairQTree → ℕ → ℕ
  | .leaf p _, _ => p
  | .node4 c0 c1 c2 c3, idx =>
    match Nat.mod idx 4 with
    | 0 => c0.getP (Nat.div idx 4)
    | 1 => c1.getP (Nat.div idx 4)
    | 2 => c2.getP (Nat.div idx 4)
    | _ => c3.getP (Nat.div idx 4)

private def NatPairQTree.getN : NatPairQTree → ℕ → ℕ
  | .leaf _ n, _ => n
  | .node4 c0 c1 c2 c3, idx =>
    match Nat.mod idx 4 with
    | 0 => c0.getN (Nat.div idx 4)
    | 1 => c1.getN (Nat.div idx 4)
    | 2 => c2.getN (Nat.div idx 4)
    | _ => c3.getN (Nat.div idx 4)

private def NatPairQTree.getPN : NatPairQTree → ℕ → ℕ × ℕ
  | .leaf p n, _ => (p, n)
  | .node4 c0 c1 c2 c3, idx =>
    match Nat.mod idx 4 with
    | 0 => c0.getPN (Nat.div idx 4)
    | 1 => c1.getPN (Nat.div idx 4)
    | 2 => c2.getPN (Nat.div idx 4)
    | _ => c3.getPN (Nat.div idx 4)

private lemma NatPairQTree.getPN_eq (t : NatPairQTree) (idx : ℕ) :
    t.getPN idx = (t.getP idx, t.getN idx) := by
  induction t generalizing idx with
  | leaf p n => rfl
  | node4 c0 c1 c2 c3 ih0 ih1 ih2 ih3 =>
    simp only [NatPairQTree.getPN, NatPairQTree.getP, NatPairQTree.getN]
    match Nat.mod idx 4 with
    | 0 => exact ih0 _
    | 1 => exact ih1 _
    | 2 => exact ih2 _
    | _ + 3 => exact ih3 _

/-- Signed value at leaf `idx` (used only in proofs, never in kernel evaluation). -/
private def NatPairQTree.getZ (t : NatPairQTree) (idx : ℕ) : ℤ :=
  (t.getP idx : ℤ) - (t.getN idx : ℤ)

private def NatPairQTree.addPos : NatPairQTree → ℕ → ℕ → NatPairQTree
  | .leaf p n, _, x => NatPairQTree.mkLeafP n (Nat.add p x)
  | .node4 c0 c1 c2 c3, idx, x =>
    match Nat.mod idx 4 with
    | 0 => forceTree (c0.addPos (Nat.div idx 4) x) fun c0' => .node4 c0' c1 c2 c3
    | 1 => forceTree (c1.addPos (Nat.div idx 4) x) fun c1' => .node4 c0 c1' c2 c3
    | 2 => forceTree (c2.addPos (Nat.div idx 4) x) fun c2' => .node4 c0 c1 c2' c3
    | _ => forceTree (c3.addPos (Nat.div idx 4) x) fun c3' => .node4 c0 c1 c2 c3'

private def NatPairQTree.addNeg : NatPairQTree → ℕ → ℕ → NatPairQTree
  | .leaf p n, _, x => NatPairQTree.mkLeafN p (Nat.add n x)
  | .node4 c0 c1 c2 c3, idx, x =>
    match Nat.mod idx 4 with
    | 0 => forceTree (c0.addNeg (Nat.div idx 4) x) fun c0' => .node4 c0' c1 c2 c3
    | 1 => forceTree (c1.addNeg (Nat.div idx 4) x) fun c1' => .node4 c0 c1' c2 c3
    | 2 => forceTree (c2.addNeg (Nat.div idx 4) x) fun c2' => .node4 c0 c1 c2' c3
    | _ => forceTree (c3.addNeg (Nat.div idx 4) x) fun c3' => .node4 c0 c1 c2 c3'

private def NatPairQTree.addTree : NatPairQTree → NatPairQTree → NatPairQTree
  | .leaf p1 n1, .leaf p2 n2 => NatPairQTree.mkLeafPN (Nat.add p1 p2) (Nat.add n1 n2)
  | .node4 a1 b1 c1 d1, .node4 a2 b2 c2 d2 =>
    forceTree (a1.addTree a2) fun a =>
    forceTree (b1.addTree b2) fun b =>
    forceTree (c1.addTree c2) fun c =>
    forceTree (d1.addTree d2) fun d =>
      .node4 a b c d
  | t1, _ => t1

private def NatPairQTree.allLeaves (N : ℕ) (f : ℕ → ℕ → ℕ → Bool) :
    NatPairQTree → ℕ → ℕ → Bool
  | .leaf p n, base, _ =>
    match Nat.ble N base with
    | true => true
    | false => f base p n
  | .node4 c0 c1 c2 c3, base, stride =>
    match Nat.ble N base with
    | true => true
    | false =>
      let s4 := Nat.mul 4 stride
      let b1 := Nat.add base stride
      let b2 := Nat.add b1 stride
      let b3 := Nat.add b2 stride
      c0.allLeaves N f base s4 &&
      c1.allLeaves N f b1 s4 &&
      c2.allLeaves N f b2 s4 &&
      c3.allLeaves N f b3 s4

private def NatPairQTree.foldLeaves (N : ℕ) (f : NatPairQTree → ℕ → ℕ → ℕ → NatPairQTree) :
    NatPairQTree → ℕ → ℕ → NatPairQTree → NatPairQTree
  | .leaf p n, base, _, acc =>
    match Nat.ble N base with
    | true => acc
    | false => f acc base p n
  | .node4 c0 c1 c2 c3, base, stride, acc =>
    match Nat.ble N base with
    | true => acc
    | false =>
      let s4 := Nat.mul 4 stride
      let b1 := Nat.add base stride
      let b2 := Nat.add b1 stride
      let b3 := Nat.add b2 stride
      let a0 := c0.foldLeaves N f base s4 acc
      let a1 := c1.foldLeaves N f b1 s4 a0
      let a2 := c2.foldLeaves N f b2 s4 a1
      c3.foldLeaves N f b3 s4 a2

private def NatPairQTree.Full : ℕ → NatPairQTree → Prop
  | 0, .leaf _ _ => True
  | d + 1, .node4 c0 c1 c2 c3 => c0.Full d ∧ c1.Full d ∧ c2.Full d ∧ c3.Full d
  | _, _ => False

private lemma NatPairQTree.zero_full (d : ℕ) : (NatPairQTree.zero d).Full d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih, ih, ih⟩

private lemma NatPairQTree.getP_zero (d idx : ℕ) : (NatPairQTree.zero d).getP idx = 0 := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih =>
    simp only [NatPairQTree.zero, NatPairQTree.getP]
    match Nat.mod idx 4 with
    | 0 => exact ih _
    | 1 => exact ih _
    | 2 => exact ih _
    | _ + 3 => exact ih _

private lemma NatPairQTree.getN_zero (d idx : ℕ) : (NatPairQTree.zero d).getN idx = 0 := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih =>
    simp only [NatPairQTree.zero, NatPairQTree.getN]
    match Nat.mod idx 4 with
    | 0 => exact ih _
    | 1 => exact ih _
    | 2 => exact ih _
    | _ + 3 => exact ih _

private lemma NatPairQTree.getZ_zero (d idx : ℕ) : (NatPairQTree.zero d).getZ idx = 0 := by
  simp [NatPairQTree.getZ, NatPairQTree.getP_zero, NatPairQTree.getN_zero]

private lemma NatPairQTree.addPos_full (d : ℕ) (t : NatPairQTree) (idx x : ℕ) (ht : t.Full d) :
    (t.addPos idx x).Full d := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf p n => simp [NatPairQTree.addPos, NatPairQTree.mkLeafP_eq, NatPairQTree.Full]
    | node4 _ _ _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node4 c0 c1 c2 c3 =>
      simp only [NatPairQTree.addPos, forceTree_eq]
      match Nat.mod idx 4 with
      | 0 => dsimp only; exact ⟨ih c0 _ ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩
      | 1 => dsimp only; exact ⟨ht.1, ih c1 _ ht.2.1, ht.2.2.1, ht.2.2.2⟩
      | 2 => dsimp only; exact ⟨ht.1, ht.2.1, ih c2 _ ht.2.2.1, ht.2.2.2⟩
      | _ + 3 => dsimp only; exact ⟨ht.1, ht.2.1, ht.2.2.1, ih c3 _ ht.2.2.2⟩

private lemma NatPairQTree.addNeg_full (d : ℕ) (t : NatPairQTree) (idx x : ℕ) (ht : t.Full d) :
    (t.addNeg idx x).Full d := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf p n => simp [NatPairQTree.addNeg, NatPairQTree.mkLeafN_eq, NatPairQTree.Full]
    | node4 _ _ _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node4 c0 c1 c2 c3 =>
      simp only [NatPairQTree.addNeg, forceTree_eq]
      match Nat.mod idx 4 with
      | 0 => dsimp only; exact ⟨ih c0 _ ht.1, ht.2.1, ht.2.2.1, ht.2.2.2⟩
      | 1 => dsimp only; exact ⟨ht.1, ih c1 _ ht.2.1, ht.2.2.1, ht.2.2.2⟩
      | 2 => dsimp only; exact ⟨ht.1, ht.2.1, ih c2 _ ht.2.2.1, ht.2.2.2⟩
      | _ + 3 => dsimp only; exact ⟨ht.1, ht.2.1, ht.2.2.1, ih c3 _ ht.2.2.2⟩

private lemma NatPairQTree.getP_addPos (d : ℕ) (t : NatPairQTree) (idx k x : ℕ)
    (ht : t.Full d) (hi : idx < 4 ^ d) (hk : k < 4 ^ d) :
    (t.addPos idx x).getP k = t.getP k + if k = idx then x else 0 := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf p n =>
      have hki : k = idx := by omega
      simp [NatPairQTree.addPos, NatPairQTree.mkLeafP_eq, NatPairQTree.getP, hki]
    | node4 _ _ _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node4 c0 c1 c2 c3 =>
      have hi' : idx / 4 < 4 ^ d := by rw [pow_succ] at hi; omega
      have hk' : k / 4 < 4 ^ d := by rw [pow_succ] at hk; omega
      have hmi : idx % 4 < 4 := Nat.mod_lt idx (by omega)
      have hmk : k % 4 < 4 := Nat.mod_lt k (by omega)
      simp only [NatPairQTree.addPos, forceTree_eq]
      cases h1 : Nat.mod idx 4 with
      | zero =>
        dsimp only; simp only [NatPairQTree.getP]
        have h1' : idx % 4 = 0 := h1
        cases h2 : Nat.mod k 4 with
        | zero =>
          dsimp only
          have h2' : k % 4 = 0 := h2
          rw [ih c0 (Nat.div idx 4) (Nat.div k 4) ht.1 hi' hk']
          have hiff : (Nat.div k 4 = Nat.div idx 4) ↔ (k = idx) := by change (k / 4 = idx / 4) ↔ (k = idx); omega
          by_cases hki : k = idx
          · simp [hki, hiff.mpr hki]
          · simp [hki, mt hiff.mp hki]
        | succ m =>
          have h2' : k % 4 = m + 1 := h2
          have hne : k ≠ idx := by omega
          cases m with
          | zero => dsimp only; simp [hne]
          | succ m =>
            cases m with
            | zero => dsimp only; simp [hne]
            | succ m => dsimp only; simp [hne]
      | succ n =>
        cases n with
        | zero =>
          dsimp only; simp only [NatPairQTree.getP]
          have h1' : idx % 4 = 1 := h1
          cases h2 : Nat.mod k 4 with
          | zero =>
            dsimp only
            have h2' : k % 4 = 0 := h2; have hne : k ≠ idx := by omega; simp [hne]
          | succ m =>
            have h2' : k % 4 = m + 1 := h2
            cases m with
            | zero =>
              dsimp only
              rw [ih c1 (Nat.div idx 4) (Nat.div k 4) ht.2.1 hi' hk']
              have hiff : (Nat.div k 4 = Nat.div idx 4) ↔ (k = idx) := by change (k / 4 = idx / 4) ↔ (k = idx); omega
              by_cases hki : k = idx
              · simp [hki, hiff.mpr hki]
              · simp [hki, mt hiff.mp hki]
            | succ m =>
              have hne : k ≠ idx := by omega
              cases m with
              | zero => dsimp only; simp [hne]
              | succ m => dsimp only; simp [hne]
        | succ n =>
          cases n with
          | zero =>
            dsimp only; simp only [NatPairQTree.getP]
            have h1' : idx % 4 = 2 := h1
            cases h2 : Nat.mod k 4 with
            | zero =>
              dsimp only
              have h2' : k % 4 = 0 := h2; have hne : k ≠ idx := by omega; simp [hne]
            | succ m =>
              have h2' : k % 4 = m + 1 := h2
              cases m with
              | zero => dsimp only; have hne : k ≠ idx := by omega; simp [hne]
              | succ m =>
                cases m with
                | zero =>
                  dsimp only
                  rw [ih c2 (Nat.div idx 4) (Nat.div k 4) ht.2.2.1 hi' hk']
                  have hiff : (Nat.div k 4 = Nat.div idx 4) ↔ (k = idx) := by change (k / 4 = idx / 4) ↔ (k = idx); omega
                  by_cases hki : k = idx
                  · simp [hki, hiff.mpr hki]
                  · simp [hki, mt hiff.mp hki]
                | succ m => dsimp only; have hne : k ≠ idx := by omega; simp [hne]
          | succ n =>
            dsimp only; simp only [NatPairQTree.getP]
            have h1' : idx % 4 = n + 3 := h1
            have hn0 : n = 0 := by omega
            cases h2 : Nat.mod k 4 with
            | zero =>
              dsimp only
              have h2' : k % 4 = 0 := h2; have hne : k ≠ idx := by omega; simp [hne]
            | succ m =>
              have h2' : k % 4 = m + 1 := h2
              cases m with
              | zero => dsimp only; have hne : k ≠ idx := by omega; simp [hne]
              | succ m =>
                cases m with
                | zero => dsimp only; have hne : k ≠ idx := by omega; simp [hne]
                | succ m =>
                  dsimp only
                  have hm0 : m = 0 := by omega
                  rw [ih c3 (Nat.div idx 4) (Nat.div k 4) ht.2.2.2 hi' hk']
                  have hiff : (Nat.div k 4 = Nat.div idx 4) ↔ (k = idx) := by change (k / 4 = idx / 4) ↔ (k = idx); omega
                  by_cases hki : k = idx
                  · simp [hki, hiff.mpr hki]
                  · simp [hki, mt hiff.mp hki]

private lemma NatPairQTree.getN_addPos (d : ℕ) (t : NatPairQTree) (idx k x : ℕ) (ht : t.Full d) :
    (t.addPos idx x).getN k = t.getN k := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf p n => simp [NatPairQTree.addPos, NatPairQTree.mkLeafP_eq, NatPairQTree.getN]
    | node4 _ _ _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node4 c0 c1 c2 c3 =>
      simp only [NatPairQTree.addPos, forceTree_eq]
      cases Nat.mod idx 4 with
      | zero =>
        dsimp only; simp only [NatPairQTree.getN]
        cases Nat.mod k 4 with
        | zero => dsimp only; exact ih c0 _ _ ht.1
        | succ m => cases m with | zero => rfl | succ m => cases m <;> rfl
      | succ n =>
        cases n with
        | zero =>
          dsimp only; simp only [NatPairQTree.getN]
          cases Nat.mod k 4 with
          | zero => rfl
          | succ m => cases m with | zero => dsimp only; exact ih c1 _ _ ht.2.1 | succ m => cases m <;> rfl
        | succ n =>
          cases n with
          | zero =>
            dsimp only; simp only [NatPairQTree.getN]
            cases Nat.mod k 4 with
            | zero => rfl
            | succ m => cases m with | zero => rfl | succ m => cases m with | zero => dsimp only; exact ih c2 _ _ ht.2.2.1 | succ _ => rfl
          | succ n =>
            dsimp only; simp only [NatPairQTree.getN]
            cases Nat.mod k 4 with
            | zero => rfl
            | succ m => cases m with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => dsimp only; exact ih c3 _ _ ht.2.2.2

private lemma NatPairQTree.getN_addNeg (d : ℕ) (t : NatPairQTree) (idx k x : ℕ)
    (ht : t.Full d) (hi : idx < 4 ^ d) (hk : k < 4 ^ d) :
    (t.addNeg idx x).getN k = t.getN k + if k = idx then x else 0 := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf p n =>
      have hki : k = idx := by omega
      simp [NatPairQTree.addNeg, NatPairQTree.mkLeafN_eq, NatPairQTree.getN, hki]
    | node4 _ _ _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node4 c0 c1 c2 c3 =>
      have hi' : idx / 4 < 4 ^ d := by rw [pow_succ] at hi; omega
      have hk' : k / 4 < 4 ^ d := by rw [pow_succ] at hk; omega
      have hmi : idx % 4 < 4 := Nat.mod_lt idx (by omega)
      have hmk : k % 4 < 4 := Nat.mod_lt k (by omega)
      simp only [NatPairQTree.addNeg, forceTree_eq]
      cases h1 : Nat.mod idx 4 with
      | zero =>
        dsimp only; simp only [NatPairQTree.getN]
        have h1' : idx % 4 = 0 := h1
        cases h2 : Nat.mod k 4 with
        | zero =>
          dsimp only
          have h2' : k % 4 = 0 := h2
          rw [ih c0 (Nat.div idx 4) (Nat.div k 4) ht.1 hi' hk']
          have hiff : (Nat.div k 4 = Nat.div idx 4) ↔ (k = idx) := by change (k / 4 = idx / 4) ↔ (k = idx); omega
          by_cases hki : k = idx
          · simp [hki, hiff.mpr hki]
          · simp [hki, mt hiff.mp hki]
        | succ m =>
          have h2' : k % 4 = m + 1 := h2
          have hne : k ≠ idx := by omega
          cases m with
          | zero => dsimp only; simp [hne]
          | succ m =>
            cases m with
            | zero => dsimp only; simp [hne]
            | succ m => dsimp only; simp [hne]
      | succ n =>
        cases n with
        | zero =>
          dsimp only; simp only [NatPairQTree.getN]
          have h1' : idx % 4 = 1 := h1
          cases h2 : Nat.mod k 4 with
          | zero =>
            dsimp only
            have h2' : k % 4 = 0 := h2; have hne : k ≠ idx := by omega; simp [hne]
          | succ m =>
            have h2' : k % 4 = m + 1 := h2
            cases m with
            | zero =>
              dsimp only
              rw [ih c1 (Nat.div idx 4) (Nat.div k 4) ht.2.1 hi' hk']
              have hiff : (Nat.div k 4 = Nat.div idx 4) ↔ (k = idx) := by change (k / 4 = idx / 4) ↔ (k = idx); omega
              by_cases hki : k = idx
              · simp [hki, hiff.mpr hki]
              · simp [hki, mt hiff.mp hki]
            | succ m =>
              have hne : k ≠ idx := by omega
              cases m with
              | zero => dsimp only; simp [hne]
              | succ m => dsimp only; simp [hne]
        | succ n =>
          cases n with
          | zero =>
            dsimp only; simp only [NatPairQTree.getN]
            have h1' : idx % 4 = 2 := h1
            cases h2 : Nat.mod k 4 with
            | zero =>
              dsimp only
              have h2' : k % 4 = 0 := h2; have hne : k ≠ idx := by omega; simp [hne]
            | succ m =>
              have h2' : k % 4 = m + 1 := h2
              cases m with
              | zero => dsimp only; have hne : k ≠ idx := by omega; simp [hne]
              | succ m =>
                cases m with
                | zero =>
                  dsimp only
                  rw [ih c2 (Nat.div idx 4) (Nat.div k 4) ht.2.2.1 hi' hk']
                  have hiff : (Nat.div k 4 = Nat.div idx 4) ↔ (k = idx) := by change (k / 4 = idx / 4) ↔ (k = idx); omega
                  by_cases hki : k = idx
                  · simp [hki, hiff.mpr hki]
                  · simp [hki, mt hiff.mp hki]
                | succ m => dsimp only; have hne : k ≠ idx := by omega; simp [hne]
          | succ n =>
            dsimp only; simp only [NatPairQTree.getN]
            have h1' : idx % 4 = n + 3 := h1
            have hn0 : n = 0 := by omega
            cases h2 : Nat.mod k 4 with
            | zero =>
              dsimp only
              have h2' : k % 4 = 0 := h2; have hne : k ≠ idx := by omega; simp [hne]
            | succ m =>
              have h2' : k % 4 = m + 1 := h2
              cases m with
              | zero => dsimp only; have hne : k ≠ idx := by omega; simp [hne]
              | succ m =>
                cases m with
                | zero => dsimp only; have hne : k ≠ idx := by omega; simp [hne]
                | succ m =>
                  dsimp only
                  have hm0 : m = 0 := by omega
                  rw [ih c3 (Nat.div idx 4) (Nat.div k 4) ht.2.2.2 hi' hk']
                  have hiff : (Nat.div k 4 = Nat.div idx 4) ↔ (k = idx) := by change (k / 4 = idx / 4) ↔ (k = idx); omega
                  by_cases hki : k = idx
                  · simp [hki, hiff.mpr hki]
                  · simp [hki, mt hiff.mp hki]

private lemma NatPairQTree.getP_addNeg (d : ℕ) (t : NatPairQTree) (idx k x : ℕ) (ht : t.Full d) :
    (t.addNeg idx x).getP k = t.getP k := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf p n => simp [NatPairQTree.addNeg, NatPairQTree.mkLeafN_eq, NatPairQTree.getP]
    | node4 _ _ _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node4 c0 c1 c2 c3 =>
      simp only [NatPairQTree.addNeg, forceTree_eq]
      cases Nat.mod idx 4 with
      | zero =>
        dsimp only; simp only [NatPairQTree.getP]
        cases Nat.mod k 4 with
        | zero => dsimp only; exact ih c0 _ _ ht.1
        | succ m => cases m with | zero => rfl | succ m => cases m <;> rfl
      | succ n =>
        cases n with
        | zero =>
          dsimp only; simp only [NatPairQTree.getP]
          cases Nat.mod k 4 with
          | zero => rfl
          | succ m => cases m with | zero => dsimp only; exact ih c1 _ _ ht.2.1 | succ m => cases m <;> rfl
        | succ n =>
          cases n with
          | zero =>
            dsimp only; simp only [NatPairQTree.getP]
            cases Nat.mod k 4 with
            | zero => rfl
            | succ m => cases m with | zero => rfl | succ m => cases m with | zero => dsimp only; exact ih c2 _ _ ht.2.2.1 | succ _ => rfl
          | succ n =>
            dsimp only; simp only [NatPairQTree.getP]
            cases Nat.mod k 4 with
            | zero => rfl
            | succ m => cases m with | zero => rfl | succ m => cases m with | zero => rfl | succ _ => dsimp only; exact ih c3 _ _ ht.2.2.2

private lemma NatPairQTree.getZ_addPos (d : ℕ) (t : NatPairQTree) (idx k x : ℕ)
    (ht : t.Full d) (hi : idx < 4 ^ d) (hk : k < 4 ^ d) :
    (t.addPos idx x).getZ k = t.getZ k + if k = idx then (x : ℤ) else 0 := by
  simp only [NatPairQTree.getZ, NatPairQTree.getP_addPos d t idx k x ht hi hk,
    NatPairQTree.getN_addPos d t idx k x ht]
  split_ifs <;> push_cast <;> ring

private lemma NatPairQTree.getZ_addNeg (d : ℕ) (t : NatPairQTree) (idx k x : ℕ)
    (ht : t.Full d) (hi : idx < 4 ^ d) (hk : k < 4 ^ d) :
    (t.addNeg idx x).getZ k = t.getZ k - if k = idx then (x : ℤ) else 0 := by
  simp only [NatPairQTree.getZ, NatPairQTree.getP_addNeg d t idx k x ht,
    NatPairQTree.getN_addNeg d t idx k x ht hi hk]
  split_ifs <;> push_cast <;> ring

private lemma NatPairQTree.addTree_full (d : ℕ) (t1 t2 : NatPairQTree)
    (h1 : t1.Full d) (h2 : t2.Full d) : (t1.addTree t2).Full d := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairQTree.addTree, NatPairQTree.mkLeafPN_eq, NatPairQTree.Full]
      | node4 _ _ _ _ => exact absurd h2 id
    | node4 _ _ _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node4 a1 b1 c1 d1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node4 a2 b2 c2 d2 =>
        simp only [NatPairQTree.addTree, forceTree_eq]
        exact ⟨ih a1 a2 h1.1 h2.1, ih b1 b2 h1.2.1 h2.2.1,
          ih c1 c2 h1.2.2.1 h2.2.2.1, ih d1 d2 h1.2.2.2 h2.2.2.2⟩

private lemma NatPairQTree.getP_addTree (d : ℕ) (t1 t2 : NatPairQTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addTree t2).getP k = t1.getP k + t2.getP k := by
  induction d generalizing t1 t2 k with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairQTree.addTree, NatPairQTree.mkLeafPN_eq, NatPairQTree.getP]
      | node4 _ _ _ _ => exact absurd h2 id
    | node4 _ _ _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node4 a1 b1 c1 d1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node4 a2 b2 c2 d2 =>
        simp only [NatPairQTree.addTree, forceTree_eq, NatPairQTree.getP]
        match Nat.mod k 4 with
        | 0 => exact ih a1 a2 h1.1 h2.1 _
        | 1 => exact ih b1 b2 h1.2.1 h2.2.1 _
        | 2 => exact ih c1 c2 h1.2.2.1 h2.2.2.1 _
        | _ + 3 => exact ih d1 d2 h1.2.2.2 h2.2.2.2 _

private lemma NatPairQTree.getN_addTree (d : ℕ) (t1 t2 : NatPairQTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addTree t2).getN k = t1.getN k + t2.getN k := by
  induction d generalizing t1 t2 k with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairQTree.addTree, NatPairQTree.mkLeafPN_eq, NatPairQTree.getN]
      | node4 _ _ _ _ => exact absurd h2 id
    | node4 _ _ _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node4 a1 b1 c1 d1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node4 a2 b2 c2 d2 =>
        simp only [NatPairQTree.addTree, forceTree_eq, NatPairQTree.getN]
        match Nat.mod k 4 with
        | 0 => exact ih a1 a2 h1.1 h2.1 _
        | 1 => exact ih b1 b2 h1.2.1 h2.2.1 _
        | 2 => exact ih c1 c2 h1.2.2.1 h2.2.2.1 _
        | _ + 3 => exact ih d1 d2 h1.2.2.2 h2.2.2.2 _

private lemma NatPairQTree.getZ_addTree (d : ℕ) (t1 t2 : NatPairQTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addTree t2).getZ k = t1.getZ k + t2.getZ k := by
  simp only [NatPairQTree.getZ, NatPairQTree.getP_addTree d t1 t2 h1 h2 k,
    NatPairQTree.getN_addTree d t1 t2 h1 h2 k]
  push_cast; ring

private lemma NatPairQTree.allLeaves_eq_true (N d : ℕ) (t : NatPairQTree) (ht : t.Full d)
    (f : ℕ → ℕ → ℕ → Bool) (base stride : ℕ)
    (h : t.allLeaves N f base stride = true) :
    ∀ k < 4 ^ d, base + k * stride < N → f (base + k * stride) (t.getP k) (t.getN k) = true := by
  induction d generalizing t base stride with
  | zero =>
    cases t with
    | leaf p n =>
      intro k hk hlt
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [zero_mul, add_zero] at hlt ⊢
      have hble : Nat.ble N base = false := by
        cases hb : Nat.ble N base with
        | false => rfl
        | true => have := Nat.ble_eq.mp hb; omega
      simp only [NatPairQTree.allLeaves, hble] at h
      simpa [NatPairQTree.getP, NatPairQTree.getN] using h
    | node4 _ _ _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node4 c0 c1 c2 c3 =>
      intro k hk hlt
      have hbase_lt : base < N := by omega
      have hble : Nat.ble N base = false := by
        cases hb : Nat.ble N base with
        | false => rfl
        | true => have := Nat.ble_eq.mp hb; omega
      simp only [NatPairQTree.allLeaves, hble, Bool.and_eq_true] at h
      have hk' : k / 4 < 4 ^ d := by rw [pow_succ] at hk; omega
      have hmk : k % 4 < 4 := Nat.mod_lt k (by omega)
      simp only [NatPairQTree.getP, NatPairQTree.getN]
      cases hm : Nat.mod k 4 with
      | zero =>
        have hm' : k % 4 = 0 := hm
        have heq : base + k * stride = base + (k / 4) * (Nat.mul 4 stride) := by
          change base + k * stride = base + (k / 4) * (4 * stride)
          have : k = 4 * (k / 4) := by omega
          conv_lhs => rw [this]
          ring
        rw [heq]; exact ih c0 ht.1 base (Nat.mul 4 stride) h.1.1.1 (k / 4) hk' (heq ▸ hlt)
      | succ m =>
        have hm' : k % 4 = m + 1 := hm
        cases m with
        | zero =>
          have heq : base + k * stride = Nat.add base stride + (k / 4) * (Nat.mul 4 stride) := by
            change base + k * stride = (base + stride) + (k / 4) * (4 * stride)
            have : k = 4 * (k / 4) + 1 := by omega
            conv_lhs => rw [this]
            ring
          rw [heq]; exact ih c1 ht.2.1 (Nat.add base stride) (Nat.mul 4 stride) h.1.1.2 (k / 4) hk' (heq ▸ hlt)
        | succ m =>
          cases m with
          | zero =>
            have heq : base + k * stride = Nat.add (Nat.add base stride) stride + (k / 4) * (Nat.mul 4 stride) := by
              change base + k * stride = ((base + stride) + stride) + (k / 4) * (4 * stride)
              have : k = 4 * (k / 4) + 2 := by omega
              conv_lhs => rw [this]
              ring
            rw [heq]; exact ih c2 ht.2.2.1 (Nat.add (Nat.add base stride) stride) (Nat.mul 4 stride) h.1.2 (k / 4) hk' (heq ▸ hlt)
          | succ m =>
            have hm0 : m = 0 := by omega
            have heq : base + k * stride = Nat.add (Nat.add (Nat.add base stride) stride) stride + (k / 4) * (Nat.mul 4 stride) := by
              change base + k * stride = (((base + stride) + stride) + stride) + (k / 4) * (4 * stride)
              have : k = 4 * (k / 4) + 3 := by omega
              conv_lhs => rw [this]
              ring
            rw [heq]; exact ih c3 ht.2.2.2 (Nat.add (Nat.add (Nat.add base stride) stride) stride) (Nat.mul 4 stride) h.2 (k / 4) hk' (heq ▸ hlt)

private lemma NatPairQTree.foldLeaves_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (depth : ℕ) (d : ℕ) (src : NatPairQTree) (hsrc : src.Full d)
    (f : NatPairQTree → ℕ → ℕ → ℕ → NatPairQTree) (g : ℕ → ℕ → ℕ → Matrix ι ι ℂ)
    (hg_oob : ∀ idx p n, N ≤ idx → g idx p n = 0)
    (hf : ∀ (t : NatPairQTree) (idx p n : ℕ), t.Full depth → idx < N →
      (f t idx p n).Full depth ∧
      ∑ c : Fin N, ((f t idx p n).getZ c.1 : ℂ) • T c =
        (∑ c : Fin N, (t.getZ c.1 : ℂ) • T c) + g idx p n)
    (base stride : ℕ) (acc : NatPairQTree) (hacc : acc.Full depth) :
    (src.foldLeaves N f base stride acc).Full depth ∧
    ∑ c : Fin N, ((src.foldLeaves N f base stride acc).getZ c.1 : ℂ) • T c =
      (∑ c : Fin N, (acc.getZ c.1 : ℂ) • T c) +
        ∑ k : Fin (4 ^ d), g (base + k.1 * stride) (src.getP k.1) (src.getN k.1) := by
  induction d generalizing src base stride acc with
  | zero =>
    cases src with
    | leaf p n =>
      simp only [NatPairQTree.foldLeaves]
      cases hble : Nat.ble N base with
      | true =>
        have hge : N ≤ base := Nat.ble_eq.mp hble
        refine ⟨hacc, ?_⟩
        have hsum0 : ∑ k : Fin (4 ^ 0), g (base + k.1 * stride)
            ((NatPairQTree.leaf p n).getP k.1) ((NatPairQTree.leaf p n).getN k.1) = 0 :=
          Finset.sum_eq_zero fun k _ => hg_oob _ _ _ (by omega)
        rw [hsum0, add_zero]
      | false =>
        have hlt : base < N := by
          have : ¬ N ≤ base := fun h => by rw [Nat.ble_eq.mpr h] at hble; exact Bool.noConfusion hble
          omega
        obtain ⟨hfull, hsum⟩ := hf acc base p n hacc hlt
        refine ⟨hfull, ?_⟩
        rw [hsum]
        congr 1
        have h1 : ∑ k : Fin (4 ^ 0), g (base + k.1 * stride) ((NatPairQTree.leaf p n).getP k.1)
            ((NatPairQTree.leaf p n).getN k.1) = g base p n := by
          rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
          · simp [NatPairQTree.getP, NatPairQTree.getN]
          · intro k _ hk; exfalso; apply hk; ext; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        exact h1.symm
    | node4 _ _ _ _ => exact absurd hsrc id
  | succ d ih =>
    cases src with
    | leaf _ _ => exact absurd hsrc id
    | node4 c0 c1 c2 c3 =>
      simp only [NatPairQTree.foldLeaves]
      cases hble : Nat.ble N base with
      | true =>
        have hge : N ≤ base := Nat.ble_eq.mp hble
        refine ⟨hacc, ?_⟩
        have hsum0 : ∑ k : Fin (4 ^ (d + 1)), g (base + k.1 * stride)
            ((NatPairQTree.node4 c0 c1 c2 c3).getP k.1) ((NatPairQTree.node4 c0 c1 c2 c3).getN k.1) = 0 :=
          Finset.sum_eq_zero fun k _ => hg_oob _ _ _ (by omega)
        rw [hsum0, add_zero]
      | false =>
        let s4 := Nat.mul 4 stride
        let b1 := Nat.add base stride
        let b2 := Nat.add b1 stride
        let b3 := Nat.add b2 stride
        obtain ⟨h0_full, h0_sum⟩ := ih c0 hsrc.1 base s4 acc hacc
        obtain ⟨h1_full, h1_sum⟩ := ih c1 hsrc.2.1 b1 s4 _ h0_full
        obtain ⟨h2_full, h2_sum⟩ := ih c2 hsrc.2.2.1 b2 s4 _ h1_full
        obtain ⟨h3_full, h3_sum⟩ := ih c3 hsrc.2.2.2 b3 s4 _ h2_full
        refine ⟨h3_full, ?_⟩
        rw [h3_sum, h2_sum, h1_sum, h0_sum, add_assoc, add_assoc, add_assoc]
        congr 1
        let G : Fin (4 ^ (d + 1)) → Matrix ι ι ℂ := fun k =>
          g (base + k.1 * stride) ((NatPairQTree.node4 c0 c1 c2 c3).getP k.1)
            ((NatPairQTree.node4 c0 c1 c2 c3).getN k.1)
        have hpart : ∑ k : Fin (4 ^ (d + 1)), G k =
            (∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 0), G k) +
            ((∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 1), G k) +
            ((∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 2), G k) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 3), G k))) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 0)]
          congr 1
          rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 1)]
          congr 1
          · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · rw [← Finset.sum_filter_add_sum_filter_not _ (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 2)]
            congr 1
            · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        change _ = ∑ k : Fin (4 ^ (d + 1)), G k
        rw [hpart]
        have hbij0 : ∑ k : Fin (4 ^ d), g (base + k.1 * s4) (c0.getP k.1) (c0.getN k.1) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 0), G k := by
          refine Finset.sum_bij
            (fun (j : Fin (4 ^ d)) _ => (⟨4 * j.1, by rw [pow_succ]; omega⟩ : Fin (4 ^ (d + 1))))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun j1 _ j2 _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
            (fun k hk => by
              have hm : k.1 % 4 = 0 := (Finset.mem_filter.mp hk).2
              have hk4 : k.1 < 4 ^ d * 4 := by simpa [pow_succ] using k.2
              exact ⟨⟨k.1 / 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun j _ => by
              have hmod : Nat.mod (4 * j.1) 4 = 0 := by change (4 * j.1) % 4 = 0; omega
              have hdiv : Nat.div (4 * j.1) 4 = j.1 := by change (4 * j.1) / 4 = j.1; omega
              have hidx : base + j.1 * s4 = base + (4 * j.1) * stride := by
                change base + j.1 * (4 * stride) = base + (4 * j.1) * stride; ring
              simp only [G, NatPairQTree.getP, NatPairQTree.getN, hmod, hdiv, hidx])
        have hbij1 : ∑ k : Fin (4 ^ d), g (b1 + k.1 * s4) (c1.getP k.1) (c1.getN k.1) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 1), G k := by
          refine Finset.sum_bij
            (fun (j : Fin (4 ^ d)) _ => (⟨4 * j.1 + 1, by rw [pow_succ]; omega⟩ : Fin (4 ^ (d + 1))))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun j1 _ j2 _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
            (fun k hk => by
              have hm : k.1 % 4 = 1 := (Finset.mem_filter.mp hk).2
              have hk4 : k.1 < 4 ^ d * 4 := by simpa [pow_succ] using k.2
              exact ⟨⟨k.1 / 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun j _ => by
              have hmod : Nat.mod (4 * j.1 + 1) 4 = 1 := by change (4 * j.1 + 1) % 4 = 1; omega
              have hdiv : Nat.div (4 * j.1 + 1) 4 = j.1 := by change (4 * j.1 + 1) / 4 = j.1; omega
              have hidx : b1 + j.1 * s4 = base + (4 * j.1 + 1) * stride := by
                change (base + stride) + j.1 * (4 * stride) = base + (4 * j.1 + 1) * stride; ring
              simp only [G, NatPairQTree.getP, NatPairQTree.getN, hmod, hdiv, hidx])
        have hbij2 : ∑ k : Fin (4 ^ d), g (b2 + k.1 * s4) (c2.getP k.1) (c2.getN k.1) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 2), G k := by
          refine Finset.sum_bij
            (fun (j : Fin (4 ^ d)) _ => (⟨4 * j.1 + 2, by rw [pow_succ]; omega⟩ : Fin (4 ^ (d + 1))))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun j1 _ j2 _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
            (fun k hk => by
              have hm : k.1 % 4 = 2 := (Finset.mem_filter.mp hk).2
              have hk4 : k.1 < 4 ^ d * 4 := by simpa [pow_succ] using k.2
              exact ⟨⟨k.1 / 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun j _ => by
              have hmod : Nat.mod (4 * j.1 + 2) 4 = 2 := by change (4 * j.1 + 2) % 4 = 2; omega
              have hdiv : Nat.div (4 * j.1 + 2) 4 = j.1 := by change (4 * j.1 + 2) / 4 = j.1; omega
              have hidx : b2 + j.1 * s4 = base + (4 * j.1 + 2) * stride := by
                change ((base + stride) + stride) + j.1 * (4 * stride) = base + (4 * j.1 + 2) * stride; ring
              simp only [G, NatPairQTree.getP, NatPairQTree.getN, hmod, hdiv, hidx])
        have hbij3 : ∑ k : Fin (4 ^ d), g (b3 + k.1 * s4) (c3.getP k.1) (c3.getN k.1) =
            ∑ k ∈ Finset.univ.filter (fun k : Fin (4 ^ (d + 1)) => k.1 % 4 = 3), G k := by
          refine Finset.sum_bij
            (fun (j : Fin (4 ^ d)) _ => (⟨4 * j.1 + 3, by rw [pow_succ]; omega⟩ : Fin (4 ^ (d + 1))))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun j1 _ j2 _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
            (fun k hk => by
              have hm : k.1 % 4 = 3 := (Finset.mem_filter.mp hk).2
              have hk4 : k.1 < 4 ^ d * 4 := by simpa [pow_succ] using k.2
              exact ⟨⟨k.1 / 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun j _ => by
              have hmod : Nat.mod (4 * j.1 + 3) 4 = 3 := by change (4 * j.1 + 3) % 4 = 3; omega
              have hdiv : Nat.div (4 * j.1 + 3) 4 = j.1 := by change (4 * j.1 + 3) / 4 = j.1; omega
              have hidx : b3 + j.1 * s4 = base + (4 * j.1 + 3) * stride := by
                change (((base + stride) + stride) + stride) + j.1 * (4 * stride) = base + (4 * j.1 + 3) * stride; ring
              simp only [G, NatPairQTree.getP, NatPairQTree.getN, hmod, hdiv, hidx])
        rw [hbij0, hbij1, hbij2, hbij3]

private def sumRangeTreeNat (N depth : ℕ) (f : ℕ → NatPairQTree) : ℕ → ℕ → NatPairQTree
  | 0, lo =>
    match Nat.ble N lo with
    | true => NatPairQTree.zero depth
    | false => f lo
  | d + 1, lo =>
    match Nat.ble N lo with
    | true => NatPairQTree.zero depth
    | false =>
      let hi := Nat.add lo (Nat.pow 2 d)
      match Nat.ble N hi with
      | true => sumRangeTreeNat N depth f d lo
      | false => NatPairQTree.addTree (sumRangeTreeNat N depth f d lo) (sumRangeTreeNat N depth f d hi)

private lemma sumRangeTreeNat_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (depth : ℕ) (f : ℕ → NatPairQTree) (g : ℕ → Matrix ι ι ℂ)
    (hg_oob : ∀ i : ℕ, N ≤ i → g i = 0)
    (hf : ∀ i : ℕ, i < N → (f i).Full depth ∧ ∑ c : Fin N, ((f i).getZ c.1 : ℂ) • T c = g i)
    (d lo : ℕ) :
    (sumRangeTreeNat N depth f d lo).Full depth ∧
    ∑ c : Fin N, ((sumRangeTreeNat N depth f d lo).getZ c.1 : ℂ) • T c =
      ∑ k : Fin (2 ^ d), g (lo + k.1) := by
  have hzero : ∑ c : Fin N, (((NatPairQTree.zero depth).getZ c.1 : ℤ) : ℂ) • T c = 0 :=
    Finset.sum_eq_zero fun c _ => by simp [NatPairQTree.getZ_zero]
  induction d generalizing lo with
  | zero =>
    simp only [sumRangeTreeNat]
    cases hble : Nat.ble N lo with
    | true =>
      have hge : N ≤ lo := Nat.ble_eq.mp hble
      refine ⟨NatPairQTree.zero_full depth, ?_⟩
      rw [hzero]
      exact (Finset.sum_eq_zero fun k _ => hg_oob _ (by omega)).symm
    | false =>
      have hlt : lo < N := by
        have : ¬ N ≤ lo := fun h => by rw [Nat.ble_eq.mpr h] at hble; exact Bool.noConfusion hble
        omega
      obtain ⟨hfull, hsum⟩ := hf lo hlt
      refine ⟨hfull, ?_⟩
      rw [hsum]
      have h1 : ∑ k : Fin (2 ^ 0), g (lo + k.1) = g lo := by
        rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
        · simp
        · intro k _ hk; exfalso; apply hk; ext; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      exact h1.symm
  | succ d ih =>
    simp only [sumRangeTreeNat]
    cases hble : Nat.ble N lo with
    | true =>
      have hge : N ≤ lo := Nat.ble_eq.mp hble
      refine ⟨NatPairQTree.zero_full depth, ?_⟩
      rw [hzero]
      exact (Finset.sum_eq_zero fun k _ => hg_oob _ (by omega)).symm
    | false =>
      have hsplit : ∑ k : Fin (2 ^ (d + 1)), g (lo + k.1) =
          (∑ k : Fin (2 ^ d), g (lo + k.1)) +
          (∑ k : Fin (2 ^ d), g (Nat.add lo (Nat.pow 2 d) + k.1)) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun k : Fin (2 ^ (d + 1)) => k.1 < 2 ^ d)]
        congr 1
        · refine (Finset.sum_bij
            (fun (j : Fin (2 ^ d)) _ => (⟨j.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (d + 1))))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
            (fun j1 _ j2 _ h => Fin.ext (congr_arg (Fin.val (n := 2 ^ (d + 1))) h))
            (fun k hk => ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun j _ => rfl)).symm
        · refine (Finset.sum_bij
            (fun (j : Fin (2 ^ d)) _ => (⟨2 ^ d + j.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (d + 1))))
            (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun j1 _ j2 _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
            (fun k hk => by
              have hge : ¬ k.1 < 2 ^ d := (Finset.mem_filter.mp hk).2
              have hk2 : k.1 < 2 ^ d * 2 := by simpa [pow_succ] using k.2
              refine ⟨⟨k.1 - 2 ^ d, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun j _ => by
              have : Nat.add lo (Nat.pow 2 d) + j.1 = lo + (2 ^ d + j.1) := by
                change lo + 2 ^ d + j.1 = lo + (2 ^ d + j.1); omega
              rw [this])).symm
      cases hble2 : Nat.ble N (Nat.add lo (Nat.pow 2 d)) with
      | true =>
        have hge2 : N ≤ lo + 2 ^ d := Nat.ble_eq.mp hble2
        obtain ⟨h1_full, h1_sum⟩ := ih lo
        refine ⟨h1_full, ?_⟩
        rw [h1_sum, hsplit]
        have h0 : ∑ k : Fin (2 ^ d), g (Nat.add lo (Nat.pow 2 d) + k.1) = 0 :=
          Finset.sum_eq_zero fun k _ => hg_oob _ (by change N ≤ lo + 2 ^ d + k.1; omega)
        rw [h0, add_zero]
      | false =>
        obtain ⟨h1_full, h1_sum⟩ := ih lo
        obtain ⟨h2_full, h2_sum⟩ := ih (Nat.add lo (Nat.pow 2 d))
        refine ⟨NatPairQTree.addTree_full depth _ _ h1_full h2_full, ?_⟩
        have hadd : ∑ c : Fin N, (((sumRangeTreeNat N depth f d lo).addTree
            (sumRangeTreeNat N depth f d (Nat.add lo (Nat.pow 2 d)))).getZ c.1 : ℂ) • T c =
          (∑ c : Fin N, ((sumRangeTreeNat N depth f d lo).getZ c.1 : ℂ) • T c) +
          (∑ c : Fin N, ((sumRangeTreeNat N depth f d (Nat.add lo (Nat.pow 2 d))).getZ c.1 : ℂ) • T c) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [NatPairQTree.getZ_addTree depth _ _ h1_full h2_full c.1, Int.cast_add, add_smul]
        rw [hadd, h1_sum, h2_sum, hsplit]

/-! ### 3. Pure-Nat Raw-Index Gram Matrix & SOS Specification -/

private def natVecCoeff (v : List (ℕ × ℕ)) (aIdx : ℕ) : ℕ :=
  v.foldl (fun s (x, nx) => match Nat.beq x aIdx with | true => Nat.add s nx | false => s) 0

private lemma natVecCoeff_foldl_add (v : List (ℕ × ℕ)) (aIdx : ℕ) (init : ℕ) :
    v.foldl (fun s (x, nx) => match Nat.beq x aIdx with | true => Nat.add s nx | false => s) init =
    init + natVecCoeff v aIdx := by
  induction v generalizing init with
  | nil => simp [natVecCoeff]
  | cons p rest ih =>
    rcases p with ⟨x, nx⟩
    simp only [natVecCoeff, List.foldl_cons]
    rw [ih, ih (match Nat.beq x aIdx with | true => Nat.add 0 nx | false => 0)]
    cases Nat.beq x aIdx with
    | true => dsimp only; change init + nx + natVecCoeff rest aIdx = init + (0 + nx + natVecCoeff rest aIdx); omega
    | false => dsimp only; omega

private lemma natVecCoeff_cons (x nx : ℕ) (rest : List (ℕ × ℕ)) (aIdx : ℕ) :
    natVecCoeff ((x, nx) :: rest) aIdx = (if x = aIdx then nx else 0) + natVecCoeff rest aIdx := by
  simp only [natVecCoeff, List.foldl_cons]
  rw [natVecCoeff_foldl_add]
  by_cases hxa : x = aIdx
  · subst hxa
    have hbeq : Nat.beq x x = true := Nat.beq_eq.mpr rfl
    simp only [hbeq, ↓reduceIte]
    change 0 + nx + natVecCoeff rest x = nx + natVecCoeff rest x
    omega
  · have hbeq : Nat.beq x aIdx = false := by
      cases h : Nat.beq x aIdx with
      | false => rfl
      | true => exact absurd (Nat.beq_eq.mp h) hxa
    simp only [hxa, hbeq, ↓reduceIte, zero_add]; rfl

private def natPairCoeff (vP vN : List (ℕ × ℕ)) (aIdx : ℕ) : ℤ :=
  (natVecCoeff vP aIdx : ℤ) - (natVecCoeff vN aIdx : ℤ)

private def gramEntryNat (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (aIdx bIdx : ℕ) : ℤ :=
  gTerms.foldl (fun s (w, vP, vN) => s + (w : ℤ) * natPairCoeff vP vN aIdx * natPairCoeff vP vN bIdx) 0

private lemma gramEntryNat_foldl_add
    (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (aIdx bIdx : ℕ) (init : ℤ) :
    terms.foldl (fun s (w, vP, vN) => s + (w : ℤ) * natPairCoeff vP vN aIdx * natPairCoeff vP vN bIdx) init =
    init + gramEntryNat terms aIdx bIdx := by
  induction terms generalizing init with
  | nil => simp [gramEntryNat]
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    simp only [gramEntryNat, List.foldl_cons]
    rw [ih, ih (0 + (w : ℤ) * natPairCoeff vP vN aIdx * natPairCoeff vP vN bIdx)]
    ring

private lemma gramEntryNat_cons (w : ℕ) (vP vN : List (ℕ × ℕ))
    (rest : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (aIdx bIdx : ℕ) :
    gramEntryNat ((w, vP, vN) :: rest) aIdx bIdx =
    (w : ℤ) * natPairCoeff vP vN aIdx * natPairCoeff vP vN bIdx + gramEntryNat rest aIdx bIdx := by
  conv_lhs => unfold gramEntryNat
  simp only [List.foldl_cons]
  rw [gramEntryNat_foldl_add]; ring

private lemma gramEntryNat_comm
    (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (aIdx bIdx : ℕ) :
    gramEntryNat terms aIdx bIdx = gramEntryNat terms bIdx aIdx := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    simp only [gramEntryNat, List.foldl_cons]
    rw [gramEntryNat_foldl_add, gramEntryNat_foldl_add, ih]
    ring

private def gramRowStep (aIdx : ℕ) (row : NatPairQTree)
    (t : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : NatPairQTree :=
  match t with
  | (w, vP, vN) =>
    forceNat (natVecCoeff vP aIdx) fun vaP =>
    forceNat (natVecCoeff vN aIdx) fun vaN =>
    match Nat.beq vaP vaN with
    | true => row
    | false =>
      match Nat.ble vaN vaP with
      | true =>
        forceNat (Nat.mul w (Nat.sub vaP vaN)) fun wva =>
          let r1 := vP.foldl (fun r (bIdx, nb) =>
            match Nat.ble aIdx bIdx with
            | true => r.addPos bIdx (Nat.mul wva nb)
            | false => r) row
          vN.foldl (fun r (bIdx, nb) =>
            match Nat.ble aIdx bIdx with
            | true => r.addNeg bIdx (Nat.mul wva nb)
            | false => r) r1
      | false =>
        forceNat (Nat.mul w (Nat.sub vaN vaP)) fun wva =>
          let r1 := vP.foldl (fun r (bIdx, nb) =>
            match Nat.ble aIdx bIdx with
            | true => r.addNeg bIdx (Nat.mul wva nb)
            | false => r) row
          vN.foldl (fun r (bIdx, nb) =>
            match Nat.ble aIdx bIdx with
            | true => r.addPos bIdx (Nat.mul wva nb)
            | false => r) r1

private def gramRowNat (depth : ℕ)
    (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (aIdx : ℕ) : NatPairQTree :=
  gTerms.foldl (gramRowStep aIdx) (NatPairQTree.zero depth)

private lemma gramRowNat_spec (depth N : ℕ) (hN : N ≤ 4 ^ depth)
    (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hg_bnd : ∀ t ∈ gTerms, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N))
    (aIdx : ℕ) :
    (gramRowNat depth gTerms aIdx).Full depth ∧
    ∀ bIdx : ℕ, bIdx < N → aIdx ≤ bIdx →
      (gramRowNat depth gTerms aIdx).getZ bIdx = gramEntryNat gTerms aIdx bIdx := by
  have hv_pos : ∀ (v : List (ℕ × ℕ)) (hv : ∀ p ∈ v, p.1 < N) (r : NatPairQTree) (c : ℕ),
      r.Full depth →
      (v.foldl (fun r (bIdx, nb) =>
        match Nat.ble aIdx bIdx with
        | true => r.addPos bIdx (Nat.mul c nb)
        | false => r) r).Full depth ∧
      ∀ bIdx : ℕ, bIdx < N → aIdx ≤ bIdx →
        (v.foldl (fun r (bIdx, nb) =>
          match Nat.ble aIdx bIdx with
          | true => r.addPos bIdx (Nat.mul c nb)
          | false => r) r).getZ bIdx =
        r.getZ bIdx + (c : ℤ) * (natVecCoeff v bIdx : ℤ) := by
    intro v hv r c hr
    induction v generalizing r with
    | nil => simp [natVecCoeff, hr]
    | cons p rest ih =>
      rcases p with ⟨x, nx⟩
      have hx : x < N := hv (x, nx) (by simp)
      have hrest : ∀ q ∈ rest, q.1 < N := fun q hq => hv q (by simp [hq])
      simp only [List.foldl_cons]
      let r' := match Nat.ble aIdx x with
        | true => r.addPos x (Nat.mul c nx)
        | false => r
      have hr' : r'.Full depth := by
        dsimp only [r']
        cases Nat.ble aIdx x with
        | true => exact NatPairQTree.addPos_full depth r x (Nat.mul c nx) hr
        | false => exact hr
      obtain ⟨hfull, hget⟩ := ih hrest r' hr'
      refine ⟨hfull, fun bIdx hb hab => ?_⟩
      rw [hget bIdx hb hab, natVecCoeff_cons]
      have hr'_get : r'.getZ bIdx = r.getZ bIdx + (c : ℤ) * ((if x = bIdx then nx else 0 : ℕ) : ℤ) := by
        dsimp only [r']
        cases hax : Nat.ble aIdx x with
        | true =>
          rw [NatPairQTree.getZ_addPos depth r x bIdx (Nat.mul c nx) hr (by omega) (by omega)]
          by_cases hxb : x = bIdx
          · subst hxb; simp
          · have hne : bIdx ≠ x := Ne.symm hxb
            simp [hxb, hne]
        | false =>
          have hlt : ¬ aIdx ≤ x := fun h => by rw [Nat.ble_eq.mpr h] at hax; exact Bool.noConfusion hax
          have hxb : x ≠ bIdx := fun h => hlt (h ▸ hab)
          simp [hxb]
      rw [hr'_get]; push_cast; ring
  have hv_neg : ∀ (v : List (ℕ × ℕ)) (hv : ∀ p ∈ v, p.1 < N) (r : NatPairQTree) (c : ℕ),
      r.Full depth →
      (v.foldl (fun r (bIdx, nb) =>
        match Nat.ble aIdx bIdx with
        | true => r.addNeg bIdx (Nat.mul c nb)
        | false => r) r).Full depth ∧
      ∀ bIdx : ℕ, bIdx < N → aIdx ≤ bIdx →
        (v.foldl (fun r (bIdx, nb) =>
          match Nat.ble aIdx bIdx with
          | true => r.addNeg bIdx (Nat.mul c nb)
          | false => r) r).getZ bIdx =
        r.getZ bIdx - (c : ℤ) * (natVecCoeff v bIdx : ℤ) := by
    intro v hv r c hr
    induction v generalizing r with
    | nil => simp [natVecCoeff, hr]
    | cons p rest ih =>
      rcases p with ⟨x, nx⟩
      have hx : x < N := hv (x, nx) (by simp)
      have hrest : ∀ q ∈ rest, q.1 < N := fun q hq => hv q (by simp [hq])
      simp only [List.foldl_cons]
      let r' := match Nat.ble aIdx x with
        | true => r.addNeg x (Nat.mul c nx)
        | false => r
      have hr' : r'.Full depth := by
        dsimp only [r']
        cases Nat.ble aIdx x with
        | true => exact NatPairQTree.addNeg_full depth r x (Nat.mul c nx) hr
        | false => exact hr
      obtain ⟨hfull, hget⟩ := ih hrest r' hr'
      refine ⟨hfull, fun bIdx hb hab => ?_⟩
      rw [hget bIdx hb hab, natVecCoeff_cons]
      have hr'_get : r'.getZ bIdx = r.getZ bIdx - (c : ℤ) * ((if x = bIdx then nx else 0 : ℕ) : ℤ) := by
        dsimp only [r']
        cases hax : Nat.ble aIdx x with
        | true =>
          rw [NatPairQTree.getZ_addNeg depth r x bIdx (Nat.mul c nx) hr (by omega) (by omega)]
          by_cases hxb : x = bIdx
          · subst hxb; simp
          · have hne : bIdx ≠ x := Ne.symm hxb
            simp [hxb, hne]
        | false =>
          have hlt : ¬ aIdx ≤ x := fun h => by rw [Nat.ble_eq.mpr h] at hax; exact Bool.noConfusion hax
          have hxb : x ≠ bIdx := fun h => hlt (h ▸ hab)
          simp [hxb]
      rw [hr'_get]; push_cast; ring
  have hfold : ∀ (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
      (ht_bnd : ∀ t ∈ terms, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N))
      (row : NatPairQTree),
      row.Full depth →
      (terms.foldl (gramRowStep aIdx) row).Full depth ∧
      ∀ bIdx : ℕ, bIdx < N → aIdx ≤ bIdx →
        (terms.foldl (gramRowStep aIdx) row).getZ bIdx =
        row.getZ bIdx + gramEntryNat terms aIdx bIdx := by
    intro terms ht_bnd row hrow
    induction terms generalizing row with
    | nil => simp [gramEntryNat, hrow]
    | cons t rest ih =>
      rcases t with ⟨w, vP, vN⟩
      have hb_cur := ht_bnd (w, vP, vN) (by simp)
      have hb_rest : ∀ u ∈ rest, (∀ p ∈ u.2.1, p.1 < N) ∧ (∀ p ∈ u.2.2, p.1 < N) :=
        fun u hu => ht_bnd u (by simp [hu])
      simp only [List.foldl_cons, gramRowStep, forceNat_eq]
      simp_rw [gramEntryNat_cons]
      cases heq : Nat.beq (natVecCoeff vP aIdx) (natVecCoeff vN aIdx) with
      | true =>
        have heq' : natVecCoeff vP aIdx = natVecCoeff vN aIdx := Nat.beq_eq.mp heq
        obtain ⟨hfull, hget⟩ := ih hb_rest row hrow
        refine ⟨hfull, fun bIdx hb hab => ?_⟩
        rw [hget bIdx hb hab]; simp only [natPairCoeff, heq']; ring
      | false =>
        cases hle : Nat.ble (natVecCoeff vN aIdx) (natVecCoeff vP aIdx) with
        | true =>
          have hle' : natVecCoeff vN aIdx ≤ natVecCoeff vP aIdx := Nat.ble_eq.mp hle
          let wva := Nat.mul w (Nat.sub (natVecCoeff vP aIdx) (natVecCoeff vN aIdx))
          obtain ⟨hr1, hget1⟩ := hv_pos vP hb_cur.1 row wva hrow
          obtain ⟨hr2, hget2⟩ := hv_neg vN hb_cur.2 _ wva hr1
          obtain ⟨hfull, hget⟩ := ih hb_rest _ hr2
          refine ⟨hfull, fun bIdx hb hab => ?_⟩
          rw [hget bIdx hb hab, hget2 bIdx hb hab, hget1 bIdx hb hab]
          have hwva : (wva : ℤ) = (w : ℤ) * natPairCoeff vP vN aIdx := by
            simp only [wva, natPairCoeff]
            change ((w * (natVecCoeff vP aIdx - natVecCoeff vN aIdx) : ℕ) : ℤ) = _
            rw [Nat.cast_mul, Nat.cast_sub hle']
          rw [hwva]; simp only [natPairCoeff]; ring
        | false =>
          have hlt' : natVecCoeff vP aIdx ≤ natVecCoeff vN aIdx := by
            have : ¬ natVecCoeff vN aIdx ≤ natVecCoeff vP aIdx := fun h => by
              rw [Nat.ble_eq.mpr h] at hle; exact Bool.noConfusion hle
            omega
          let wva := Nat.mul w (Nat.sub (natVecCoeff vN aIdx) (natVecCoeff vP aIdx))
          obtain ⟨hr1, hget1⟩ := hv_neg vP hb_cur.1 row wva hrow
          obtain ⟨hr2, hget2⟩ := hv_pos vN hb_cur.2 _ wva hr1
          obtain ⟨hfull, hget⟩ := ih hb_rest _ hr2
          refine ⟨hfull, fun bIdx hb hab => ?_⟩
          rw [hget bIdx hb hab, hget2 bIdx hb hab, hget1 bIdx hb hab]
          have hwva : (wva : ℤ) = -((w : ℤ) * natPairCoeff vP vN aIdx) := by
            simp only [wva, natPairCoeff]
            change ((w * (natVecCoeff vN aIdx - natVecCoeff vP aIdx) : ℕ) : ℤ) = _
            rw [Nat.cast_mul, Nat.cast_sub hlt']; ring
          rw [hwva]; simp only [natPairCoeff]; ring
  obtain ⟨hfull, hget⟩ := hfold gTerms hg_bnd (NatPairQTree.zero depth) (NatPairQTree.zero_full depth)
  refine ⟨hfull, fun bIdx hb hab => ?_⟩
  dsimp only [gramRowNat]
  rw [hget bIdx hb hab, NatPairQTree.getZ_zero, zero_add]

/-- Pure-`Nat` multiplication row update using the Hermitian half-sum trick (`factor = 1` on
diagonal, `2` off-diagonal) with zero `ite` in the hot loop. -/
private def addMulRowNat {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (a b : Fin N) (acc2 : NatPairQTree) (gp gn : ℕ) : NatPairQTree :=
  match Nat.beq gp gn with
  | true => acc2
  | false =>
    match Nat.ble gn gp with
    | true =>
      let d := Nat.sub gp gn
      forceNat (match Nat.beq a.1 b.1 with | true => d | false => Nat.mul 2 d) fun s =>
        (mulTable (adj a) b).foldl (fun t (c, mc) =>
          match mc with
          | .ofNat 0 => t
          | .ofNat (m + 1) => t.addPos c.1 (Nat.mul s (Nat.add m 1))
          | .negSucc m => t.addNeg c.1 (Nat.mul s (Nat.add m 1))) acc2
    | false =>
      let d := Nat.sub gn gp
      forceNat (match Nat.beq a.1 b.1 with | true => d | false => Nat.mul 2 d) fun s =>
        (mulTable (adj a) b).foldl (fun t (c, mc) =>
          match mc with
          | .ofNat 0 => t
          | .ofNat (m + 1) => t.addNeg c.1 (Nat.mul s (Nat.add m 1))
          | .negSucc m => t.addPos c.1 (Nat.mul s (Nat.add m 1))) acc2

private def gramSOSTreeNat {N : ℕ} (depth rDepth : ℕ) (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) : NatPairQTree :=
  sumRangeTreeNat N depth (fun aIdx =>
    if ha : aIdx < N then
      let a : Fin N := ⟨aIdx, ha⟩
      (gramRowNat depth gTerms aIdx).foldLeaves N (fun acc2 bIdx gp gn =>
        if hb : bIdx < N then
          match Nat.ble aIdx bIdx with
          | true => addMulRowNat adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
          | false => acc2
        else acc2) 0 1 (NatPairQTree.zero depth)
    else NatPairQTree.zero depth) rDepth 0

private lemma gramSOSTreeNat_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (depth rDepth : ℕ) (hN : N ≤ 4 ^ depth) (hNr : N ≤ 2 ^ rDepth)
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hg_bnd : ∀ t ∈ gTerms, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N)) :
    (gramSOSTreeNat depth rDepth adj mulTable gTerms).Full depth ∧
    ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 +
          (gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℂ) • T c = (2 : ℂ) • P := by
  have hadd_pos : ∀ (t : NatPairQTree) (c0 : Fin N) (val : ℕ),
      t.Full depth →
      (t.addPos c0.1 val).Full depth ∧
      ∑ c : Fin N, (((t.addPos c0.1 val).getZ c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.getZ c.1 : ℤ) : ℂ) • T c) + ((val : ℕ) : ℂ) • T c0 := by
    intro t c0 val ht
    refine ⟨NatPairQTree.addPos_full depth t c0.1 val ht, ?_⟩
    have hterm : ∀ c : Fin N,
        (((t.addPos c0.1 val).getZ c.1 : ℤ) : ℂ) • T c =
        ((t.getZ c.1 : ℤ) : ℂ) • T c + (if c = c0 then ((val : ℕ) : ℂ) • T c else 0) := by
      intro c
      rw [NatPairQTree.getZ_addPos depth t c0.1 c.1 val ht (by omega) (by omega)]
      by_cases hc : c = c0
      · subst hc; simp [add_smul]
      · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
        simp [hc, hne]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hadd_neg : ∀ (t : NatPairQTree) (c0 : Fin N) (val : ℕ),
      t.Full depth →
      (t.addNeg c0.1 val).Full depth ∧
      ∑ c : Fin N, (((t.addNeg c0.1 val).getZ c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.getZ c.1 : ℤ) : ℂ) • T c) - ((val : ℕ) : ℂ) • T c0 := by
    intro t c0 val ht
    refine ⟨NatPairQTree.addNeg_full depth t c0.1 val ht, ?_⟩
    have hterm : ∀ c : Fin N,
        (((t.addNeg c0.1 val).getZ c.1 : ℤ) : ℂ) • T c =
        ((t.getZ c.1 : ℤ) : ℂ) • T c - (if c = c0 then ((val : ℕ) : ℂ) • T c else 0) := by
      intro c
      rw [NatPairQTree.getZ_addNeg depth t c0.1 c.1 val ht (by omega) (by omega)]
      by_cases hc : c = c0
      · subst hc; simp [sub_smul]
      · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
        simp [hc, hne]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']
  have hadd_pairs_pos : ∀ (t : NatPairQTree) (pairs : List (Fin N × ℤ)) (s : ℕ),
      t.Full depth →
      (pairs.foldl (fun t (c, mc) =>
        match mc with
        | .ofNat 0 => t
        | .ofNat (m + 1) => t.addPos c.1 (Nat.mul s (Nat.add m 1))
        | .negSucc m => t.addNeg c.1 (Nat.mul s (Nat.add m 1))) t).Full depth ∧
      ∑ c : Fin N, (((pairs.foldl (fun t (c, mc) =>
        match mc with
        | .ofNat 0 => t
        | .ofNat (m + 1) => t.addPos c.1 (Nat.mul s (Nat.add m 1))
        | .negSucc m => t.addNeg c.1 (Nat.mul s (Nat.add m 1))) t).getZ c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.getZ c.1 : ℤ) : ℂ) • T c) + ((s : ℕ) : ℂ) • intLinComb T pairs := by
    intro t pairs s ht
    induction pairs generalizing t with
    | nil => simp [intLinComb, ht]
    | cons p rest ih =>
      rcases p with ⟨c0, mc⟩
      simp only [List.foldl_cons, intLinComb, List.foldr_cons]
      cases mc with
      | ofNat m =>
        cases m with
        | zero =>
          obtain ⟨hfull, hsum⟩ := ih t ht
          refine ⟨hfull, ?_⟩
          rw [hsum]; simp [intLinComb]
        | succ m =>
          obtain ⟨ht', h1⟩ := hadd_pos t c0 (Nat.mul s (Nat.add m 1)) ht
          obtain ⟨hfull, h2⟩ := ih _ ht'
          refine ⟨hfull, ?_⟩
          rw [h2, h1, smul_add, smul_smul]
          have hcast : ((Nat.mul s (Nat.add m 1) : ℕ) : ℂ) =
              ((s : ℕ) : ℂ) * ((Int.ofNat (m + 1) : ℤ) : ℂ) := by
            change ((s * (m + 1) : ℕ) : ℂ) = _
            simp only [Int.ofNat_eq_natCast]; push_cast; ring
          rw [hcast]; abel
      | negSucc m =>
        obtain ⟨ht', h1⟩ := hadd_neg t c0 (Nat.mul s (Nat.add m 1)) ht
        obtain ⟨hfull, h2⟩ := ih _ ht'
        refine ⟨hfull, ?_⟩
        rw [h2, h1, smul_add, smul_smul]
        have hcast : -((Nat.mul s (Nat.add m 1) : ℕ) : ℂ) =
            ((s : ℕ) : ℂ) * ((Int.negSucc m : ℤ) : ℂ) := by
          change -((s * (m + 1) : ℕ) : ℂ) = _
          rw [Int.negSucc_eq]; push_cast; ring
        rw [sub_eq_add_neg, ← neg_smul, hcast]; abel
  have hadd_pairs_neg : ∀ (t : NatPairQTree) (pairs : List (Fin N × ℤ)) (s : ℕ),
      t.Full depth →
      (pairs.foldl (fun t (c, mc) =>
        match mc with
        | .ofNat 0 => t
        | .ofNat (m + 1) => t.addNeg c.1 (Nat.mul s (Nat.add m 1))
        | .negSucc m => t.addPos c.1 (Nat.mul s (Nat.add m 1))) t).Full depth ∧
      ∑ c : Fin N, (((pairs.foldl (fun t (c, mc) =>
        match mc with
        | .ofNat 0 => t
        | .ofNat (m + 1) => t.addNeg c.1 (Nat.mul s (Nat.add m 1))
        | .negSucc m => t.addPos c.1 (Nat.mul s (Nat.add m 1))) t).getZ c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.getZ c.1 : ℤ) : ℂ) • T c) + (-((s : ℕ) : ℂ)) • intLinComb T pairs := by
    intro t pairs s ht
    induction pairs generalizing t with
    | nil => simp [intLinComb, ht]
    | cons p rest ih =>
      rcases p with ⟨c0, mc⟩
      simp only [List.foldl_cons, intLinComb, List.foldr_cons]
      cases mc with
      | ofNat m =>
        cases m with
        | zero =>
          obtain ⟨hfull, hsum⟩ := ih t ht
          refine ⟨hfull, ?_⟩
          rw [hsum]; simp [intLinComb]
        | succ m =>
          obtain ⟨ht', h1⟩ := hadd_neg t c0 (Nat.mul s (Nat.add m 1)) ht
          obtain ⟨hfull, h2⟩ := ih _ ht'
          refine ⟨hfull, ?_⟩
          rw [h2, h1, smul_add, smul_smul]
          have hcast : -((Nat.mul s (Nat.add m 1) : ℕ) : ℂ) =
              (-((s : ℕ) : ℂ)) * ((Int.ofNat (m + 1) : ℤ) : ℂ) := by
            change -((s * (m + 1) : ℕ) : ℂ) = _
            simp only [Int.ofNat_eq_natCast]; push_cast; ring
          rw [sub_eq_add_neg, ← neg_smul, hcast]; abel
      | negSucc m =>
        obtain ⟨ht', h1⟩ := hadd_pos t c0 (Nat.mul s (Nat.add m 1)) ht
        obtain ⟨hfull, h2⟩ := ih _ ht'
        refine ⟨hfull, ?_⟩
        rw [h2, h1, smul_add, smul_smul]
        have hcast : ((Nat.mul s (Nat.add m 1) : ℕ) : ℂ) =
            (-((s : ℕ) : ℂ)) * ((Int.negSucc m : ℤ) : ℂ) := by
          change ((s * (m + 1) : ℕ) : ℂ) = _
          rw [Int.negSucc_eq]; push_cast; ring
        rw [hcast]; abel
  have haddMulRow : ∀ (a b : Fin N) (t : NatPairQTree) (gp gn : ℕ),
      t.Full depth →
      (addMulRowNat adj mulTable a b t gp gn).Full depth ∧
      ∑ c : Fin N, (((addMulRowNat adj mulTable a b t gp gn).getZ c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.getZ c.1 : ℤ) : ℂ) • T c) +
          (if a.1 = b.1 then ((((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
           else ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)) := by
    intro a b t gp gn ht
    simp only [addMulRowNat, forceNat_eq]
    cases h0 : Nat.beq gp gn with
    | true =>
      have h0' : gp = gn := Nat.beq_eq.mp h0
      refine ⟨ht, ?_⟩
      subst h0'; split_ifs <;> simp
    | false =>
      cases hle : Nat.ble gn gp with
      | true =>
        have hle' : gn ≤ gp := Nat.ble_eq.mp hle
        cases heq : Nat.beq a.1 b.1 with
        | true =>
          rw [if_pos (Nat.beq_eq.mp heq)]
          obtain ⟨hf, hs⟩ := hadd_pairs_pos t (mulTable (adj a) b) (Nat.sub gp gn) ht
          refine ⟨hf, ?_⟩
          rw [hs]
          have hc : ((Nat.sub gp gn : ℕ) : ℂ) = ((((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) := by
            change ((gp - gn : ℕ) : ℂ) = _
            rw [Nat.cast_sub hle']; push_cast; rfl
          rw [hc]
        | false =>
          have hne : a.1 ≠ b.1 := fun h => by rw [Nat.beq_eq.mpr h] at heq; exact Bool.noConfusion heq
          rw [if_neg hne]
          obtain ⟨hf, hs⟩ := hadd_pairs_pos t (mulTable (adj a) b) (Nat.mul 2 (Nat.sub gp gn)) ht
          refine ⟨hf, ?_⟩
          rw [hs]
          have hc : ((Nat.mul 2 (Nat.sub gp gn) : ℕ) : ℂ) = ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) := by
            change ((2 * (gp - gn) : ℕ) : ℂ) = _
            rw [Nat.cast_mul, Nat.cast_sub hle']; push_cast; ring
          rw [hc]
      | false =>
        have hle' : gp ≤ gn := by
          have : ¬ gn ≤ gp := fun h => by rw [Nat.ble_eq.mpr h] at hle; exact Bool.noConfusion hle
          omega
        cases heq : Nat.beq a.1 b.1 with
        | true =>
          rw [if_pos (Nat.beq_eq.mp heq)]
          obtain ⟨hf, hs⟩ := hadd_pairs_neg t (mulTable (adj a) b) (Nat.sub gn gp) ht
          refine ⟨hf, ?_⟩
          rw [hs]
          have hc : -((Nat.sub gn gp : ℕ) : ℂ) = ((((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) := by
            change -((gn - gp : ℕ) : ℂ) = _
            rw [Nat.cast_sub hle']; push_cast; ring
          rw [hc]
        | false =>
          have hne : a.1 ≠ b.1 := fun h => by rw [Nat.beq_eq.mpr h] at heq; exact Bool.noConfusion heq
          rw [if_neg hne]
          obtain ⟨hf, hs⟩ := hadd_pairs_neg t (mulTable (adj a) b) (Nat.mul 2 (Nat.sub gn gp)) ht
          refine ⟨hf, ?_⟩
          rw [hs]
          have hc : -((Nat.mul 2 (Nat.sub gn gp) : ℕ) : ℂ) = ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) := by
            change -((2 * (gn - gp) : ℕ) : ℂ) = _
            rw [Nat.cast_mul, Nat.cast_sub hle']; push_cast; ring
          rw [hc]
  have hzero : ∑ c : Fin N, (((NatPairQTree.zero depth).getZ c.1 : ℤ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _; simp [NatPairQTree.getZ_zero]
  let rowMat : ℕ → Matrix ι ι ℂ := fun aIdx =>
    if ha : aIdx < N then
      let a : Fin N := ⟨aIdx, ha⟩
      ∑ b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
          else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
        else 0)
    else 0
  have hrow_oob : ∀ i : ℕ, N ≤ i → rowMat i = 0 := fun i hi => by
    simp only [rowMat, dif_neg (by omega : ¬ i < N)]
  have hrow_a : ∀ aIdx : ℕ, aIdx < N →
      (if ha : aIdx < N then
        let a : Fin N := ⟨aIdx, ha⟩
        (gramRowNat depth gTerms aIdx).foldLeaves N (fun acc2 bIdx gp gn =>
          if hb : bIdx < N then
            match Nat.ble aIdx bIdx with
            | true => addMulRowNat adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
            | false => acc2
          else acc2) 0 1 (NatPairQTree.zero depth)
       else NatPairQTree.zero depth).Full depth ∧
      ∑ c : Fin N, (((if ha : aIdx < N then
        let a : Fin N := ⟨aIdx, ha⟩
        (gramRowNat depth gTerms aIdx).foldLeaves N (fun acc2 bIdx gp gn =>
          if hb : bIdx < N then
            match Nat.ble aIdx bIdx with
            | true => addMulRowNat adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
            | false => acc2
          else acc2) 0 1 (NatPairQTree.zero depth)
       else NatPairQTree.zero depth).getZ c.1 : ℤ) : ℂ) • T c = rowMat aIdx := by
    intro aIdx ha
    simp only [dif_pos ha, rowMat]
    let a : Fin N := ⟨aIdx, ha⟩
    have hrow_spec := gramRowNat_spec depth N hN gTerms hg_bnd aIdx
    let g : ℕ → ℕ → ℕ → Matrix ι ι ℂ := fun bIdx gp gn =>
      if hb : bIdx < N then
        if a.1 ≤ bIdx then
          if a.1 = bIdx then ((((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) ⟨bIdx, hb⟩)
          else ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) ⟨bIdx, hb⟩)
        else 0
      else 0
    have hg_oob : ∀ idx p n, N ≤ idx → g idx p n = 0 := fun idx p n hge => by
      simp only [g, dif_neg (by omega : ¬ idx < N)]
    have hleaf_step : ∀ (t' : NatPairQTree) (bIdx gp gn : ℕ), t'.Full depth → bIdx < N →
        (if hb : bIdx < N then
          match Nat.ble aIdx bIdx with
          | true => addMulRowNat adj mulTable a ⟨bIdx, hb⟩ t' gp gn
          | false => t'
         else t').Full depth ∧
        ∑ c : Fin N, (((if hb : bIdx < N then
          match Nat.ble aIdx bIdx with
          | true => addMulRowNat adj mulTable a ⟨bIdx, hb⟩ t' gp gn
          | false => t'
         else t').getZ c.1 : ℤ) : ℂ) • T c =
          (∑ c : Fin N, ((t'.getZ c.1 : ℤ) : ℂ) • T c) + g bIdx gp gn := by
      intro t' bIdx gp gn ht' hb
      rw [dif_pos hb]
      cases hab : Nat.ble aIdx bIdx with
      | true =>
        have hab' : a.1 ≤ bIdx := Nat.ble_eq.mp hab
        obtain ⟨h1, h2⟩ := haddMulRow a ⟨bIdx, hb⟩ t' gp gn ht'
        refine ⟨h1, ?_⟩
        rw [h2]
        simp only [g, dif_pos hb, if_pos hab']
      | false =>
        have hnot : ¬ a.1 ≤ bIdx := fun h => by
          rw [Nat.ble_eq.mpr h] at hab; exact Bool.noConfusion hab
        exact ⟨ht', by simp only [g, dif_pos hb, if_neg hnot, add_zero]⟩
    obtain ⟨hfull, hsum⟩ := NatPairQTree.foldLeaves_spec T depth depth (gramRowNat depth gTerms aIdx)
      hrow_spec.1 _ g hg_oob hleaf_step 0 1 (NatPairQTree.zero depth) (NatPairQTree.zero_full depth)
    refine ⟨hfull, ?_⟩
    rw [hsum, hzero, zero_add]
    rw [← Finset.sum_filter_of_ne (p := fun k : Fin (4 ^ depth) => k.1 < N)]
    · refine Finset.sum_bij (fun (k : Fin (4 ^ depth)) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin N))
        (fun _ _ => Finset.mem_univ _)
        (fun k1 _ k2 _ h => Fin.ext (congr_arg (Fin.val (n := N)) h))
        (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
        (fun k hk => ?_)
      have hkN : k.1 < N := (Finset.mem_filter.mp hk).2
      simp only [zero_add, mul_one, g, dif_pos hkN]
      by_cases hab : a.1 ≤ k.1
      · rw [if_pos hab, if_pos hab]
        have hge := hrow_spec.2 k.1 hkN hab
        simp only [NatPairQTree.getZ] at hge
        rw [hge]
      · rw [if_neg hab, if_neg hab]
    · intro k _ hne
      by_contra hnot
      exact hne (by simp only [zero_add, mul_one, g, dif_neg hnot])
  obtain ⟨hmain_full, hmain0⟩ := sumRangeTreeNat_spec T depth _ rowMat hrow_oob hrow_a rDepth 0
  let H : Matrix ι ι ℂ := ((intScale : ℚ) : ℂ) •
    ∑ c : Fin N, (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) • T c
  have hH_eq : H = ∑ a : Fin N, ∑ b : Fin N,
      (if a.1 ≤ b.1 then
        if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
        else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
      else 0) := by
    have hmain :
        ∑ c : Fin N, (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) • T c =
        ∑ a : Fin N, ∑ b : Fin N,
          (if a.1 ≤ b.1 then
            if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
            else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
          else 0) := by
      dsimp only [gramSOSTreeNat]
      rw [hmain0]
      simp only [zero_add]
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 ^ rDepth) => k.1 < N)]
      · refine Finset.sum_bij (fun (k : Fin (2 ^ rDepth)) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin N))
          (fun _ _ => Finset.mem_univ _)
          (fun k1 _ k2 _ h => Fin.ext (congr_arg (Fin.val (n := N)) h))
          (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Fin.ext rfl⟩)
          (fun k hk => by simp only [rowMat, dif_pos (Finset.mem_filter.mp hk).2])
      · intro k _ hne
        by_contra hnot
        exact hne (by simp only [rowMat, dif_neg hnot])
    dsimp only [H]
    rw [hmain, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a.1 ≤ b.1
    · rw [if_pos hab, if_pos hab]
      by_cases heq : a.1 = b.1
      · rw [if_pos heq, if_pos heq, smul_comm, ← hmul (adj a) b]
      · rw [if_neg heq, if_neg heq, smul_comm, ← hmul (adj a) b]
    · rw [if_neg hab, if_neg hab, smul_zero]
  have hH_conj : Hᴴ = ((intScale : ℚ) : ℂ) •
      ∑ c : Fin N, (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℂ) • T c := by
    dsimp only [H]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hstarQ : star ((intScale : ℚ) : ℂ) = ((intScale : ℚ) : ℂ) := by simp [Complex.star_def]
    rw [hstarQ]
    congr 1
    have hterm : ∀ c : Fin N,
        ((((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) • T c)ᴴ =
        (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) • T (adj c) := by
      intro c
      rw [Matrix.conjTranspose_smul, hadj c]
      have hstarZ : star (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) =
          (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) := by simp [Complex.star_def]
      rw [hstarZ]
    simp_rw [hterm]
    let e : Fin N ≃ Fin N := ⟨adj, adj, hadj_inv, hadj_inv⟩
    exact Fintype.sum_equiv e _ _ (fun c => by simp [e, hadj_inv c])
  have hH_add : H + Hᴴ = ((intScale : ℚ) : ℂ) •
      ∑ c : Fin N, (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 +
        (gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℂ) • T c := by
    rw [hH_conj]
    dsimp only [H]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Int.cast_add, add_smul]
  have hH_add_eq : H + Hᴴ = (2 : ℂ) •
      ∑ a : Fin N, ∑ b : Fin N, ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) := by
    let F : Fin N → Fin N → Matrix ι ι ℂ := fun a b =>
      ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
    have hF_conj : ∀ a b : Fin N, (F a b)ᴴ = F b a := by
      intro a b
      dsimp only [F]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hadj b, ← hadj a,
        Matrix.conjTranspose_conjTranspose, gramEntryNat_comm gTerms a.1 b.1]
      have hstarZ : star ((gramEntryNat gTerms b.1 a.1 : ℤ) : ℂ) =
          ((gramEntryNat gTerms b.1 a.1 : ℤ) : ℂ) := by simp [Complex.star_def]
      rw [hstarZ]
    have hH_conj2 : Hᴴ = ∑ a : Fin N, ∑ b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then F b a
          else (2 : ℂ) • F b a
        else 0) := by
      rw [hH_eq, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a.1 ≤ b.1
      · rw [if_pos hab, if_pos hab]
        by_cases heq : a.1 = b.1
        · rw [if_pos heq, if_pos heq]; exact hF_conj a b
        · rw [if_neg heq, if_neg heq]
          have h2 : ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) = (2 : ℂ) • F a b := by
            dsimp only [F]; rw [Int.cast_mul, Int.cast_ofNat, smul_smul]
          rw [h2, Matrix.conjTranspose_smul, hF_conj a b]
          have hstar2 : star (2 : ℂ) = (2 : ℂ) := by simp [Complex.star_def]
          rw [hstar2]
      · rw [if_neg hab, if_neg hab, Matrix.conjTranspose_zero]
    rw [hH_conj2, hH_eq, ← Finset.sum_add_distrib]
    have hsplitL : ∀ a b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
          else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
        else 0) +
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then F b a
          else (2 : ℂ) • F b a
        else 0) =
        (2 : ℂ) • ((if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) +
          (if a.1 < b.1 then F b a else 0)) := by
      intro a b
      by_cases hab : a.1 ≤ b.1
      · rw [if_pos hab, if_pos hab]
        by_cases heq : a.1 = b.1
        · have hlt : ¬ a.1 < b.1 := by omega
          have hba : b = a := Fin.ext heq.symm
          subst hba
          simp only [heq, ↓reduceIte, hlt, add_zero]
          change F b b + F b b = (2 : ℂ) • F b b
          rw [two_smul]
        · have hlt : a.1 < b.1 := by omega
          rw [if_neg heq, if_neg heq, if_neg heq, if_pos hlt, if_pos hlt, zero_add]
          have h2 : ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) = (2 : ℂ) • F a b := by
            dsimp only [F]; rw [Int.cast_mul, Int.cast_ofNat, smul_smul]
          rw [h2, smul_add]
      · have heq : a.1 ≠ b.1 := by omega
        have hlt : ¬ a.1 < b.1 := by omega
        simp [hab, heq, hlt]
    have hinner_add : ∀ a : Fin N,
        (∑ b : Fin N,
          if a.1 ≤ b.1 then
            if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
            else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
          else 0) +
        (∑ b : Fin N,
          if a.1 ≤ b.1 then
            if a.1 = b.1 then F b a
            else (2 : ℂ) • F b a
          else 0) =
        (2 : ℂ) • ∑ b : Fin N,
          ((if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) +
            (if a.1 < b.1 then F b a else 0)) := by
      intro a
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => hsplitL a b
    simp_rw [hinner_add]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    have hsplitR : ∀ a b : Fin N,
        F a b = (if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) +
          (if b.1 < a.1 then F a b else 0) := by
      intro a b
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · have hne : a.1 ≠ b.1 := by omega
        have hngt : ¬ b.1 < a.1 := by omega
        simp [hlt, hne, hngt]
      · have hn1 : ¬ a.1 < b.1 := by omega
        have hn2 : ¬ b.1 < a.1 := by omega
        simp [heq, hn1, hn2]
      · have hne : a.1 ≠ b.1 := by omega
        have hnlt : ¬ a.1 < b.1 := by omega
        simp [hgt, hne, hnlt]
    have hR : ∑ a : Fin N, ∑ b : Fin N, F a b =
        ((∑ a : Fin N, ∑ b : Fin N, if a.1 = b.1 then F a b else 0) +
         ∑ a : Fin N, ∑ b : Fin N, if a.1 < b.1 then F a b else 0) +
        ∑ a : Fin N, ∑ b : Fin N, if b.1 < a.1 then F a b else 0 := by
      calc ∑ a : Fin N, ∑ b : Fin N, F a b
          = ∑ a : Fin N, ∑ b : Fin N,
              ((if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) +
               (if b.1 < a.1 then F a b else 0)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplitR a b
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    change ((∑ a : Fin N, ∑ b : Fin N, if a.1 = b.1 then F a b else 0) +
         ∑ a : Fin N, ∑ b : Fin N, if a.1 < b.1 then F a b else 0) +
        (∑ a : Fin N, ∑ b : Fin N, if a.1 < b.1 then F b a else 0) = ∑ a : Fin N, ∑ b : Fin N, F a b
    rw [hR]
    congr 1
    rw [Finset.sum_comm]
  have hgram_eq : ∀ terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)),
      ∑ a : Fin N, ∑ b : Fin N, ((gramEntryNat terms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) =
      terms.foldr (fun (w, vP, vN) acc =>
        let V := ∑ a : Fin N, ((natPairCoeff vP vN a.1 : ℤ) : ℂ) • T a
        ((w : ℕ) : ℂ) • (Vᴴ * V) + acc) 0 := by
    intro terms
    induction terms with
    | nil => simp [gramEntryNat]
    | cons t rest ih =>
      rcases t with ⟨w, vP, vN⟩
      simp only [List.foldr_cons, gramEntryNat, List.foldl_cons]
      have hge : ∀ a b : Fin N,
          rest.foldl (fun s (w', vP', vN') =>
            s + (w' : ℤ) * natPairCoeff vP' vN' a.1 * natPairCoeff vP' vN' b.1)
            (0 + (w : ℤ) * natPairCoeff vP vN a.1 * natPairCoeff vP vN b.1) =
          (w : ℤ) * natPairCoeff vP vN a.1 * natPairCoeff vP vN b.1 + gramEntryNat rest a.1 b.1 := by
        intro a b; rw [gramEntryNat_foldl_add]; ring
      simp_rw [hge, Int.cast_add, add_smul, Finset.sum_add_distrib, ih]
      congr 1
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_smul, hadj a, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      have hstar : star ((natPairCoeff vP vN a.1 : ℤ) : ℂ) = ((natPairCoeff vP vN a.1 : ℤ) : ℂ) := by
        simp [Complex.star_def]
      rw [hstar]; push_cast; ring
  have hpsd : ∀ terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)),
      (terms.foldr (fun (w, vP, vN) acc =>
        let V := ∑ a : Fin N, ((natPairCoeff vP vN a.1 : ℤ) : ℂ) • T a
        ((w : ℕ) : ℂ) • (Vᴴ * V) + acc) 0).PosSemidef := by
    intro terms
    induction terms with
    | nil => exact Matrix.PosSemidef.zero
    | cons t rest ih =>
      rcases t with ⟨w, vP, vN⟩
      simp only [List.foldr_cons]
      have hwc : (0 : ℂ) ≤ ((w : ℕ) : ℂ) := by
        rw [Complex.le_def]; exact ⟨by exact_mod_cast Nat.zero_le w, by simp⟩
      exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul hwc).add ih
  refine ⟨hmain_full, _, hpsd gTerms, ?_⟩
  rw [← hH_add, hH_add_eq, hgram_eq gTerms]

/-! ### 4. Single-Pass Pure-Nat GMP 4-Way SOS Checker & Main Theorem -/

/-- Tail-recursive O(len) splitter that forces every `Fin N` index to a raw GMP `Nat` ONCE
so `mkIntVec` thunks are never re-evaluated inside `natVecCoeff` or `gramRowStep`. -/
private def splitIntVecAux {N : ℕ} :
    List (Fin N × ℤ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [], accP, accN => (accP, accN)
  | (_, .ofNat 0) :: rest, accP, accN => splitIntVecAux rest accP accN
  | (a, .ofNat (k + 1)) :: rest, accP, accN =>
    forceNat a.1 fun ai => splitIntVecAux rest ((ai, Nat.add k 1) :: accP) accN
  | (a, .negSucc k) :: rest, accP, accN =>
    forceNat a.1 fun ai => splitIntVecAux rest accP ((ai, Nat.add k 1) :: accN)

private lemma splitIntVecAux_bnd {N : ℕ} (v : List (Fin N × ℤ)) (accP accN : List (ℕ × ℕ))
    (hP : ∀ p ∈ accP, p.1 < N) (hN : ∀ p ∈ accN, p.1 < N) :
    (∀ p ∈ (splitIntVecAux v accP accN).1, p.1 < N) ∧
    (∀ p ∈ (splitIntVecAux v accP accN).2, p.1 < N) := by
  induction v generalizing accP accN with
  | nil => exact ⟨hP, hN⟩
  | cons x rest ih =>
    rcases x with ⟨a, z⟩
    cases z with
    | ofNat m =>
      cases m with
      | zero => exact ih accP accN hP hN
      | succ k =>
        simp only [splitIntVecAux, forceNat_eq]
        exact ih _ _ (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact a.2
          · exact hP p hp') hN
    | negSucc k =>
      simp only [splitIntVecAux, forceNat_eq]
      exact ih _ _ hP (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact a.2
        · exact hN p hp')

/-- Tail-recursive O(total nnz) term splitter; pattern-matching its output once materializes the
entire list before `gramSOSTreeNat` runs. -/
private def splitAllTermsAux {N : ℕ} :
    List (ℕ × List (Fin N × ℤ)) →
    List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) →
    List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))
  | [], acc => acc
  | (w, v) :: rest, acc =>
    match Nat.beq w 0 with
    | true => splitAllTermsAux rest acc
    | false =>
      match splitIntVecAux v [] [] with
      | (vP, vN) => splitAllTermsAux rest ((w, vP, vN) :: acc)

private lemma splitAllTermsAux_bnd {N : ℕ} (terms : List (ℕ × List (Fin N × ℤ)))
    (acc : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hacc : ∀ t ∈ acc, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N)) :
    ∀ t ∈ splitAllTermsAux terms acc, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N) := by
  induction terms generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    rcases x with ⟨w, v⟩
    simp only [splitAllTermsAux]
    cases Nat.beq w 0 with
    | true => exact ih acc hacc
    | false =>
      have hsp := splitIntVecAux_bnd v [] [] (by simp) (by simp)
      exact ih _ (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hsp
        · exact hacc t ht')

/-- Pure-`Nat` leaf equality check for `((p1 - n1) + (p2 - n2)) * q.2 = q.1 * ds2`. -/
private def checkLeafNat (sp sn ds2 : ℕ) (q : ℤ × ℕ) : Bool :=
  match q.1 with
  | .ofNat tPos =>
    Nat.beq (Nat.mul sp q.2) (Nat.add (Nat.mul sn q.2) (Nat.mul tPos ds2))
  | .negSucc k =>
    Nat.beq (Nat.add (Nat.mul sp q.2) (Nat.mul (Nat.add k 1) ds2)) (Nat.mul sn q.2)

private lemma checkLeafNat_eq (p1 n1 p2 n2 ds2 : ℕ) (q : ℤ × ℕ)
    (h : checkLeafNat (Nat.add p1 p2) (Nat.add n1 n2) ds2 q = true) :
    (((p1 : ℤ) - (n1 : ℤ)) + ((p2 : ℤ) - (n2 : ℤ))) * (q.2 : ℤ) = q.1 * (ds2 : ℤ) := by
  unfold checkLeafNat at h
  cases hq : q.1 with
  | ofNat tPos =>
    rw [hq] at h
    have heq := Nat.beq_eq.mp h
    have heqZ : (((Nat.mul (Nat.add p1 p2) q.2 : ℕ) : ℤ)) =
        (((Nat.add (Nat.mul (Nat.add n1 n2) q.2) (Nat.mul tPos ds2) : ℕ) : ℤ)) :=
      congr_arg (fun x : ℕ => (x : ℤ)) heq
    change ((((p1 + p2) * q.2 : ℕ) : ℤ)) = ((((n1 + n2) * q.2 + tPos * ds2 : ℕ) : ℤ)) at heqZ
    push_cast at heqZ
    simp only [Int.ofNat_eq_natCast]
    linarith
  | negSucc k =>
    rw [hq] at h
    have heq := Nat.beq_eq.mp h
    have heqZ : (((Nat.add (Nat.mul (Nat.add p1 p2) q.2) (Nat.mul (Nat.add k 1) ds2) : ℕ) : ℤ)) =
        (((Nat.mul (Nat.add n1 n2) q.2 : ℕ) : ℤ)) :=
      congr_arg (fun x : ℕ => (x : ℤ)) heq
    change ((((p1 + p2) * q.2 + (k + 1) * ds2 : ℕ) : ℤ)) = ((((n1 + n2) * q.2 : ℕ) : ℤ)) at heqZ
    push_cast at heqZ
    rw [Int.negSucc_eq]
    push_cast
    linarith

/-- Evaluates `gramSOSTreeNat` ONCE (by pattern-matching on `NatPairQTree`) and checks the
symmetrized leaves in pure GMP `Nat`. -/
private def checkSymTreeNat {N : ℕ} (adj : Fin N → Fin N) (ds2 : ℕ)
    (targetND : Fin N → ℤ × ℕ) : NatPairQTree → Bool
  | .leaf p n =>
    if hc : 0 < N then
      checkLeafNat (Nat.add p p) (Nat.add n n) ds2 (targetND ⟨0, hc⟩)
    else true
  | .node4 c0 c1 c2 c3 =>
    let tree := NatPairQTree.node4 c0 c1 c2 c3
    tree.allLeaves N (fun c p1 n1 =>
      if hc : c < N then
        match tree.getPN (adj ⟨c, hc⟩).1 with
        | (p2, n2) => checkLeafNat (Nat.add p1 p2) (Nat.add n1 n2) ds2 (targetND ⟨c, hc⟩)
      else true) 0 1

/-- Single-pass pure-`Nat` GMP 4-way tree SOS certificate checker using Gram-matrix collapse,
Hermitian half-sum, forced raw `Nat` indices, and zero `ite` in the hot loop
(depth 3 for `N ≤ 64`, depth 4 for `N ≤ 128`). -/
def checkScaledIntSOS {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (commonDen scaleDen : ℕ)
    (scaledTerms : List (ℕ × List (Fin N × ℤ)))
    (targetND : Fin N → ℤ × ℕ) : Bool :=
  match Nat.ble N 128 with
  | false => false
  | true =>
    match Nat.beq commonDen 0 with
    | true => false
    | false =>
      let depth := match Nat.ble N 64 with | true => 3 | false => 4
      let rDepth := match Nat.ble N 64 with | true => 6 | false => 7
      forceNat (Nat.mul 2 (Nat.mul commonDen scaleDen)) fun ds2 =>
        match splitAllTermsAux scaledTerms [] with
        | [] => checkSymTreeNat adj ds2 targetND (gramSOSTreeNat depth rDepth adj mulTable [])
        | t :: rest => checkSymTreeNat adj ds2 targetND (gramSOSTreeNat depth rDepth adj mulTable (t :: rest))

/-- **Pure-Nat GMP 4-Way Tree Gram-Collapsed SOS Positivity Theorem**:
Eliminates all `Int` and `ℚ` arithmetic, big-integer `Nat.pow`, `ite` overhead, and unforced
`Fin` thunks from the SOS kernel check while preserving the exact public interface. -/
theorem linComb_posSemidef_of_scaledIntSOS {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (intScale : ℚ)
    (scaleDen : ℕ) (hS : 0 < scaleDen) (hScale : intScale = 1 / (scaleDen : ℚ))
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (commonDen : ℕ) (hD : 0 < commonDen)
    (scaledTerms : List (ℕ × List (Fin N × ℤ)))
    (targetND : Fin N → ℤ × ℕ)
    (hden_pos : ∀ c : Fin N, 0 < (targetND c).2)
    (target : Fin N → ℚ)
    (htarget : ∀ c : Fin N, target c = ((targetND c).1 : ℚ) / ((targetND c).2 : ℚ))
    (hmatch : checkScaledIntSOS adj mulTable commonDen scaleDen scaledTerms targetND = true) :
    (∑ c : Fin N, ((target c : ℚ) : ℂ) • T c).PosSemidef := by
  cases hN : Nat.ble N 128 with
  | false =>
    unfold checkScaledIntSOS at hmatch
    rw [hN] at hmatch
    exact absurd hmatch Bool.false_ne_true
  | true =>
    have hN_le : N ≤ 128 := Nat.ble_eq.mp hN
    have hD0 : Nat.beq commonDen 0 = false := by
      cases h : Nat.beq commonDen 0 with
      | false => rfl
      | true => have := Nat.beq_eq.mp h; omega
    let depth := match Nat.ble N 64 with | true => 3 | false => 4
    let rDepth := match Nat.ble N 64 with | true => 6 | false => 7
    have hN_q : N ≤ 4 ^ depth := by
      dsimp only [depth]
      cases h64 : Nat.ble N 64 with
      | true => dsimp only; have := Nat.ble_eq.mp h64; omega
      | false => dsimp only; omega
    have hN_r : N ≤ 2 ^ rDepth := by
      dsimp only [rDepth]
      cases h64 : Nat.ble N 64 with
      | true => dsimp only; have := Nat.ble_eq.mp h64; omega
      | false => dsimp only; omega
    have hdepth_pos : 0 < depth := by
      dsimp only [depth]
      cases Nat.ble N 64 <;> dsimp only <;> omega
    let gTerms := splitAllTermsAux scaledTerms []
    have hg_bnd : ∀ t ∈ gTerms, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N) :=
      splitAllTermsAux_bnd scaledTerms [] (by simp)
    obtain ⟨hfull, P, hP, hsum⟩ :=
      gramSOSTreeNat_spec depth rDepth hN_q hN_r T adj hadj_inv intScale mulTable hadj hmul gTerms hg_bnd
    have hmatch_tree :
        checkSymTreeNat adj (Nat.mul 2 (Nat.mul commonDen scaleDen)) targetND
          (gramSOSTreeNat depth rDepth adj mulTable gTerms) = true := by
      unfold checkScaledIntSOS at hmatch
      rw [hN, hD0] at hmatch
      simp only [forceNat_eq] at hmatch
      cases hg : splitAllTermsAux scaledTerms [] with
      | nil =>
        rw [hg] at hmatch
        simpa only [gTerms, depth, rDepth, hg] using hmatch
      | cons t rest =>
        rw [hg] at hmatch
        simpa only [gTerms, depth, rDepth, hg] using hmatch
    have hmatch' : ∀ c : Fin N,
        ((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 +
          (gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ (adj c).1) * ((targetND c).2 : ℤ) =
        (targetND c).1 * ((2 * commonDen * scaleDen : ℕ) : ℤ) := by
      intro c
      cases ht : gramSOSTreeNat depth rDepth adj mulTable gTerms with
      | leaf p n =>
        rw [ht] at hfull
        cases hd : depth with
        | zero => omega
        | succ _ => rw [hd] at hfull; exact absurd hfull id
      | node4 c0 c1 c2 c3 =>
        rw [ht] at hmatch_tree hfull
        simp only [checkSymTreeNat] at hmatch_tree
        have hleaf := NatPairQTree.allLeaves_eq_true N depth (NatPairQTree.node4 c0 c1 c2 c3) hfull _ 0 1 hmatch_tree c.1 (by omega) (by simpa using c.2)
        simp only [zero_add, mul_one, dif_pos c.2, Fin.eta, NatPairQTree.getPN_eq] at hleaf
        have heq := checkLeafNat_eq _ _ _ _ _ _ hleaf
        have hds : Nat.mul 2 (Nat.mul commonDen scaleDen) = 2 * commonDen * scaleDen := by
          change 2 * (commonDen * scaleDen) = 2 * commonDen * scaleDen; ring
        rw [hds] at heq
        simpa only [NatPairQTree.getZ] using heq
    let inv2D : ℂ := (((1 : ℚ) / (2 * (commonDen : ℚ)) : ℚ) : ℂ)
    have hinvD_nn : (0 : ℂ) ≤ (((1 : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) := by
      rw [Complex.le_def]
      refine ⟨?_, by simp⟩
      simp only [Complex.ratCast_re]
      exact_mod_cast div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (Nat.cast_nonneg commonDen)
    have heq : ∑ c : Fin N, ((target c : ℚ) : ℂ) • T c = (((1 : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) • P := by
      have h2eq : inv2D • ((2 : ℂ) • P) = (((1 : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) • P := by
        rw [smul_smul]; congr 1; simp only [inv2D]; push_cast; ring
      rw [← h2eq, ← hsum, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul]
      congr 1
      have hq : target c = (1 / ((2 * commonDen * scaleDen : ℕ) : ℚ)) *
          (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 +
            (gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℚ) := by
        have hden : ((targetND c).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hden_pos c).ne'
        have hDS : ((2 * commonDen * scaleDen : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hD.ne') hS.ne')
        have hm : (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 +
              (gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℚ) * ((targetND c).2 : ℚ) =
            ((targetND c).1 : ℚ) * ((2 * commonDen * scaleDen : ℕ) : ℚ) := by
          exact_mod_cast hmatch' c
        rw [htarget c]
        field_simp
        linarith [hm]
      have hc : ((target c : ℚ) : ℂ) =
          (inv2D * ((intScale : ℚ) : ℂ)) *
          (((gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ c.1 +
            (gramSOSTreeNat depth rDepth adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℂ) := by
        simp only [inv2D, hScale]
        rw [hq]
        push_cast; ring
      exact hc
    rw [heq]
    exact hP.smul hinvD_nn

end SymPower

end Entanglement
