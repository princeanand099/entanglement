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

/-! ### 2. Pure-Nat GMP-Accelerated Gram-Collapsed SOS Positivity Engine -/

/-- Sum of `List (Fin N × ℤ)` against basis matrices `T`. -/
def intLinComb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (v : List (Fin N × ℤ)) : Matrix ι ι ℂ :=
  v.foldr (fun (a, na) acc => ((na : ℤ) : ℂ) • T a + acc) 0

/-- Balanced binary tree of `(pos, neg) : ℕ × ℕ` pairs for O(log N) kernel updates
using 100% GMP-accelerated `Nat` arithmetic (depth 7 covers `N ≤ 128`). -/
private inductive NatPairTree
  | leaf (p n : ℕ)
  | node (l r : NatPairTree)

private def NatPairTree.zero : ℕ → NatPairTree
  | 0 => .leaf 0 0
  | d + 1 =>
    let t := NatPairTree.zero d
    .node t t

private def NatPairTree.mkLeafP (n : ℕ) : ℕ → NatPairTree
  | 0 => .leaf 0 n
  | k + 1 => .leaf (Nat.add k 1) n

private def NatPairTree.mkLeafN (p : ℕ) : ℕ → NatPairTree
  | 0 => .leaf p 0
  | k + 1 => .leaf p (Nat.add k 1)

private def NatPairTree.mkLeafPN : ℕ → ℕ → NatPairTree
  | 0, 0 => .leaf 0 0
  | 0, m + 1 => .leaf 0 (Nat.add m 1)
  | k + 1, 0 => .leaf (Nat.add k 1) 0
  | k + 1, m + 1 => .leaf (Nat.add k 1) (Nat.add m 1)

private def NatPairTree.mkNodeL (r : NatPairTree) : NatPairTree → NatPairTree
  | .leaf p n => .node (.leaf p n) r
  | .node ll lr => .node (.node ll lr) r

private def NatPairTree.mkNodeR (l : NatPairTree) : NatPairTree → NatPairTree
  | .leaf p n => .node l (.leaf p n)
  | .node rl rr => .node l (.node rl rr)

private def NatPairTree.mkNodeBoth : NatPairTree → NatPairTree → NatPairTree
  | .leaf p1 n1, .leaf p2 n2 => .node (.leaf p1 n1) (.leaf p2 n2)
  | .leaf p1 n1, .node rl rr => .node (.leaf p1 n1) (.node rl rr)
  | .node ll lr, .leaf p2 n2 => .node (.node ll lr) (.leaf p2 n2)
  | .node ll lr, .node rl rr => .node (.node ll lr) (.node rl rr)

private lemma NatPairTree.mkLeafP_eq (n p : ℕ) : NatPairTree.mkLeafP n p = .leaf p n := by
  cases p <;> rfl

private lemma NatPairTree.mkLeafN_eq (p n : ℕ) : NatPairTree.mkLeafN p n = .leaf p n := by
  cases n <;> rfl

private lemma NatPairTree.mkLeafPN_eq (p n : ℕ) : NatPairTree.mkLeafPN p n = .leaf p n := by
  cases p <;> cases n <;> rfl

private lemma NatPairTree.mkNodeL_eq (r l : NatPairTree) : NatPairTree.mkNodeL r l = .node l r := by
  cases l <;> rfl

private lemma NatPairTree.mkNodeR_eq (l r : NatPairTree) : NatPairTree.mkNodeR l r = .node l r := by
  cases r <;> rfl

private lemma NatPairTree.mkNodeBoth_eq (l r : NatPairTree) :
    NatPairTree.mkNodeBoth l r = .node l r := by
  cases l <;> cases r <;> rfl

private def NatPairTree.getP : NatPairTree → ℕ → ℕ
  | .leaf p _, _ => p
  | .node l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then l.getP (Nat.div idx 2) else r.getP (Nat.div idx 2)

private def NatPairTree.getN : NatPairTree → ℕ → ℕ
  | .leaf _ n, _ => n
  | .node l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then l.getN (Nat.div idx 2) else r.getN (Nat.div idx 2)

private def NatPairTree.getPN : NatPairTree → ℕ → ℕ × ℕ
  | .leaf p n, _ => (p, n)
  | .node l r, idx =>
    if Nat.beq (Nat.mod idx 2) 0 then l.getPN (Nat.div idx 2) else r.getPN (Nat.div idx 2)

private lemma NatPairTree.getPN_eq (t : NatPairTree) (idx : ℕ) :
    t.getPN idx = (t.getP idx, t.getN idx) := by
  induction t generalizing idx with
  | leaf p n => rfl
  | node l r ihl ihr =>
    simp only [NatPairTree.getPN, NatPairTree.getP, NatPairTree.getN]
    split_ifs
    · exact ihl _
    · exact ihr _

/-- Signed value at leaf `idx` (used only in proofs, never in kernel evaluation). -/
private def NatPairTree.getZ (t : NatPairTree) (idx : ℕ) : ℤ :=
  (t.getP idx : ℤ) - (t.getN idx : ℤ)

private def NatPairTree.addPos : NatPairTree → ℕ → ℕ → NatPairTree
  | .leaf p n, _, x => NatPairTree.mkLeafP n (Nat.add p x)
  | .node l r, idx, x =>
    if Nat.beq (Nat.mod idx 2) 0 then NatPairTree.mkNodeL r (l.addPos (Nat.div idx 2) x)
    else NatPairTree.mkNodeR l (r.addPos (Nat.div idx 2) x)

private def NatPairTree.addNeg : NatPairTree → ℕ → ℕ → NatPairTree
  | .leaf p n, _, x => NatPairTree.mkLeafN p (Nat.add n x)
  | .node l r, idx, x =>
    if Nat.beq (Nat.mod idx 2) 0 then NatPairTree.mkNodeL r (l.addNeg (Nat.div idx 2) x)
    else NatPairTree.mkNodeR l (r.addNeg (Nat.div idx 2) x)

private def NatPairTree.addTree : NatPairTree → NatPairTree → NatPairTree
  | .leaf p1 n1, .leaf p2 n2 => NatPairTree.mkLeafPN (Nat.add p1 p2) (Nat.add n1 n2)
  | .node l1 r1, .node l2 r2 => NatPairTree.mkNodeBoth (l1.addTree l2) (r1.addTree r2)
  | t1, _ => t1

private def NatPairTree.addScaledTree (M : ℕ) : NatPairTree → NatPairTree → NatPairTree
  | .leaf p1 n1, .leaf p2 n2 =>
    NatPairTree.mkLeafPN (Nat.add p1 (Nat.mul M p2)) (Nat.add n1 (Nat.mul M n2))
  | .node l1 r1, .node l2 r2 =>
    NatPairTree.mkNodeBoth (l1.addScaledTree M l2) (r1.addScaledTree M r2)
  | t1, _ => t1

private def NatPairTree.allLeaves (f : ℕ → ℕ → ℕ → Bool) : NatPairTree → ℕ → ℕ → Bool
  | .leaf p n, base, _ => f base p n
  | .node l r, base, stride =>
    l.allLeaves f base (Nat.mul 2 stride) &&
    r.allLeaves f (Nat.add base stride) (Nat.mul 2 stride)

private def NatPairTree.foldLeaves (f : NatPairTree → ℕ → ℕ → ℕ → NatPairTree) :
    NatPairTree → ℕ → ℕ → NatPairTree → NatPairTree
  | .leaf p n, base, _, acc => f acc base p n
  | .node l r, base, stride, acc =>
    r.foldLeaves f (Nat.add base stride) (Nat.mul 2 stride)
      (l.foldLeaves f base (Nat.mul 2 stride) acc)

private def NatPairTree.Full : ℕ → NatPairTree → Prop
  | 0, .leaf _ _ => True
  | d + 1, .node l r => l.Full d ∧ r.Full d
  | _, _ => False

private lemma NatPairTree.zero_full (d : ℕ) : (NatPairTree.zero d).Full d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma NatPairTree.getP_zero (d idx : ℕ) : (NatPairTree.zero d).getP idx = 0 := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih =>
    simp only [NatPairTree.zero, NatPairTree.getP]
    split_ifs <;> exact ih _

private lemma NatPairTree.getN_zero (d idx : ℕ) : (NatPairTree.zero d).getN idx = 0 := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih =>
    simp only [NatPairTree.zero, NatPairTree.getN]
    split_ifs <;> exact ih _

private lemma NatPairTree.getZ_zero (d idx : ℕ) : (NatPairTree.zero d).getZ idx = 0 := by
  simp [NatPairTree.getZ, NatPairTree.getP_zero, NatPairTree.getN_zero]

private lemma NatPairTree.addPos_full (d : ℕ) (t : NatPairTree) (idx x : ℕ) (ht : t.Full d) :
    (t.addPos idx x).Full d := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf p n => simp [NatPairTree.addPos, NatPairTree.mkLeafP_eq, NatPairTree.Full]
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node l r =>
      simp only [NatPairTree.addPos]
      split_ifs
      · rw [NatPairTree.mkNodeL_eq]; exact ⟨ih l (Nat.div idx 2) ht.1, ht.2⟩
      · rw [NatPairTree.mkNodeR_eq]; exact ⟨ht.1, ih r (Nat.div idx 2) ht.2⟩

private lemma NatPairTree.addNeg_full (d : ℕ) (t : NatPairTree) (idx x : ℕ) (ht : t.Full d) :
    (t.addNeg idx x).Full d := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf p n => simp [NatPairTree.addNeg, NatPairTree.mkLeafN_eq, NatPairTree.Full]
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node l r =>
      simp only [NatPairTree.addNeg]
      split_ifs
      · rw [NatPairTree.mkNodeL_eq]; exact ⟨ih l (Nat.div idx 2) ht.1, ht.2⟩
      · rw [NatPairTree.mkNodeR_eq]; exact ⟨ht.1, ih r (Nat.div idx 2) ht.2⟩

private lemma NatPairTree.getP_addPos (d : ℕ) (t : NatPairTree) (idx k x : ℕ)
    (ht : t.Full d) (hi : idx < 2 ^ d) (hk : k < 2 ^ d) :
    (t.addPos idx x).getP k = t.getP k + if k = idx then x else 0 := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf p n =>
      have hki : k = idx := by omega
      simp [NatPairTree.addPos, NatPairTree.mkLeafP_eq, NatPairTree.getP, hki]
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node l r =>
      have hi' : idx / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
      have hk' : k / 2 < 2 ^ d := by rw [pow_succ] at hk; omega
      simp only [NatPairTree.addPos]
      by_cases h1 : Nat.beq (Nat.mod idx 2) 0 = true
      · rw [if_pos h1, NatPairTree.mkNodeL_eq]
        simp only [NatPairTree.getP]
        have h1' : idx % 2 = 0 := Nat.beq_eq.mp h1
        by_cases h2 : Nat.beq (Nat.mod k 2) 0 = true
        · have h2' : k % 2 = 0 := Nat.beq_eq.mp h2
          rw [if_pos h2, if_pos h2, ih l (Nat.div idx 2) (Nat.div k 2) ht.1 hi' hk']
          have hiff : (Nat.div k 2 = Nat.div idx 2) ↔ (k = idx) := by
            change (k / 2 = idx / 2) ↔ (k = idx); omega
          by_cases hki : k = idx
          · simp [hki, hiff.mpr hki]
          · simp [hki, mt hiff.mp hki]
        · have h2' : k % 2 ≠ 0 := fun h => h2 (Nat.beq_eq.mpr h)
          rw [if_neg h2, if_neg h2]
          have hne : k ≠ idx := by omega
          simp [hne]
      · rw [if_neg h1, NatPairTree.mkNodeR_eq]
        simp only [NatPairTree.getP]
        have h1' : idx % 2 ≠ 0 := fun h => h1 (Nat.beq_eq.mpr h)
        by_cases h2 : Nat.beq (Nat.mod k 2) 0 = true
        · have h2' : k % 2 = 0 := Nat.beq_eq.mp h2
          rw [if_pos h2, if_pos h2]
          have hne : k ≠ idx := by omega
          simp [hne]
        · have h2' : k % 2 ≠ 0 := fun h => h2 (Nat.beq_eq.mpr h)
          rw [if_neg h2, if_neg h2, ih r (Nat.div idx 2) (Nat.div k 2) ht.2 hi' hk']
          have hiff : (Nat.div k 2 = Nat.div idx 2) ↔ (k = idx) := by
            change (k / 2 = idx / 2) ↔ (k = idx); omega
          by_cases hki : k = idx
          · simp [hki, hiff.mpr hki]
          · simp [hki, mt hiff.mp hki]

private lemma NatPairTree.getN_addPos (d : ℕ) (t : NatPairTree) (idx k x : ℕ) (ht : t.Full d) :
    (t.addPos idx x).getN k = t.getN k := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf p n => simp [NatPairTree.addPos, NatPairTree.mkLeafP_eq, NatPairTree.getN]
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node l r =>
      simp only [NatPairTree.addPos]
      split_ifs with h1
      · rw [NatPairTree.mkNodeL_eq]; simp only [NatPairTree.getN]
        split_ifs
        · exact ih l (Nat.div idx 2) (Nat.div k 2) ht.1
        · rfl
      · rw [NatPairTree.mkNodeR_eq]; simp only [NatPairTree.getN]
        split_ifs
        · rfl
        · exact ih r (Nat.div idx 2) (Nat.div k 2) ht.2

private lemma NatPairTree.getN_addNeg (d : ℕ) (t : NatPairTree) (idx k x : ℕ)
    (ht : t.Full d) (hi : idx < 2 ^ d) (hk : k < 2 ^ d) :
    (t.addNeg idx x).getN k = t.getN k + if k = idx then x else 0 := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf p n =>
      have hki : k = idx := by omega
      simp [NatPairTree.addNeg, NatPairTree.mkLeafN_eq, NatPairTree.getN, hki]
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node l r =>
      have hi' : idx / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
      have hk' : k / 2 < 2 ^ d := by rw [pow_succ] at hk; omega
      simp only [NatPairTree.addNeg]
      by_cases h1 : Nat.beq (Nat.mod idx 2) 0 = true
      · rw [if_pos h1, NatPairTree.mkNodeL_eq]
        simp only [NatPairTree.getN]
        have h1' : idx % 2 = 0 := Nat.beq_eq.mp h1
        by_cases h2 : Nat.beq (Nat.mod k 2) 0 = true
        · have h2' : k % 2 = 0 := Nat.beq_eq.mp h2
          rw [if_pos h2, if_pos h2, ih l (Nat.div idx 2) (Nat.div k 2) ht.1 hi' hk']
          have hiff : (Nat.div k 2 = Nat.div idx 2) ↔ (k = idx) := by
            change (k / 2 = idx / 2) ↔ (k = idx); omega
          by_cases hki : k = idx
          · simp [hki, hiff.mpr hki]
          · simp [hki, mt hiff.mp hki]
        · have h2' : k % 2 ≠ 0 := fun h => h2 (Nat.beq_eq.mpr h)
          rw [if_neg h2, if_neg h2]
          have hne : k ≠ idx := by omega
          simp [hne]
      · rw [if_neg h1, NatPairTree.mkNodeR_eq]
        simp only [NatPairTree.getN]
        have h1' : idx % 2 ≠ 0 := fun h => h1 (Nat.beq_eq.mpr h)
        by_cases h2 : Nat.beq (Nat.mod k 2) 0 = true
        · have h2' : k % 2 = 0 := Nat.beq_eq.mp h2
          rw [if_pos h2, if_pos h2]
          have hne : k ≠ idx := by omega
          simp [hne]
        · have h2' : k % 2 ≠ 0 := fun h => h2 (Nat.beq_eq.mpr h)
          rw [if_neg h2, if_neg h2, ih r (Nat.div idx 2) (Nat.div k 2) ht.2 hi' hk']
          have hiff : (Nat.div k 2 = Nat.div idx 2) ↔ (k = idx) := by
            change (k / 2 = idx / 2) ↔ (k = idx); omega
          by_cases hki : k = idx
          · simp [hki, hiff.mpr hki]
          · simp [hki, mt hiff.mp hki]

private lemma NatPairTree.getP_addNeg (d : ℕ) (t : NatPairTree) (idx k x : ℕ) (ht : t.Full d) :
    (t.addNeg idx x).getP k = t.getP k := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf p n => simp [NatPairTree.addNeg, NatPairTree.mkLeafN_eq, NatPairTree.getP]
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node l r =>
      simp only [NatPairTree.addNeg]
      split_ifs with h1
      · rw [NatPairTree.mkNodeL_eq]; simp only [NatPairTree.getP]
        split_ifs
        · exact ih l (Nat.div idx 2) (Nat.div k 2) ht.1
        · rfl
      · rw [NatPairTree.mkNodeR_eq]; simp only [NatPairTree.getP]
        split_ifs
        · rfl
        · exact ih r (Nat.div idx 2) (Nat.div k 2) ht.2

private lemma NatPairTree.getZ_addPos (d : ℕ) (t : NatPairTree) (idx k x : ℕ)
    (ht : t.Full d) (hi : idx < 2 ^ d) (hk : k < 2 ^ d) :
    (t.addPos idx x).getZ k = t.getZ k + if k = idx then (x : ℤ) else 0 := by
  simp only [NatPairTree.getZ, NatPairTree.getP_addPos d t idx k x ht hi hk,
    NatPairTree.getN_addPos d t idx k x ht]
  split_ifs <;> push_cast <;> ring

private lemma NatPairTree.getZ_addNeg (d : ℕ) (t : NatPairTree) (idx k x : ℕ)
    (ht : t.Full d) (hi : idx < 2 ^ d) (hk : k < 2 ^ d) :
    (t.addNeg idx x).getZ k = t.getZ k - if k = idx then (x : ℤ) else 0 := by
  simp only [NatPairTree.getZ, NatPairTree.getP_addNeg d t idx k x ht,
    NatPairTree.getN_addNeg d t idx k x ht hi hk]
  split_ifs <;> push_cast <;> ring

private lemma NatPairTree.addTree_full (d : ℕ) (t1 t2 : NatPairTree)
    (h1 : t1.Full d) (h2 : t2.Full d) : (t1.addTree t2).Full d := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairTree.addTree, NatPairTree.mkLeafPN_eq, NatPairTree.Full]
      | node _ _ => exact absurd h2 id
    | node _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node l1 r1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node l2 r2 =>
        simp only [NatPairTree.addTree, NatPairTree.mkNodeBoth_eq]
        exact ⟨ih l1 l2 h1.1 h2.1, ih r1 r2 h1.2 h2.2⟩

private lemma NatPairTree.getP_addTree (d : ℕ) (t1 t2 : NatPairTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addTree t2).getP k = t1.getP k + t2.getP k := by
  induction d generalizing t1 t2 k with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairTree.addTree, NatPairTree.mkLeafPN_eq, NatPairTree.getP]
      | node _ _ => exact absurd h2 id
    | node _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node l1 r1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node l2 r2 =>
        simp only [NatPairTree.addTree, NatPairTree.mkNodeBoth_eq, NatPairTree.getP]
        split_ifs
        · exact ih l1 l2 h1.1 h2.1 _
        · exact ih r1 r2 h1.2 h2.2 _

private lemma NatPairTree.getN_addTree (d : ℕ) (t1 t2 : NatPairTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addTree t2).getN k = t1.getN k + t2.getN k := by
  induction d generalizing t1 t2 k with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairTree.addTree, NatPairTree.mkLeafPN_eq, NatPairTree.getN]
      | node _ _ => exact absurd h2 id
    | node _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node l1 r1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node l2 r2 =>
        simp only [NatPairTree.addTree, NatPairTree.mkNodeBoth_eq, NatPairTree.getN]
        split_ifs
        · exact ih l1 l2 h1.1 h2.1 _
        · exact ih r1 r2 h1.2 h2.2 _

private lemma NatPairTree.getZ_addTree (d : ℕ) (t1 t2 : NatPairTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addTree t2).getZ k = t1.getZ k + t2.getZ k := by
  simp only [NatPairTree.getZ, NatPairTree.getP_addTree d t1 t2 h1 h2 k,
    NatPairTree.getN_addTree d t1 t2 h1 h2 k]
  push_cast; ring

private lemma NatPairTree.addScaledTree_full (d M : ℕ) (t1 t2 : NatPairTree)
    (h1 : t1.Full d) (h2 : t2.Full d) : (t1.addScaledTree M t2).Full d := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairTree.addScaledTree, NatPairTree.mkLeafPN_eq, NatPairTree.Full]
      | node _ _ => exact absurd h2 id
    | node _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node l1 r1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node l2 r2 =>
        simp only [NatPairTree.addScaledTree, NatPairTree.mkNodeBoth_eq]
        exact ⟨ih l1 l2 h1.1 h2.1, ih r1 r2 h1.2 h2.2⟩

private lemma NatPairTree.getP_addScaledTree (d M : ℕ) (t1 t2 : NatPairTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addScaledTree M t2).getP k = t1.getP k + M * t2.getP k := by
  induction d generalizing t1 t2 k with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairTree.addScaledTree, NatPairTree.mkLeafPN_eq, NatPairTree.getP]
      | node _ _ => exact absurd h2 id
    | node _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node l1 r1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node l2 r2 =>
        simp only [NatPairTree.addScaledTree, NatPairTree.mkNodeBoth_eq, NatPairTree.getP]
        split_ifs
        · exact ih l1 l2 h1.1 h2.1 _
        · exact ih r1 r2 h1.2 h2.2 _

private lemma NatPairTree.getN_addScaledTree (d M : ℕ) (t1 t2 : NatPairTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addScaledTree M t2).getN k = t1.getN k + M * t2.getN k := by
  induction d generalizing t1 t2 k with
  | zero =>
    cases t1 with
    | leaf p1 n1 =>
      cases t2 with
      | leaf p2 n2 => simp [NatPairTree.addScaledTree, NatPairTree.mkLeafPN_eq, NatPairTree.getN]
      | node _ _ => exact absurd h2 id
    | node _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ _ => exact absurd h1 id
    | node l1 r1 =>
      cases t2 with
      | leaf _ _ => exact absurd h2 id
      | node l2 r2 =>
        simp only [NatPairTree.addScaledTree, NatPairTree.mkNodeBoth_eq, NatPairTree.getN]
        split_ifs
        · exact ih l1 l2 h1.1 h2.1 _
        · exact ih r1 r2 h1.2 h2.2 _

private lemma NatPairTree.getZ_addScaledTree (d M : ℕ) (t1 t2 : NatPairTree)
    (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addScaledTree M t2).getZ k = t1.getZ k + (M : ℤ) * t2.getZ k := by
  simp only [NatPairTree.getZ, NatPairTree.getP_addScaledTree d M t1 t2 h1 h2 k,
    NatPairTree.getN_addScaledTree d M t1 t2 h1 h2 k]
  push_cast; ring

private lemma NatPairTree.allLeaves_eq_true (d : ℕ) (t : NatPairTree) (ht : t.Full d)
    (f : ℕ → ℕ → ℕ → Bool) (base stride : ℕ)
    (h : t.allLeaves f base stride = true) :
    ∀ k < 2 ^ d, f (base + k * stride) (t.getP k) (t.getN k) = true := by
  induction d generalizing t base stride with
  | zero =>
    cases t with
    | leaf p n =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [NatPairTree.allLeaves, NatPairTree.getP, NatPairTree.getN] using h
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ _ => exact absurd ht id
    | node l r =>
      simp only [NatPairTree.allLeaves, Bool.and_eq_true] at h
      intro k hk
      have hk' : k / 2 < 2 ^ d := by rw [pow_succ] at hk; omega
      simp only [NatPairTree.getP, NatPairTree.getN]
      by_cases he : Nat.beq (Nat.mod k 2) 0 = true
      · rw [if_pos he, if_pos he]
        have he' : k % 2 = 0 := Nat.beq_eq.mp he
        have hstep := ih l ht.1 base (2 * stride) h.1 (k / 2) hk'
        have heq : base + k * stride = base + (k / 2) * (2 * stride) := by
          have : k = 2 * (k / 2) := by omega
          conv_lhs => rw [this]
          ring
        rw [heq]; exact hstep
      · rw [if_neg he, if_neg he]
        have he' : k % 2 ≠ 0 := fun h0 => he (Nat.beq_eq.mpr h0)
        have hstep := ih r ht.2 (base + stride) (2 * stride) h.2 (k / 2) hk'
        have heq : base + k * stride = (base + stride) + (k / 2) * (2 * stride) := by
          have : k = 2 * (k / 2) + 1 := by omega
          conv_lhs => rw [this]
          ring
        rw [heq]; exact hstep

private lemma NatPairTree.foldLeaves_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (d : ℕ) (src : NatPairTree) (hsrc : src.Full d)
    (f : NatPairTree → ℕ → ℕ → ℕ → NatPairTree) (g : ℕ → ℕ → ℕ → Matrix ι ι ℂ)
    (hf : ∀ (t : NatPairTree) (idx p n : ℕ), t.Full 7 →
      (f t idx p n).Full 7 ∧
      ∑ c : Fin N, ((f t idx p n).getZ c.1 : ℂ) • T c =
        (∑ c : Fin N, (t.getZ c.1 : ℂ) • T c) + g idx p n)
    (base stride : ℕ) (acc : NatPairTree) (hacc : acc.Full 7) :
    (src.foldLeaves f base stride acc).Full 7 ∧
    ∑ c : Fin N, ((src.foldLeaves f base stride acc).getZ c.1 : ℂ) • T c =
      (∑ c : Fin N, (acc.getZ c.1 : ℂ) • T c) +
        ∑ k : Fin (2 ^ d), g (base + k.1 * stride) (src.getP k.1) (src.getN k.1) := by
  induction d generalizing src base stride acc with
  | zero =>
    cases src with
    | leaf p n =>
      simp only [NatPairTree.foldLeaves]
      obtain ⟨hfull, hsum⟩ := hf acc base p n hacc
      refine ⟨hfull, ?_⟩
      rw [hsum]
      congr 1
      have h1 : ∑ k : Fin (2 ^ 0), g (base + k.1 * stride) ((NatPairTree.leaf p n).getP k.1)
          ((NatPairTree.leaf p n).getN k.1) = g base p n := by
        rw [Finset.sum_eq_single ⟨0, by norm_num⟩]
        · simp [NatPairTree.getP, NatPairTree.getN]
        · intro k _ hk; exfalso; apply hk; ext; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      exact h1.symm
    | node _ _ => exact absurd hsrc id
  | succ d ih =>
    cases src with
    | leaf _ _ => exact absurd hsrc id
    | node l r =>
      simp only [NatPairTree.foldLeaves]
      obtain ⟨h1_full, h1_sum⟩ := ih l hsrc.1 base (Nat.mul 2 stride) acc hacc
      obtain ⟨h2_full, h2_sum⟩ :=
        ih r hsrc.2 (Nat.add base stride) (Nat.mul 2 stride) _ h1_full
      refine ⟨h2_full, ?_⟩
      rw [h2_sum, h1_sum, add_assoc]
      congr 1
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (2 ^ (d + 1)) => k.1 % 2 = 0)]
      congr 1
      · refine (Finset.sum_bij
          (fun (j : Fin (2 ^ d)) _ => (⟨2 * j.1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (d + 1))))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun j1 _ j2 _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          (fun k hk => by
            have he : k.1 % 2 = 0 := (Finset.mem_filter.mp hk).2
            have hk2 : k.1 < 2 ^ d * 2 := by simpa [pow_succ] using k.2
            refine ⟨⟨k.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun j _ => by
            have hbeq : Nat.beq (Nat.mod (2 * j.1) 2) 0 = true := Nat.beq_eq.mpr (by change (2 * j.1) % 2 = 0; omega)
            have hdiv : Nat.div (2 * j.1) 2 = j.1 := by change (2 * j.1) / 2 = j.1; omega
            have hidx : base + j.1 * (Nat.mul 2 stride) = base + (2 * j.1) * stride := by
              change base + j.1 * (2 * stride) = base + (2 * j.1) * stride; ring
            simp only [NatPairTree.getP, NatPairTree.getN, hbeq, ↓reduceIte, hdiv, hidx])).symm
      · refine (Finset.sum_bij
          (fun (j : Fin (2 ^ d)) _ => (⟨2 * j.1 + 1, by rw [pow_succ]; omega⟩ : Fin (2 ^ (d + 1))))
          (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
          (fun j1 _ j2 _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          (fun k hk => by
            have ho : k.1 % 2 ≠ 0 := (Finset.mem_filter.mp hk).2
            have hk2 : k.1 < 2 ^ d * 2 := by simpa [pow_succ] using k.2
            refine ⟨⟨k.1 / 2, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun j _ => by
            have hbeq : Nat.beq (Nat.mod (2 * j.1 + 1) 2) 0 = false := by
              cases h : Nat.beq (Nat.mod (2 * j.1 + 1) 2) 0 with
              | false => rfl
              | true => exfalso; have h' : (2 * j.1 + 1) % 2 = 0 := Nat.beq_eq.mp h; omega
            have hdiv : Nat.div (2 * j.1 + 1) 2 = j.1 := by change (2 * j.1 + 1) / 2 = j.1; omega
            have hidx : Nat.add base stride + j.1 * (Nat.mul 2 stride) = base + (2 * j.1 + 1) * stride := by
              change (base + stride) + j.1 * (2 * stride) = base + (2 * j.1 + 1) * stride; ring
            simp only [NatPairTree.getP, NatPairTree.getN, hbeq, Bool.false_eq_true, ↓reduceIte, hdiv, hidx])).symm

private def sumRangeTreeNat (f : ℕ → NatPairTree) : ℕ → ℕ → NatPairTree
  | 0, lo => f lo
  | d + 1, lo =>
    NatPairTree.addTree (sumRangeTreeNat f d lo) (sumRangeTreeNat f d (Nat.add lo (Nat.pow 2 d)))

private lemma sumRangeTreeNat_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (f : ℕ → NatPairTree) (g : ℕ → Matrix ι ι ℂ)
    (hf : ∀ i : ℕ, (f i).Full 7 ∧ ∑ c : Fin N, ((f i).getZ c.1 : ℂ) • T c = g i)
    (d lo : ℕ) :
    (sumRangeTreeNat f d lo).Full 7 ∧
    ∑ c : Fin N, ((sumRangeTreeNat f d lo).getZ c.1 : ℂ) • T c =
      ∑ k : Fin (2 ^ d), g (lo + k.1) := by
  induction d generalizing lo with
  | zero =>
    simp only [sumRangeTreeNat]
    obtain ⟨hfull, hsum⟩ := hf lo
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
    obtain ⟨h1_full, h1_sum⟩ := ih lo
    obtain ⟨h2_full, h2_sum⟩ := ih (Nat.add lo (Nat.pow 2 d))
    refine ⟨NatPairTree.addTree_full 7 _ _ h1_full h2_full, ?_⟩
    have hadd : ∑ c : Fin N, (((sumRangeTreeNat f d lo).addTree
        (sumRangeTreeNat f d (Nat.add lo (Nat.pow 2 d)))).getZ c.1 : ℂ) • T c =
      (∑ c : Fin N, ((sumRangeTreeNat f d lo).getZ c.1 : ℂ) • T c) +
      (∑ c : Fin N, ((sumRangeTreeNat f d (Nat.add lo (Nat.pow 2 d))).getZ c.1 : ℂ) • T c) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [NatPairTree.getZ_addTree 7 _ _ h1_full h2_full c.1, Int.cast_add, add_smul]
    rw [hadd, h1_sum, h2_sum]
    symm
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

/-! ### 3. Pure-Nat Group Gram Matrix & SOS Specification -/

private def natVecCoeff {N : ℕ} (v : List (Fin N × ℕ)) (a : Fin N) : ℕ :=
  v.foldl (fun s (x, nx) => if Nat.beq x.1 a.1 then Nat.add s nx else s) 0

private lemma natVecCoeff_foldl_add {N : ℕ} (v : List (Fin N × ℕ)) (a : Fin N) (init : ℕ) :
    v.foldl (fun s (x, nx) => if Nat.beq x.1 a.1 then Nat.add s nx else s) init =
    init + natVecCoeff v a := by
  induction v generalizing init with
  | nil => simp [natVecCoeff]
  | cons p rest ih =>
    rcases p with ⟨x, nx⟩
    simp only [natVecCoeff, List.foldl_cons]
    rw [ih, ih (if Nat.beq x.1 a.1 then Nat.add 0 nx else 0)]
    have hadd : ∀ u v : ℕ, Nat.add u v = u + v := fun _ _ => rfl
    split_ifs <;> (try simp only [hadd]) <;> omega

private lemma natVecCoeff_cons {N : ℕ} (x : Fin N) (nx : ℕ) (rest : List (Fin N × ℕ)) (a : Fin N) :
    natVecCoeff ((x, nx) :: rest) a = (if x = a then nx else 0) + natVecCoeff rest a := by
  simp only [natVecCoeff, List.foldl_cons]
  rw [natVecCoeff_foldl_add]
  by_cases hxa : x = a
  · subst hxa
    have hbeq : Nat.beq x.1 x.1 = true := Nat.beq_eq.mpr rfl
    simp only [hbeq, ↓reduceIte]
    change 0 + nx + natVecCoeff rest x = nx + natVecCoeff rest x
    omega
  · have hne : x.1 ≠ a.1 := fun h => hxa (Fin.ext h)
    have hbeq : Nat.beq x.1 a.1 = false := by
      cases h : Nat.beq x.1 a.1 with
      | false => rfl
      | true => exact absurd (Nat.beq_eq.mp h) hne
    simp only [hxa, hbeq, Bool.false_eq_true, ↓reduceIte, zero_add]; rfl

private def natPairCoeff {N : ℕ} (vP vN : List (Fin N × ℕ)) (a : Fin N) : ℤ :=
  (natVecCoeff vP a : ℤ) - (natVecCoeff vN a : ℤ)

private def gramEntryNat {N : ℕ} (gTerms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ)))
    (a b : Fin N) : ℤ :=
  gTerms.foldl (fun s (w, vP, vN) => s + (w : ℤ) * natPairCoeff vP vN a * natPairCoeff vP vN b) 0

private lemma gramEntryNat_foldl_add {N : ℕ}
    (terms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) (a b : Fin N) (init : ℤ) :
    terms.foldl (fun s (w, vP, vN) => s + (w : ℤ) * natPairCoeff vP vN a * natPairCoeff vP vN b) init =
    init + gramEntryNat terms a b := by
  induction terms generalizing init with
  | nil => simp [gramEntryNat]
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    simp only [gramEntryNat, List.foldl_cons]
    rw [ih, ih (0 + (w : ℤ) * natPairCoeff vP vN a * natPairCoeff vP vN b)]
    ring

private lemma gramEntryNat_cons {N : ℕ} (w : ℕ) (vP vN : List (Fin N × ℕ))
    (rest : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) (a b : Fin N) :
    gramEntryNat ((w, vP, vN) :: rest) a b =
    (w : ℤ) * natPairCoeff vP vN a * natPairCoeff vP vN b + gramEntryNat rest a b := by
  conv_lhs => unfold gramEntryNat
  simp only [List.foldl_cons]
  rw [gramEntryNat_foldl_add]; ring

private lemma gramEntryNat_comm {N : ℕ}
    (terms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) (a b : Fin N) :
    gramEntryNat terms a b = gramEntryNat terms b a := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    simp only [gramEntryNat, List.foldl_cons]
    rw [gramEntryNat_foldl_add, gramEntryNat_foldl_add, ih]
    ring

private def gramRowNat {N : ℕ}
    (gTerms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) (a : Fin N) : NatPairTree :=
  gTerms.foldl (fun row (w, vP, vN) =>
    let vaP := natVecCoeff vP a
    let vaN := natVecCoeff vN a
    if Nat.beq vaP vaN then row
    else if Nat.ble vaN vaP then
      let wva := Nat.mul w (Nat.sub vaP vaN)
      let r1 := vP.foldl (fun r (b, nb) =>
        if Nat.ble a.1 b.1 then r.addPos b.1 (Nat.mul wva nb) else r) row
      vN.foldl (fun r (b, nb) =>
        if Nat.ble a.1 b.1 then r.addNeg b.1 (Nat.mul wva nb) else r) r1
    else
      let wva := Nat.mul w (Nat.sub vaN vaP)
      let r1 := vP.foldl (fun r (b, nb) =>
        if Nat.ble a.1 b.1 then r.addNeg b.1 (Nat.mul wva nb) else r) row
      vN.foldl (fun r (b, nb) =>
        if Nat.ble a.1 b.1 then r.addPos b.1 (Nat.mul wva nb) else r) r1) (NatPairTree.zero 7)

private lemma gramRowNat_spec {N : ℕ} (hN : N ≤ 128)
    (gTerms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) (a : Fin N) :
    (gramRowNat gTerms a).Full 7 ∧
    ∀ b : Fin N, a.1 ≤ b.1 → (gramRowNat gTerms a).getZ b.1 = gramEntryNat gTerms a b := by
  have hv_pos : ∀ (v : List (Fin N × ℕ)) (r : NatPairTree) (c : ℕ),
      r.Full 7 →
      (v.foldl (fun r (b, nb) =>
        if Nat.ble a.1 b.1 then r.addPos b.1 (Nat.mul c nb) else r) r).Full 7 ∧
      ∀ b : Fin N, a.1 ≤ b.1 →
        (v.foldl (fun r (b, nb) =>
          if Nat.ble a.1 b.1 then r.addPos b.1 (Nat.mul c nb) else r) r).getZ b.1 =
        r.getZ b.1 + (c : ℤ) * (natVecCoeff v b : ℤ) := by
    intro v r c hr
    induction v generalizing r with
    | nil => simp [natVecCoeff, hr]
    | cons p rest ih =>
      rcases p with ⟨x, nx⟩
      simp only [List.foldl_cons]
      let r' := if Nat.ble a.1 x.1 then r.addPos x.1 (Nat.mul c nx) else r
      have hr' : r'.Full 7 := by
        dsimp only [r']; split_ifs
        · exact NatPairTree.addPos_full 7 r x.1 (Nat.mul c nx) hr
        · exact hr
      obtain ⟨hfull, hget⟩ := ih r' hr'
      refine ⟨hfull, fun b hab => ?_⟩
      rw [hget b hab, natVecCoeff_cons]
      have hr'_get : r'.getZ b.1 = r.getZ b.1 + (c : ℤ) * ((if x = b then nx else 0 : ℕ) : ℤ) := by
        dsimp only [r']
        by_cases hax : Nat.ble a.1 x.1 = true
        · rw [if_pos hax, NatPairTree.getZ_addPos 7 r x.1 b.1 (Nat.mul c nx) hr (by omega) (by omega)]
          by_cases hxb : x = b
          · subst hxb; simp
          · have hne : b.1 ≠ x.1 := fun h => hxb (Fin.ext h.symm)
            simp [hxb, hne]
        · rw [if_neg hax]
          have hlt : ¬ a.1 ≤ x.1 := fun h => hax (Nat.ble_eq.mpr h)
          have hxb : x ≠ b := fun h => hlt (h ▸ hab)
          simp [hxb]
      rw [hr'_get]; push_cast; ring
  have hv_neg : ∀ (v : List (Fin N × ℕ)) (r : NatPairTree) (c : ℕ),
      r.Full 7 →
      (v.foldl (fun r (b, nb) =>
        if Nat.ble a.1 b.1 then r.addNeg b.1 (Nat.mul c nb) else r) r).Full 7 ∧
      ∀ b : Fin N, a.1 ≤ b.1 →
        (v.foldl (fun r (b, nb) =>
          if Nat.ble a.1 b.1 then r.addNeg b.1 (Nat.mul c nb) else r) r).getZ b.1 =
        r.getZ b.1 - (c : ℤ) * (natVecCoeff v b : ℤ) := by
    intro v r c hr
    induction v generalizing r with
    | nil => simp [natVecCoeff, hr]
    | cons p rest ih =>
      rcases p with ⟨x, nx⟩
      simp only [List.foldl_cons]
      let r' := if Nat.ble a.1 x.1 then r.addNeg x.1 (Nat.mul c nx) else r
      have hr' : r'.Full 7 := by
        dsimp only [r']; split_ifs
        · exact NatPairTree.addNeg_full 7 r x.1 (Nat.mul c nx) hr
        · exact hr
      obtain ⟨hfull, hget⟩ := ih r' hr'
      refine ⟨hfull, fun b hab => ?_⟩
      rw [hget b hab, natVecCoeff_cons]
      have hr'_get : r'.getZ b.1 = r.getZ b.1 - (c : ℤ) * ((if x = b then nx else 0 : ℕ) : ℤ) := by
        dsimp only [r']
        by_cases hax : Nat.ble a.1 x.1 = true
        · rw [if_pos hax, NatPairTree.getZ_addNeg 7 r x.1 b.1 (Nat.mul c nx) hr (by omega) (by omega)]
          by_cases hxb : x = b
          · subst hxb; simp
          · have hne : b.1 ≠ x.1 := fun h => hxb (Fin.ext h.symm)
            simp [hxb, hne]
        · rw [if_neg hax]
          have hlt : ¬ a.1 ≤ x.1 := fun h => hax (Nat.ble_eq.mpr h)
          have hxb : x ≠ b := fun h => hlt (h ▸ hab)
          simp [hxb]
      rw [hr'_get]; push_cast; ring
  have hfold : ∀ (terms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) (row : NatPairTree),
      row.Full 7 →
      (terms.foldl (fun row (w, vP, vN) =>
        let vaP := natVecCoeff vP a
        let vaN := natVecCoeff vN a
        if Nat.beq vaP vaN then row
        else if Nat.ble vaN vaP then
          let wva := Nat.mul w (Nat.sub vaP vaN)
          let r1 := vP.foldl (fun r (b, nb) =>
            if Nat.ble a.1 b.1 then r.addPos b.1 (Nat.mul wva nb) else r) row
          vN.foldl (fun r (b, nb) =>
            if Nat.ble a.1 b.1 then r.addNeg b.1 (Nat.mul wva nb) else r) r1
        else
          let wva := Nat.mul w (Nat.sub vaN vaP)
          let r1 := vP.foldl (fun r (b, nb) =>
            if Nat.ble a.1 b.1 then r.addNeg b.1 (Nat.mul wva nb) else r) row
          vN.foldl (fun r (b, nb) =>
            if Nat.ble a.1 b.1 then r.addPos b.1 (Nat.mul wva nb) else r) r1) row).Full 7 ∧
      ∀ b : Fin N, a.1 ≤ b.1 →
        (terms.foldl (fun row (w, vP, vN) =>
          let vaP := natVecCoeff vP a
          let vaN := natVecCoeff vN a
          if Nat.beq vaP vaN then row
          else if Nat.ble vaN vaP then
            let wva := Nat.mul w (Nat.sub vaP vaN)
            let r1 := vP.foldl (fun r (b, nb) =>
              if Nat.ble a.1 b.1 then r.addPos b.1 (Nat.mul wva nb) else r) row
            vN.foldl (fun r (b, nb) =>
              if Nat.ble a.1 b.1 then r.addNeg b.1 (Nat.mul wva nb) else r) r1
          else
            let wva := Nat.mul w (Nat.sub vaN vaP)
            let r1 := vP.foldl (fun r (b, nb) =>
              if Nat.ble a.1 b.1 then r.addNeg b.1 (Nat.mul wva nb) else r) row
            vN.foldl (fun r (b, nb) =>
              if Nat.ble a.1 b.1 then r.addPos b.1 (Nat.mul wva nb) else r) r1) row).getZ b.1 =
        row.getZ b.1 + gramEntryNat terms a b := by
    intro terms row hrow
    induction terms generalizing row with
    | nil => simp [gramEntryNat, hrow]
    | cons t rest ih =>
      rcases t with ⟨w, vP, vN⟩
      simp only [List.foldl_cons]
      simp_rw [gramEntryNat_cons]
      by_cases heq : Nat.beq (natVecCoeff vP a) (natVecCoeff vN a) = true
      · rw [if_pos heq]
        have heq' : natVecCoeff vP a = natVecCoeff vN a := Nat.beq_eq.mp heq
        obtain ⟨hfull, hget⟩ := ih row hrow
        refine ⟨hfull, fun b hab => ?_⟩
        rw [hget b hab]; simp only [natPairCoeff, heq']; ring
      · rw [if_neg heq]
        by_cases hle : Nat.ble (natVecCoeff vN a) (natVecCoeff vP a) = true
        · rw [if_pos hle]
          have hle' : natVecCoeff vN a ≤ natVecCoeff vP a := Nat.ble_eq.mp hle
          let wva := Nat.mul w (Nat.sub (natVecCoeff vP a) (natVecCoeff vN a))
          obtain ⟨hr1, hget1⟩ := hv_pos vP row wva hrow
          obtain ⟨hr2, hget2⟩ := hv_neg vN _ wva hr1
          obtain ⟨hfull, hget⟩ := ih _ hr2
          refine ⟨hfull, fun b hab => ?_⟩
          rw [hget b hab, hget2 b hab, hget1 b hab]
          have hwva : (wva : ℤ) = (w : ℤ) * natPairCoeff vP vN a := by
            simp only [wva, natPairCoeff]
            change ((w * (natVecCoeff vP a - natVecCoeff vN a) : ℕ) : ℤ) = _
            rw [Nat.cast_mul, Nat.cast_sub hle']
          rw [hwva]; simp only [natPairCoeff]; ring
        · rw [if_neg hle]
          have hlt' : natVecCoeff vP a ≤ natVecCoeff vN a := by
            have : ¬ natVecCoeff vN a ≤ natVecCoeff vP a := fun h => hle (Nat.ble_eq.mpr h)
            omega
          let wva := Nat.mul w (Nat.sub (natVecCoeff vN a) (natVecCoeff vP a))
          obtain ⟨hr1, hget1⟩ := hv_neg vP row wva hrow
          obtain ⟨hr2, hget2⟩ := hv_pos vN _ wva hr1
          obtain ⟨hfull, hget⟩ := ih _ hr2
          refine ⟨hfull, fun b hab => ?_⟩
          rw [hget b hab, hget2 b hab, hget1 b hab]
          have hwva : (wva : ℤ) = -((w : ℤ) * natPairCoeff vP vN a) := by
            simp only [wva, natPairCoeff]
            change ((w * (natVecCoeff vN a - natVecCoeff vP a) : ℕ) : ℤ) = _
            rw [Nat.cast_mul, Nat.cast_sub hlt']; ring
          rw [hwva]; simp only [natPairCoeff]; ring
  obtain ⟨hfull, hget⟩ := hfold gTerms (NatPairTree.zero 7) (NatPairTree.zero_full 7)
  refine ⟨hfull, fun b hab => ?_⟩
  dsimp only [gramRowNat]
  rw [hget b hab, NatPairTree.getZ_zero, zero_add]

/-- Pure-`Nat` multiplication row update using the Hermitian half-sum trick (`factor = 1` on
diagonal, `2` off-diagonal). Handles arbitrary signed `mulTable` entries with 100% GMP `Nat`. -/
private def addMulRowNat {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (a b : Fin N) (acc2 : NatPairTree) (gp gn : ℕ) : NatPairTree :=
  if Nat.beq gp gn then acc2
  else if Nat.ble gn gp then
    let d := Nat.sub gp gn
    let s := if Nat.beq a.1 b.1 then d else Nat.mul 2 d
    (mulTable (adj a) b).foldl (fun t (c, mc) =>
      match mc with
      | .ofNat 0 => t
      | .ofNat (m + 1) => t.addPos c.1 (Nat.mul s (Nat.add m 1))
      | .negSucc m => t.addNeg c.1 (Nat.mul s (Nat.add m 1))) acc2
  else
    let d := Nat.sub gn gp
    let s := if Nat.beq a.1 b.1 then d else Nat.mul 2 d
    (mulTable (adj a) b).foldl (fun t (c, mc) =>
      match mc with
      | .ofNat 0 => t
      | .ofNat (m + 1) => t.addNeg c.1 (Nat.mul s (Nat.add m 1))
      | .negSucc m => t.addPos c.1 (Nat.mul s (Nat.add m 1))) acc2

private def groupHasRow {N : ℕ}
    (gTerms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) (a : Fin N) : Bool :=
  gTerms.any fun (_, vP, vN) => !Nat.beq (natVecCoeff vP a) (natVecCoeff vN a)

private def gramSOSTreeNat {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (gTerms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) : NatPairTree :=
  sumRangeTreeNat (fun aIdx =>
    if ha : aIdx < N then
      let a : Fin N := ⟨aIdx, ha⟩
      if groupHasRow gTerms a then
        (gramRowNat gTerms a).foldLeaves (fun acc2 bIdx gp gn =>
          if hb : bIdx < N then
            if Nat.ble a.1 bIdx then
              addMulRowNat adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
            else acc2
          else acc2) 0 1 (NatPairTree.zero 7)
      else NatPairTree.zero 7
    else NatPairTree.zero 7) 7 0

private lemma gramSOSTreeNat_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : N ≤ 128)
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (gTerms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) :
    (gramSOSTreeNat adj mulTable gTerms).Full 7 ∧
    ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, (((gramSOSTreeNat adj mulTable gTerms).getZ c.1 +
          (gramSOSTreeNat adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℂ) • T c = (2 : ℂ) • P := by
  have hadd_pos : ∀ (t : NatPairTree) (c0 : Fin N) (val : ℕ),
      t.Full 7 →
      (t.addPos c0.1 val).Full 7 ∧
      ∑ c : Fin N, (((t.addPos c0.1 val).getZ c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.getZ c.1 : ℤ) : ℂ) • T c) + ((val : ℕ) : ℂ) • T c0 := by
    intro t c0 val ht
    refine ⟨NatPairTree.addPos_full 7 t c0.1 val ht, ?_⟩
    have hterm : ∀ c : Fin N,
        (((t.addPos c0.1 val).getZ c.1 : ℤ) : ℂ) • T c =
        ((t.getZ c.1 : ℤ) : ℂ) • T c + (if c = c0 then ((val : ℕ) : ℂ) • T c else 0) := by
      intro c
      rw [NatPairTree.getZ_addPos 7 t c0.1 c.1 val ht (by omega) (by omega)]
      by_cases hc : c = c0
      · subst hc; simp [add_smul]
      · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
        simp [hc, hne]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hadd_neg : ∀ (t : NatPairTree) (c0 : Fin N) (val : ℕ),
      t.Full 7 →
      (t.addNeg c0.1 val).Full 7 ∧
      ∑ c : Fin N, (((t.addNeg c0.1 val).getZ c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.getZ c.1 : ℤ) : ℂ) • T c) - ((val : ℕ) : ℂ) • T c0 := by
    intro t c0 val ht
    refine ⟨NatPairTree.addNeg_full 7 t c0.1 val ht, ?_⟩
    have hterm : ∀ c : Fin N,
        (((t.addNeg c0.1 val).getZ c.1 : ℤ) : ℂ) • T c =
        ((t.getZ c.1 : ℤ) : ℂ) • T c - (if c = c0 then ((val : ℕ) : ℂ) • T c else 0) := by
      intro c
      rw [NatPairTree.getZ_addNeg 7 t c0.1 c.1 val ht (by omega) (by omega)]
      by_cases hc : c = c0
      · subst hc; simp [sub_smul]
      · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
        simp [hc, hne]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']
  have hadd_pairs_pos : ∀ (t : NatPairTree) (pairs : List (Fin N × ℤ)) (s : ℕ),
      t.Full 7 →
      (pairs.foldl (fun t (c, mc) =>
        match mc with
        | .ofNat 0 => t
        | .ofNat (m + 1) => t.addPos c.1 (Nat.mul s (Nat.add m 1))
        | .negSucc m => t.addNeg c.1 (Nat.mul s (Nat.add m 1))) t).Full 7 ∧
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
  have hadd_pairs_neg : ∀ (t : NatPairTree) (pairs : List (Fin N × ℤ)) (s : ℕ),
      t.Full 7 →
      (pairs.foldl (fun t (c, mc) =>
        match mc with
        | .ofNat 0 => t
        | .ofNat (m + 1) => t.addNeg c.1 (Nat.mul s (Nat.add m 1))
        | .negSucc m => t.addPos c.1 (Nat.mul s (Nat.add m 1))) t).Full 7 ∧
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
  have haddMulRow : ∀ (a b : Fin N) (t : NatPairTree) (gp gn : ℕ),
      t.Full 7 →
      (addMulRowNat adj mulTable a b t gp gn).Full 7 ∧
      ∑ c : Fin N, (((addMulRowNat adj mulTable a b t gp gn).getZ c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.getZ c.1 : ℤ) : ℂ) • T c) +
          (if a.1 = b.1 then ((((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
           else ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)) := by
    intro a b t gp gn ht
    simp only [addMulRowNat]
    by_cases h0 : Nat.beq gp gn = true
    · rw [if_pos h0]
      have h0' : gp = gn := Nat.beq_eq.mp h0
      refine ⟨ht, ?_⟩
      subst h0'; split_ifs <;> simp
    · rw [if_neg h0]
      by_cases hle : Nat.ble gn gp = true
      · rw [if_pos hle]
        have hle' : gn ≤ gp := Nat.ble_eq.mp hle
        by_cases heq : Nat.beq a.1 b.1 = true
        · rw [if_pos heq, if_pos (Nat.beq_eq.mp heq)]
          obtain ⟨hf, hs⟩ := hadd_pairs_pos t (mulTable (adj a) b) (Nat.sub gp gn) ht
          refine ⟨hf, ?_⟩
          rw [hs]
          have hc : ((Nat.sub gp gn : ℕ) : ℂ) = ((((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) := by
            change ((gp - gn : ℕ) : ℂ) = _
            rw [Nat.cast_sub hle']; push_cast; rfl
          rw [hc]
        · rw [if_neg heq, if_neg (fun h => heq (Nat.beq_eq.mpr h))]
          obtain ⟨hf, hs⟩ := hadd_pairs_pos t (mulTable (adj a) b) (Nat.mul 2 (Nat.sub gp gn)) ht
          refine ⟨hf, ?_⟩
          rw [hs]
          have hc : ((Nat.mul 2 (Nat.sub gp gn) : ℕ) : ℂ) = ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) := by
            change ((2 * (gp - gn) : ℕ) : ℂ) = _
            rw [Nat.cast_mul, Nat.cast_sub hle']; push_cast; ring
          rw [hc]
      · rw [if_neg hle]
        have hle' : gp ≤ gn := by
          have : ¬ gn ≤ gp := fun h => hle (Nat.ble_eq.mpr h)
          omega
        by_cases heq : Nat.beq a.1 b.1 = true
        · rw [if_pos heq, if_pos (Nat.beq_eq.mp heq)]
          obtain ⟨hf, hs⟩ := hadd_pairs_neg t (mulTable (adj a) b) (Nat.sub gn gp) ht
          refine ⟨hf, ?_⟩
          rw [hs]
          have hc : -((Nat.sub gn gp : ℕ) : ℂ) = ((((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) := by
            change -((gn - gp : ℕ) : ℂ) = _
            rw [Nat.cast_sub hle']; push_cast; ring
          rw [hc]
        · rw [if_neg heq, if_neg (fun h => heq (Nat.beq_eq.mpr h))]
          obtain ⟨hf, hs⟩ := hadd_pairs_neg t (mulTable (adj a) b) (Nat.mul 2 (Nat.sub gn gp)) ht
          refine ⟨hf, ?_⟩
          rw [hs]
          have hc : -((Nat.mul 2 (Nat.sub gn gp) : ℕ) : ℂ) = ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) := by
            change -((2 * (gn - gp) : ℕ) : ℂ) = _
            rw [Nat.cast_mul, Nat.cast_sub hle']; push_cast; ring
          rw [hc]
  have hzero : ∑ c : Fin N, (((NatPairTree.zero 7).getZ c.1 : ℤ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _; simp [NatPairTree.getZ_zero]
  let rowMat : ℕ → Matrix ι ι ℂ := fun aIdx =>
    if ha : aIdx < N then
      let a : Fin N := ⟨aIdx, ha⟩
      ∑ b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then ((gramEntryNat gTerms a b : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
          else ((2 * gramEntryNat gTerms a b : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
        else 0)
    else 0
  have hrow_a : ∀ aIdx : ℕ,
      (if ha : aIdx < N then
        let a : Fin N := ⟨aIdx, ha⟩
        if groupHasRow gTerms a then
          (gramRowNat gTerms a).foldLeaves (fun acc2 bIdx gp gn =>
            if hb : bIdx < N then
              if Nat.ble a.1 bIdx then
                addMulRowNat adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
              else acc2
            else acc2) 0 1 (NatPairTree.zero 7)
        else NatPairTree.zero 7
       else NatPairTree.zero 7).Full 7 ∧
      ∑ c : Fin N, (((if ha : aIdx < N then
        let a : Fin N := ⟨aIdx, ha⟩
        if groupHasRow gTerms a then
          (gramRowNat gTerms a).foldLeaves (fun acc2 bIdx gp gn =>
            if hb : bIdx < N then
              if Nat.ble a.1 bIdx then
                addMulRowNat adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
              else acc2
            else acc2) 0 1 (NatPairTree.zero 7)
        else NatPairTree.zero 7
       else NatPairTree.zero 7).getZ c.1 : ℤ) : ℂ) • T c = rowMat aIdx := by
    intro aIdx
    by_cases ha : aIdx < N
    · simp only [dif_pos ha, rowMat]
      let a : Fin N := ⟨aIdx, ha⟩
      by_cases hhas : groupHasRow gTerms a = true
      · rw [if_pos hhas]
        have hrow_spec := gramRowNat_spec hN gTerms a
        let g : ℕ → ℕ → ℕ → Matrix ι ι ℂ := fun bIdx gp gn =>
          if hb : bIdx < N then
            if a.1 ≤ bIdx then
              if a.1 = bIdx then ((((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) ⟨bIdx, hb⟩)
              else ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) ⟨bIdx, hb⟩)
            else 0
          else 0
        have hleaf_step : ∀ (t' : NatPairTree) (bIdx gp gn : ℕ), t'.Full 7 →
            (if hb : bIdx < N then
              if Nat.ble a.1 bIdx then addMulRowNat adj mulTable a ⟨bIdx, hb⟩ t' gp gn else t'
             else t').Full 7 ∧
            ∑ c : Fin N, (((if hb : bIdx < N then
              if Nat.ble a.1 bIdx then addMulRowNat adj mulTable a ⟨bIdx, hb⟩ t' gp gn else t'
             else t').getZ c.1 : ℤ) : ℂ) • T c =
              (∑ c : Fin N, ((t'.getZ c.1 : ℤ) : ℂ) • T c) + g bIdx gp gn := by
          intro t' bIdx gp gn ht'
          by_cases hb : bIdx < N
          · rw [dif_pos hb]
            by_cases hab : Nat.ble a.1 bIdx = true
            · rw [if_pos hab]
              have hab' : a.1 ≤ bIdx := Nat.ble_eq.mp hab
              obtain ⟨h1, h2⟩ := haddMulRow a ⟨bIdx, hb⟩ t' gp gn ht'
              refine ⟨h1, ?_⟩
              rw [h2]
              simp only [g, dif_pos hb, if_pos hab']
            · rw [if_neg hab]
              have hnot : ¬ a.1 ≤ bIdx := fun h => hab (Nat.ble_eq.mpr h)
              exact ⟨ht', by simp only [g, dif_pos hb, if_neg hnot, add_zero]⟩
          · rw [dif_neg hb]
            exact ⟨ht', by simp only [g, dif_neg hb, add_zero]⟩
        obtain ⟨hfull, hsum⟩ := NatPairTree.foldLeaves_spec T 7 (gramRowNat gTerms a) hrow_spec.1
          _ g hleaf_step 0 1 (NatPairTree.zero 7) (NatPairTree.zero_full 7)
        refine ⟨hfull, ?_⟩
        rw [hsum, hzero, zero_add]
        rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 ^ 7) => k.1 < N)]
        · refine Finset.sum_bij (fun (k : Fin (2 ^ 7)) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin N))
            (fun _ _ => Finset.mem_univ _)
            (fun k1 _ k2 _ h => Fin.ext (congr_arg (Fin.val (n := N)) h))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
            (fun k hk => ?_)
          have hkN : k.1 < N := (Finset.mem_filter.mp hk).2
          simp only [zero_add, mul_one, g, dif_pos hkN]
          by_cases hab : a.1 ≤ k.1
          · rw [if_pos hab, if_pos hab]
            have hge := hrow_spec.2 ⟨k.1, hkN⟩ hab
            simp only [NatPairTree.getZ] at hge
            rw [hge]
          · rw [if_neg hab, if_neg hab]
        · intro k _ hne
          by_contra hnot
          exact hne (by simp only [zero_add, mul_one, g, dif_neg hnot])
      · rw [if_neg hhas]
        refine ⟨NatPairTree.zero_full 7, ?_⟩
        rw [hzero]
        symm
        apply Finset.sum_eq_zero
        intro b _
        have hzero_ge : gramEntryNat gTerms a b = 0 := by
          have hall : ∀ t ∈ gTerms, natVecCoeff t.2.1 a = natVecCoeff t.2.2 a := by
            intro t ht
            by_contra hne
            have htrue : groupHasRow gTerms a = true := by
              simp only [groupHasRow, List.any_eq_true]
              refine ⟨t, ht, ?_⟩
              rcases t with ⟨w, vP, vN⟩
              have hbeq : Nat.beq (natVecCoeff vP a) (natVecCoeff vN a) = false := by
                cases h : Nat.beq (natVecCoeff vP a) (natVecCoeff vN a) with
                | false => rfl
                | true => exact absurd (Nat.beq_eq.mp h) hne
              simp [hbeq]
            exact hhas htrue
          clear hhas
          induction gTerms with
          | nil => rfl
          | cons t rest ih =>
            rcases t with ⟨w, vP, vN⟩
            simp only [gramEntryNat, List.foldl_cons]
            rw [gramEntryNat_foldl_add]
            have h1 : natVecCoeff vP a = natVecCoeff vN a := hall (w, vP, vN) (List.mem_cons_self ..)
            have h2 := ih (fun t' ht' => hall t' (List.mem_cons_of_mem _ ht'))
            simp only [natPairCoeff, h1, h2]; ring
        rw [hzero_ge]; split_ifs <;> simp
    · simp only [dif_neg ha, rowMat]
      exact ⟨NatPairTree.zero_full 7, hzero⟩
  obtain ⟨hmain_full, hmain0⟩ := sumRangeTreeNat_spec T _ rowMat hrow_a 7 0
  let H : Matrix ι ι ℂ := ((intScale : ℚ) : ℂ) •
    ∑ c : Fin N, (((gramSOSTreeNat adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) • T c
  have hH_eq : H = ∑ a : Fin N, ∑ b : Fin N,
      (if a.1 ≤ b.1 then
        if a.1 = b.1 then ((gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
        else ((2 * gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
      else 0) := by
    have hmain :
        ∑ c : Fin N, (((gramSOSTreeNat adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) • T c =
        ∑ a : Fin N, ∑ b : Fin N,
          (if a.1 ≤ b.1 then
            if a.1 = b.1 then ((gramEntryNat gTerms a b : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
            else ((2 * gramEntryNat gTerms a b : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
          else 0) := by
      dsimp only [gramSOSTreeNat]
      rw [hmain0]
      simp only [zero_add]
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 ^ 7) => k.1 < N)]
      · refine Finset.sum_bij (fun (k : Fin (2 ^ 7)) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin N))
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
      ∑ c : Fin N, (((gramSOSTreeNat adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℂ) • T c := by
    dsimp only [H]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hstarQ : star ((intScale : ℚ) : ℂ) = ((intScale : ℚ) : ℂ) := by simp [Complex.star_def]
    rw [hstarQ]
    congr 1
    have hterm : ∀ c : Fin N,
        ((((gramSOSTreeNat adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) • T c)ᴴ =
        (((gramSOSTreeNat adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) • T (adj c) := by
      intro c
      rw [Matrix.conjTranspose_smul, hadj c]
      have hstarZ : star (((gramSOSTreeNat adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) =
          (((gramSOSTreeNat adj mulTable gTerms).getZ c.1 : ℤ) : ℂ) := by simp [Complex.star_def]
      rw [hstarZ]
    simp_rw [hterm]
    let e : Fin N ≃ Fin N := ⟨adj, adj, hadj_inv, hadj_inv⟩
    exact Fintype.sum_equiv e _ _ (fun c => by simp [e, hadj_inv c])
  have hH_add : H + Hᴴ = ((intScale : ℚ) : ℂ) •
      ∑ c : Fin N, (((gramSOSTreeNat adj mulTable gTerms).getZ c.1 +
        (gramSOSTreeNat adj mulTable gTerms).getZ (adj c).1 : ℤ) : ℂ) • T c := by
    rw [hH_conj]
    dsimp only [H]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Int.cast_add, add_smul]
  have hH_add_eq : H + Hᴴ = (2 : ℂ) •
      ∑ a : Fin N, ∑ b : Fin N, ((gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b) := by
    let F : Fin N → Fin N → Matrix ι ι ℂ := fun a b =>
      ((gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
    have hF_conj : ∀ a b : Fin N, (F a b)ᴴ = F b a := by
      intro a b
      dsimp only [F]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hadj b, ← hadj a,
        Matrix.conjTranspose_conjTranspose, gramEntryNat_comm gTerms a b]
      have hstarZ : star ((gramEntryNat gTerms b a : ℤ) : ℂ) =
          ((gramEntryNat gTerms b a : ℤ) : ℂ) := by simp [Complex.star_def]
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
          have h2 : ((2 * gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b) = (2 : ℂ) • F a b := by
            dsimp only [F]; rw [Int.cast_mul, Int.cast_ofNat, smul_smul]
          rw [h2, Matrix.conjTranspose_smul, hF_conj a b]
          have hstar2 : star (2 : ℂ) = (2 : ℂ) := by simp [Complex.star_def]
          rw [hstar2]
      · rw [if_neg hab, if_neg hab, Matrix.conjTranspose_zero]
    rw [hH_conj2, hH_eq, ← Finset.sum_add_distrib]
    have hsplitL : ∀ a b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then ((gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
          else ((2 * gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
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
          have h2 : ((2 * gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b) = (2 : ℂ) • F a b := by
            dsimp only [F]; rw [Int.cast_mul, Int.cast_ofNat, smul_smul]
          rw [h2, smul_add]
      · have heq : a.1 ≠ b.1 := by omega
        have hlt : ¬ a.1 < b.1 := by omega
        simp [hab, heq, hlt]
    have hinner_add : ∀ a : Fin N,
        (∑ b : Fin N,
          if a.1 ≤ b.1 then
            if a.1 = b.1 then ((gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
            else ((2 * gramEntryNat gTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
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
  have hgram_eq : ∀ terms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ)),
      ∑ a : Fin N, ∑ b : Fin N, ((gramEntryNat terms a b : ℤ) : ℂ) • (T (adj a) * T b) =
      terms.foldr (fun (w, vP, vN) acc =>
        let V := ∑ a : Fin N, ((natPairCoeff vP vN a : ℤ) : ℂ) • T a
        ((w : ℕ) : ℂ) • (Vᴴ * V) + acc) 0 := by
    intro terms
    induction terms with
    | nil => simp [gramEntryNat]
    | cons t rest ih =>
      rcases t with ⟨w, vP, vN⟩
      simp only [List.foldr_cons, gramEntryNat, List.foldl_cons]
      have hge : ∀ a b : Fin N,
          rest.foldl (fun s (w', vP', vN') =>
            s + (w' : ℤ) * natPairCoeff vP' vN' a * natPairCoeff vP' vN' b)
            (0 + (w : ℤ) * natPairCoeff vP vN a * natPairCoeff vP vN b) =
          (w : ℤ) * natPairCoeff vP vN a * natPairCoeff vP vN b + gramEntryNat rest a b := by
        intro a b; rw [gramEntryNat_foldl_add]; ring
      simp_rw [hge, Int.cast_add, add_smul, Finset.sum_add_distrib, ih]
      congr 1
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_smul, hadj a, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      have hstar : star ((natPairCoeff vP vN a : ℤ) : ℂ) = ((natPairCoeff vP vN a : ℤ) : ℂ) := by
        simp [Complex.star_def]
      rw [hstar]; push_cast; ring
  have hpsd : ∀ terms : List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ)),
      (terms.foldr (fun (w, vP, vN) acc =>
        let V := ∑ a : Fin N, ((natPairCoeff vP vN a : ℤ) : ℂ) • T a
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

/-! ### 4. Automatic GCD-Reduction & Support-Grouped Multi-Tree Accumulation -/

private def splitIntVec {N : ℕ} : List (Fin N × ℤ) → List (Fin N × ℕ) × List (Fin N × ℕ)
  | [] => ([], [])
  | (a, .ofNat 0) :: rest => splitIntVec rest
  | (a, .ofNat (k + 1)) :: rest =>
    let r := splitIntVec rest
    ((a, Nat.add k 1) :: r.1, r.2)
  | (a, .negSucc k) :: rest =>
    let r := splitIntVec rest
    (r.1, (a, Nat.add k 1) :: r.2)

private def natLcm (a b : ℕ) : ℕ :=
  if Nat.beq a 0 then 0
  else if Nat.beq b 0 then 0
  else Nat.mul (Nat.div a (Nat.gcd a b)) b

private def buildReducedGroup {N : ℕ} (commonDen : ℕ)
    (bucket : List (ℕ × ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) :
    List (ℕ × List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) :=
  if bucket.isEmpty then []
  else
    let Dg := bucket.foldl (fun acc (_, q, _, _) => natLcm acc q) 1
    let Mg := Nat.div commonDen Dg
    let gTerms := bucket.map fun (p, q, vP, vN) => (Nat.mul p (Nat.div Dg q), vP, vN)
    [(Mg, gTerms)]

/-- Automatically reduces each term's weight `w / commonDen` via GMP `Nat.gcd` and partitions
terms into 4 support-size buckets (`> 35`, `19..35`, `9..18`, `≤ 8`) so the dominant dense
bucket runs with a tiny local denominator (e.g., 24 digits instead of 264 digits).
Treated as an untrusted witness by `groupsSOSTreeNat_spec` — zero `Nat.gcd`/`Nat.lcm` proofs needed. -/
private def groupReduceTerms {N : ℕ} (commonDen : ℕ)
    (scaledTerms : List (ℕ × List (Fin N × ℤ))) :
    List (ℕ × List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) :=
  let rec go
      (b0 b1 b2 b3 : List (ℕ × ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))) :
      List (ℕ × List (Fin N × ℤ)) →
      List (ℕ × List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ)))
    | [] =>
      buildReducedGroup commonDen b0 ++
      buildReducedGroup commonDen b1 ++
      buildReducedGroup commonDen b2 ++
      buildReducedGroup commonDen b3
    | (w, v) :: rest =>
      if Nat.beq w 0 then go b0 b1 b2 b3 rest
      else
        let (vP, vN) := splitIntVec v
        let len := Nat.add vP.length vN.length
        if Nat.beq len 0 then go b0 b1 b2 b3 rest
        else
          let g := Nat.gcd w commonDen
          let p := Nat.div w g
          let q := Nat.div commonDen g
          if Nat.ble 36 len then go ((p, q, vP, vN) :: b0) b1 b2 b3 rest
          else if Nat.ble 19 len then go b0 ((p, q, vP, vN) :: b1) b2 b3 rest
          else if Nat.ble 9 len then go b0 b1 ((p, q, vP, vN) :: b2) b3 rest
          else go b0 b1 b2 ((p, q, vP, vN) :: b3) rest
  go [] [] [] [] scaledTerms

private def groupsSOSTreeNat {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (groups : List (ℕ × List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ)))) : NatPairTree :=
  groups.foldl (fun acc (M, gTerms) =>
    acc.addScaledTree M (gramSOSTreeNat adj mulTable gTerms)) (NatPairTree.zero 7)

private lemma groupsSOSTreeNat_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : N ≤ 128)
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (groups : List (ℕ × List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ)))) :
    (groupsSOSTreeNat adj mulTable groups).Full 7 ∧
    ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, (((groupsSOSTreeNat adj mulTable groups).getZ c.1 +
          (groupsSOSTreeNat adj mulTable groups).getZ (adj c).1 : ℤ) : ℂ) • T c = (2 : ℂ) • P := by
  have hfold : ∀ (gs : List (ℕ × List (ℕ × List (Fin N × ℕ) × List (Fin N × ℕ))))
      (acc : NatPairTree), acc.Full 7 →
      (gs.foldl (fun acc (M, gTerms) =>
        acc.addScaledTree M (gramSOSTreeNat adj mulTable gTerms)) acc).Full 7 ∧
      ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧
        ((intScale : ℚ) : ℂ) •
          ∑ c : Fin N, (((gs.foldl (fun acc (M, gTerms) =>
            acc.addScaledTree M (gramSOSTreeNat adj mulTable gTerms)) acc).getZ c.1 +
            (gs.foldl (fun acc (M, gTerms) =>
              acc.addScaledTree M (gramSOSTreeNat adj mulTable gTerms)) acc).getZ (adj c).1 : ℤ) : ℂ) • T c =
          ((intScale : ℚ) : ℂ) •
            ∑ c : Fin N, ((acc.getZ c.1 + acc.getZ (adj c).1 : ℤ) : ℂ) • T c + (2 : ℂ) • P := by
    intro gs acc hacc
    induction gs generalizing acc with
    | nil => exact ⟨hacc, 0, Matrix.PosSemidef.zero, by simp⟩
    | cons g rest ih =>
      rcases g with ⟨M, gTerms⟩
      simp only [List.foldl_cons]
      obtain ⟨hg_full, Pg, hPg_psd, hPg_eq⟩ :=
        gramSOSTreeNat_spec hN T adj hadj_inv intScale mulTable hadj hmul gTerms
      let acc' := acc.addScaledTree M (gramSOSTreeNat adj mulTable gTerms)
      have hacc' : acc'.Full 7 := NatPairTree.addScaledTree_full 7 M acc _ hacc hg_full
      obtain ⟨hfull, Prest, hPrest_psd, hPrest_eq⟩ := ih acc' hacc'
      have hMc : (0 : ℂ) ≤ ((M : ℕ) : ℂ) := by
        rw [Complex.le_def]; exact ⟨by exact_mod_cast Nat.zero_le M, by simp⟩
      refine ⟨hfull, ((M : ℕ) : ℂ) • Pg + Prest, (hPg_psd.smul hMc).add hPrest_psd, ?_⟩
      rw [hPrest_eq]
      have hstep : ((intScale : ℚ) : ℂ) •
          ∑ c : Fin N, ((acc'.getZ c.1 + acc'.getZ (adj c).1 : ℤ) : ℂ) • T c =
          ((intScale : ℚ) : ℂ) •
            ∑ c : Fin N, ((acc.getZ c.1 + acc.getZ (adj c).1 : ℤ) : ℂ) • T c +
          (2 : ℂ) • (((M : ℕ) : ℂ) • Pg) := by
        have hM_eq : (2 : ℂ) • (((M : ℕ) : ℂ) • Pg) = ((M : ℕ) : ℂ) • ((2 : ℂ) • Pg) := by
          rw [smul_smul, smul_smul, mul_comm]
        rw [hM_eq, ← hPg_eq, smul_smul, mul_comm ((M : ℕ) : ℂ), ← smul_smul, ← smul_add]
        congr 1
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [acc']
        rw [NatPairTree.getZ_addScaledTree 7 M acc _ hacc hg_full c.1,
            NatPairTree.getZ_addScaledTree 7 M acc _ hacc hg_full (adj c).1,
            smul_smul, ← add_smul]
        congr 1; push_cast; ring
      rw [hstep, smul_add, add_assoc]
  obtain ⟨hfull, P, hP_psd, hP_eq⟩ := hfold groups (NatPairTree.zero 7) (NatPairTree.zero_full 7)
  refine ⟨hfull, P, hP_psd, ?_⟩
  have hzero : ∑ c : Fin N, (((NatPairTree.zero 7).getZ c.1 +
      (NatPairTree.zero 7).getZ (adj c).1 : ℤ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _; simp [NatPairTree.getZ_zero]
  dsimp only [groupsSOSTreeNat]
  rw [hP_eq, hzero, smul_zero, zero_add]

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

/-- Evaluates `groupsSOSTreeNat` ONCE (by pattern-matching on `NatPairTree`) and checks the
symmetrized leaves in pure GMP `Nat`. -/
private def checkSymTreeNat {N : ℕ} (adj : Fin N → Fin N) (ds2 : ℕ)
    (targetND : Fin N → ℤ × ℕ) : NatPairTree → Bool
  | .leaf p n =>
    if hc : 0 < N then
      checkLeafNat (Nat.add p p) (Nat.add n n) ds2 (targetND ⟨0, hc⟩)
    else true
  | .node l r =>
    let tree := NatPairTree.node l r
    tree.allLeaves (fun c p1 n1 =>
      if hc : c < N then
        let pn2 := tree.getPN (adj ⟨c, hc⟩).1
        checkLeafNat (Nat.add p1 pn2.1) (Nat.add n1 pn2.2) ds2 (targetND ⟨c, hc⟩)
      else true) 0 1

/-- Single-pass pure-`Nat` GMP SOS certificate checker using automatic GCD-reduction,
support-size grouping, Gram-matrix collapse, Hermitian half-sum, and strict `NatPairTree`
accumulation for `N ≤ 128`. -/
def checkScaledIntSOS {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (commonDen scaleDen : ℕ)
    (scaledTerms : List (ℕ × List (Fin N × ℤ)))
    (targetND : Fin N → ℤ × ℕ) : Bool :=
  if Nat.ble N 128 then
    if Nat.beq commonDen 0 then false
    else
      let ds2 : ℕ := Nat.mul 2 (Nat.mul commonDen scaleDen)
      let groups := groupReduceTerms commonDen scaledTerms
      checkSymTreeNat adj ds2 targetND (groupsSOSTreeNat adj mulTable groups)
  else false

/-- **Pure-Nat GMP Gram-Collapsed SOS Positivity Theorem**:
Eliminates all `Int` and `ℚ` arithmetic, big-integer `Nat.pow`, and deep kernel recursion
from the SOS kernel check while preserving the exact public interface. -/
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
  by_cases hN : Nat.ble N 128 = true
  · have hN_le : N ≤ 128 := Nat.ble_eq.mp hN
    have hD0 : Nat.beq commonDen 0 = false := by
      cases h : Nat.beq commonDen 0 with
      | false => rfl
      | true => have := Nat.beq_eq.mp h; omega
    let groups := groupReduceTerms commonDen scaledTerms
    obtain ⟨hfull, P, hP, hsum⟩ :=
      groupsSOSTreeNat_spec hN_le T adj hadj_inv intScale mulTable hadj hmul groups
    have hmatch' : ∀ c : Fin N,
        ((groupsSOSTreeNat adj mulTable groups).getZ c.1 +
          (groupsSOSTreeNat adj mulTable groups).getZ (adj c).1) * ((targetND c).2 : ℤ) =
        (targetND c).1 * ((2 * commonDen * scaleDen : ℕ) : ℤ) := by
      intro c
      unfold checkScaledIntSOS at hmatch
      rw [if_pos hN, hD0] at hmatch
      simp only [Bool.false_eq_true, ↓reduceIte] at hmatch
      cases ht : groupsSOSTreeNat adj mulTable groups with
      | leaf p n =>
        rw [ht] at hfull
        exact absurd hfull id
      | node l r =>
        rw [ht] at hmatch hfull
        simp only [checkSymTreeNat] at hmatch
        have hleaf := NatPairTree.allLeaves_eq_true 7 (NatPairTree.node l r) hfull _ 0 1 hmatch c.1 (by omega)
        simp only [zero_add, mul_one, dif_pos c.2, Fin.eta, NatPairTree.getPN_eq] at hleaf
        have heq := checkLeafNat_eq _ _ _ _ _ _ hleaf
        have hds : Nat.mul 2 (Nat.mul commonDen scaleDen) = 2 * commonDen * scaleDen := by
          change 2 * (commonDen * scaleDen) = 2 * commonDen * scaleDen; ring
        rw [hds] at heq
        simpa only [NatPairTree.getZ] using heq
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
          (((groupsSOSTreeNat adj mulTable groups).getZ c.1 +
            (groupsSOSTreeNat adj mulTable groups).getZ (adj c).1 : ℤ) : ℚ) := by
        have hden : ((targetND c).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hden_pos c).ne'
        have hDS : ((2 * commonDen * scaleDen : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hD.ne') hS.ne')
        have hm : (((groupsSOSTreeNat adj mulTable groups).getZ c.1 +
              (groupsSOSTreeNat adj mulTable groups).getZ (adj c).1 : ℤ) : ℚ) * ((targetND c).2 : ℚ) =
            ((targetND c).1 : ℚ) * ((2 * commonDen * scaleDen : ℕ) : ℚ) := by
          exact_mod_cast hmatch' c
        rw [htarget c]
        field_simp
        linarith [hm]
      have hc : ((target c : ℚ) : ℂ) =
          (inv2D * ((intScale : ℚ) : ℂ)) *
          (((groupsSOSTreeNat adj mulTable groups).getZ c.1 +
            (groupsSOSTreeNat adj mulTable groups).getZ (adj c).1 : ℤ) : ℂ) := by
        simp only [inv2D, hScale]
        rw [hq]
        push_cast; ring
      exact hc
    rw [heq]
    exact hP.smul hinvD_nn
  · unfold checkScaledIntSOS at hmatch
    rw [if_neg hN] at hmatch
    exact absurd hmatch Bool.false_ne_true

end SymPower

end Entanglement
