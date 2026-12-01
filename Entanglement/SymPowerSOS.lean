/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerChannel

/-!
# Fast Integer-Factored SOS Positivity & Affine Annihilation Engine

Provides:
1. `haff_of_mul_swap01Perm`: reduces the Section 3 affine annihilation condition
   `∑ b, M (a, i) (b, j) * maxEntVec (d^k) b = 0` directly to the algebraic identity
   `M * symOp k d 1 (swap01Perm k) = 0`.
2. `linComb_posSemidef_of_intSOS`: fast integer-accumulated SOS positivity theorem
   that keeps all inner quadratic multiplications in pure GMP `ℤ` and performs only
   `O(N · #terms)` rational additions at the end.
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

/-! ### 2. Fast Pure-Integer Gram-Collapsed SOS Positivity Engine -/

/-- Sum of `List (Fin N × ℤ)` against basis matrices `T`. -/
def intLinComb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (v : List (Fin N × ℤ)) : Matrix ι ι ℂ :=
  v.foldr (fun (a, na) acc => ((na : ℤ) : ℂ) • T a + acc) 0

/-- Balanced binary tree of `ℤ` for O(log N) kernel updates (depth 7 covers `N ≤ 128`). -/
private inductive IntTree
  | leaf (v : ℤ)
  | node (l r : IntTree)

private def IntTree.zero : ℕ → IntTree
  | 0 => .leaf 0
  | d + 1 =>
    let t := IntTree.zero d
    .node t t

private def IntTree.get : IntTree → ℕ → ℤ
  | .leaf v, _ => v
  | .node l r, idx => if idx % 2 == 0 then l.get (idx / 2) else r.get (idx / 2)

private def IntTree.mkNodeL (r : IntTree) : IntTree → IntTree
  | .leaf v => .node (.leaf v) r
  | .node ll lr => .node (.node ll lr) r

private def IntTree.mkNodeR (l : IntTree) : IntTree → IntTree
  | .leaf v => .node l (.leaf v)
  | .node rl rr => .node l (.node rl rr)

private lemma IntTree.mkNodeL_eq (r l : IntTree) : IntTree.mkNodeL r l = .node l r := by
  cases l <;> rfl

private lemma IntTree.mkNodeR_eq (l r : IntTree) : IntTree.mkNodeR l r = .node l r := by
  cases r <;> rfl

private def IntTree.mkNodeBoth : IntTree → IntTree → IntTree
  | .leaf v1, .leaf v2 => .node (.leaf v1) (.leaf v2)
  | .leaf v1, .node rl rr => .node (.leaf v1) (.node rl rr)
  | .node ll lr, .leaf v2 => .node (.node ll lr) (.leaf v2)
  | .node ll lr, .node rl rr => .node (.node ll lr) (.node rl rr)

private lemma IntTree.mkNodeBoth_eq (l r : IntTree) : IntTree.mkNodeBoth l r = .node l r := by
  cases l <;> cases r <;> rfl

private def IntTree.mkLeaf : ℤ → IntTree
  | .ofNat 0 => .leaf (.ofNat 0)
  | .ofNat (k + 1) => .leaf (.ofNat (k + 1))
  | .negSucc 0 => .leaf (.negSucc 0)
  | .negSucc (k + 1) => .leaf (.negSucc (k + 1))

private lemma IntTree.mkLeaf_eq (x : ℤ) : IntTree.mkLeaf x = .leaf x := by
  cases x with
  | ofNat n => cases n <;> rfl
  | negSucc n => cases n <;> rfl

private def IntTree.addAt : IntTree → ℕ → ℤ → IntTree
  | .leaf v, _, x => IntTree.mkLeaf (v + x)
  | .node l r, idx, x =>
    if idx % 2 == 0 then IntTree.mkNodeL r (l.addAt (idx / 2) x)
    else IntTree.mkNodeR l (r.addAt (idx / 2) x)

/-- Pointwise addition of two full `IntTree`s (strict at leaves and internal nodes). -/
private def IntTree.addTree : IntTree → IntTree → IntTree
  | .leaf v1, .leaf v2 => IntTree.mkLeaf (v1 + v2)
  | .node l1 r1, .node l2 r2 =>
    IntTree.mkNodeBoth (IntTree.addTree l1 l2) (IntTree.addTree r1 r2)
  | t1, _ => t1

/-- Single-pass structural traversal checking a predicate on every leaf (prevents kernel zeta re-evaluation). -/
private def IntTree.allLeaves (p : ℕ → ℤ → Bool) : IntTree → ℕ → ℕ → Bool
  | .leaf v, base, _ => p base v
  | .node l r, base, stride =>
    l.allLeaves p base (2 * stride) && r.allLeaves p (base + stride) (2 * stride)

/-- Single-pass structural fold over all leaves (prevents kernel zeta re-evaluation). -/
private def IntTree.foldLeaves {α : Type*} (f : α → ℕ → ℤ → α) : IntTree → ℕ → ℕ → α → α
  | .leaf v, base, _, acc => f acc base v
  | .node l r, base, stride, acc =>
    r.foldLeaves f (base + stride) (2 * stride) (l.foldLeaves f base (2 * stride) acc)

/-- Divide-and-conquer leaf fold: merges via `addTree` at top `sd` levels and folds sequentially below,
bounding kernel recursion depth to O(250) with only O(2^sd) tree merges. -/
private def IntTree.foldLeavesSplit (f : IntTree → ℕ → ℤ → IntTree) :
    ℕ → IntTree → ℕ → ℕ → IntTree
  | 0, t, base, stride => t.foldLeaves f base stride (IntTree.zero 7)
  | sd + 1, .node l r, base, stride =>
    IntTree.addTree
      (l.foldLeavesSplit f sd base (2 * stride))
      (r.foldLeavesSplit f sd (base + stride) (2 * stride))
  | _ + 1, .leaf v, base, _ => f (IntTree.zero 7) base v

/-- Binary-tree reduction over `2 ^ d` indices `base, base + 1, ..., base + 2^d - 1`. -/
private def sumRangeTree (f : ℕ → IntTree) : ℕ → ℕ → IntTree
  | 0, base => f base
  | d + 1, base =>
    IntTree.addTree (sumRangeTree f d base) (sumRangeTree f d (base + 2 ^ d))

private def IntTree.Full : ℕ → IntTree → Prop
  | 0, .leaf _ => True
  | d + 1, .node l r => l.Full d ∧ r.Full d
  | _, _ => False

private lemma IntTree.zero_full (d : ℕ) : (IntTree.zero d).Full d := by
  induction d with
  | zero => trivial
  | succ d ih => exact ⟨ih, ih⟩

private lemma IntTree.get_zero (d idx : ℕ) : (IntTree.zero d).get idx = 0 := by
  induction d generalizing idx with
  | zero => rfl
  | succ d ih =>
    simp only [IntTree.zero, IntTree.get]
    split_ifs <;> exact ih _

private lemma IntTree.addAt_full (d : ℕ) (t : IntTree) (idx : ℕ) (x : ℤ) (ht : t.Full d) :
    (t.addAt idx x).Full d := by
  induction d generalizing t idx with
  | zero =>
    cases t with
    | leaf v => simp only [IntTree.addAt, IntTree.mkLeaf_eq]; trivial
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ => exact absurd ht id
    | node l r =>
      simp only [IntTree.addAt, IntTree.mkNodeL_eq, IntTree.mkNodeR_eq]
      split_ifs
      · exact ⟨ih l (idx / 2) ht.1, ht.2⟩
      · exact ⟨ht.1, ih r (idx / 2) ht.2⟩

private lemma IntTree.get_addAt (d : ℕ) (t : IntTree) (idx k : ℕ) (x : ℤ)
    (ht : t.Full d) (hi : idx < 2 ^ d) (hk : k < 2 ^ d) :
    (t.addAt idx x).get k = t.get k + if k = idx then x else 0 := by
  induction d generalizing t idx k with
  | zero =>
    cases t with
    | leaf v =>
      have hki : k = idx := by omega
      simp only [IntTree.addAt, IntTree.mkLeaf_eq, IntTree.get, hki, ↓reduceIte]
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ => exact absurd ht id
    | node l r =>
      have hi' : idx / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
      have hk' : k / 2 < 2 ^ d := by rw [pow_succ] at hk; omega
      simp only [IntTree.addAt, IntTree.mkNodeL_eq, IntTree.mkNodeR_eq]
      by_cases h1 : (idx % 2 == 0) = true
      · rw [if_pos h1]
        simp only [IntTree.get]
        by_cases h2 : (k % 2 == 0) = true
        · rw [if_pos h2, if_pos h2, ih l (idx / 2) (k / 2) ht.1 hi' hk']
          have hiff : (k / 2 = idx / 2) ↔ (k = idx) := by
            simp only [beq_iff_eq] at h1 h2; omega
          by_cases hki : k = idx
          · simp [hki, hiff.mpr hki]
          · simp [hki, mt hiff.mp hki]
        · rw [if_neg h2, if_neg h2]
          have hne : k ≠ idx := by simp only [beq_iff_eq] at h1 h2; omega
          simp [hne]
      · rw [if_neg h1]
        simp only [IntTree.get]
        by_cases h2 : (k % 2 == 0) = true
        · rw [if_pos h2, if_pos h2]
          have hne : k ≠ idx := by simp only [beq_iff_eq] at h1 h2; omega
          simp [hne]
        · rw [if_neg h2, if_neg h2, ih r (idx / 2) (k / 2) ht.2 hi' hk']
          have hiff : (k / 2 = idx / 2) ↔ (k = idx) := by
            simp only [beq_iff_eq] at h1 h2; omega
          by_cases hki : k = idx
          · simp [hki, hiff.mpr hki]
          · simp [hki, mt hiff.mp hki]

private lemma IntTree.addTree_full (d : ℕ) (t1 t2 : IntTree) (h1 : t1.Full d) (h2 : t2.Full d) :
    (t1.addTree t2).Full d := by
  induction d generalizing t1 t2 with
  | zero =>
    cases t1 with
    | leaf v1 =>
      cases t2 with
      | leaf v2 => simp only [IntTree.addTree, IntTree.mkLeaf_eq]; trivial
      | node _ _ => exact absurd h2 id
    | node _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ => exact absurd h1 id
    | node l1 r1 =>
      cases t2 with
      | leaf _ => exact absurd h2 id
      | node l2 r2 =>
        simp only [IntTree.addTree, IntTree.mkNodeBoth_eq]
        exact ⟨ih l1 l2 h1.1 h2.1, ih r1 r2 h1.2 h2.2⟩

private lemma IntTree.get_addTree (d : ℕ) (t1 t2 : IntTree) (h1 : t1.Full d) (h2 : t2.Full d) (k : ℕ) :
    (t1.addTree t2).get k = t1.get k + t2.get k := by
  induction d generalizing t1 t2 k with
  | zero =>
    cases t1 with
    | leaf v1 =>
      cases t2 with
      | leaf v2 =>
        simp only [IntTree.addTree, IntTree.mkLeaf_eq, IntTree.get]
      | node _ _ => exact absurd h2 id
    | node _ _ => exact absurd h1 id
  | succ d ih =>
    cases t1 with
    | leaf _ => exact absurd h1 id
    | node l1 r1 =>
      cases t2 with
      | leaf _ => exact absurd h2 id
      | node l2 r2 =>
        simp only [IntTree.addTree, IntTree.mkNodeBoth_eq, IntTree.get]
        split_ifs
        · exact ih l1 l2 h1.1 h2.1 (k / 2)
        · exact ih r1 r2 h1.2 h2.2 (k / 2)

private lemma IntTree.allLeaves_eq_true (d : ℕ) (t : IntTree) (ht : t.Full d)
    (p : ℕ → ℤ → Bool) (base stride : ℕ)
    (h : t.allLeaves p base stride = true) :
    ∀ k < 2 ^ d, p (base + stride * k) (t.get k) = true := by
  induction d generalizing t base stride with
  | zero =>
    cases t with
    | leaf v =>
      intro k hk
      have hk0 : k = 0 := by omega
      subst hk0
      simpa [IntTree.allLeaves, IntTree.get] using h
    | node _ _ => exact absurd ht id
  | succ d ih =>
    cases t with
    | leaf _ => exact absurd ht id
    | node l r =>
      simp only [IntTree.allLeaves, Bool.and_eq_true] at h
      intro k hk
      have hk2 : k / 2 < 2 ^ d := by rw [pow_succ] at hk; omega
      simp only [IntTree.get]
      by_cases hev : (k % 2 == 0) = true
      · rw [if_pos hev]
        have hk_eq : k = 2 * (k / 2) := by simp only [beq_iff_eq] at hev; omega
        have hidx : base + stride * k = base + 2 * stride * (k / 2) := by
          conv_lhs => rw [hk_eq]
          ring
        rw [hidx]
        exact ih l ht.1 base (2 * stride) h.1 (k / 2) hk2
      · rw [if_neg hev]
        have hne : k % 2 ≠ 0 := fun h => hev (beq_iff_eq.mpr h)
        have hk_eq : k = 2 * (k / 2) + 1 := by omega
        have hidx : base + stride * k = base + stride + 2 * stride * (k / 2) := by
          conv_lhs => rw [hk_eq]
          ring
        rw [hidx]
        exact ih r ht.2 (base + stride) (2 * stride) h.2 (k / 2) hk2

private lemma IntTree.sum_node_leaves {M : Type*} [AddCommMonoid M]
    (d base stride : ℕ) (l r : IntTree) (g : ℕ → ℤ → M) :
    ∑ k : Fin (2 ^ (d + 1)), g (base + stride * k.1) ((IntTree.node l r).get k.1) =
    (∑ k : Fin (2 ^ d), g (base + 2 * stride * k.1) (l.get k.1)) +
    (∑ k : Fin (2 ^ d), g (base + stride + 2 * stride * k.1) (r.get k.1)) := by
  let e : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
    { toFun := Sum.elim
        (fun k => ⟨2 * k.1, by rw [pow_succ]; omega⟩)
        (fun k => ⟨2 * k.1 + 1, by rw [pow_succ]; omega⟩)
      invFun := fun m =>
        if m.1 % 2 = 0 then Sum.inl ⟨m.1 / 2, by rw [pow_succ] at m; omega⟩
        else Sum.inr ⟨m.1 / 2, by rw [pow_succ] at m; omega⟩
      left_inv := fun x => by
        cases x with
        | inl k =>
          simp only [Sum.elim_inl, Nat.mul_mod_right, ↓reduceIte,
            show 2 * k.1 / 2 = k.1 by omega, Fin.eta]
        | inr k =>
          have hodd : (2 * k.1 + 1) % 2 ≠ 0 := by omega
          simp only [Sum.elim_inr, hodd, ↓reduceIte,
            show (2 * k.1 + 1) / 2 = k.1 by omega, Fin.eta]
      right_inv := fun m => by
        by_cases hm : m.1 % 2 = 0
        · simp only [hm, ↓reduceIte, Sum.elim_inl]; apply Fin.ext; dsimp only; omega
        · simp only [hm, ↓reduceIte, Sum.elim_inr]; apply Fin.ext; dsimp only; omega }
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hev : ((2 * k.1) % 2 == 0) = true := by simp [beq_iff_eq]
    have hdiv : 2 * k.1 / 2 = k.1 := by omega
    have hidx : base + stride * (2 * k.1) = base + 2 * stride * k.1 := by ring
    simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, IntTree.get, hev, ↓reduceIte, hdiv, hidx]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hodd : ((2 * k.1 + 1) % 2 == 0) = false := by simp [beq_eq_false_iff_ne]
    have hdiv : (2 * k.1 + 1) / 2 = k.1 := by omega
    have hidx : base + stride * (2 * k.1 + 1) = base + stride + 2 * stride * k.1 := by ring
    simp only [e, Equiv.coe_fn_mk, Sum.elim_inr, IntTree.get, hodd, Bool.false_eq_true,
      ↓reduceIte, hdiv, hidx]

private lemma IntTree.foldLeaves_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (d : ℕ) (row : IntTree) (hrow : row.Full d)
    (step : IntTree → ℕ → ℤ → IntTree) (g : ℕ → ℤ → Matrix ι ι ℂ)
    (hstep : ∀ (t : IntTree) (idx : ℕ) (v : ℤ), t.Full 7 →
      (step t idx v).Full 7 ∧
      ∑ c : Fin N, (((step t idx v).get c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.get c.1 : ℤ) : ℂ) • T c) + g idx v)
    (base stride : ℕ) (t : IntTree) (ht : t.Full 7) :
    (row.foldLeaves step base stride t).Full 7 ∧
    ∑ c : Fin N, (((row.foldLeaves step base stride t).get c.1 : ℤ) : ℂ) • T c =
      (∑ c : Fin N, ((t.get c.1 : ℤ) : ℂ) • T c) +
        ∑ k : Fin (2 ^ d), g (base + stride * k.1) (row.get k.1) := by
  induction d generalizing row base stride t with
  | zero =>
    cases row with
    | leaf v =>
      obtain ⟨hf, hs⟩ := hstep t base v ht
      refine ⟨hf, ?_⟩
      simp only [IntTree.foldLeaves, Nat.pow_zero, Fin.sum_univ_one, Fin.val_zero, mul_zero,
        add_zero, IntTree.get]
      exact hs
    | node _ _ => exact absurd hrow id
  | succ d ih =>
    cases row with
    | leaf _ => exact absurd hrow id
    | node l r =>
      simp only [IntTree.foldLeaves]
      obtain ⟨ht1, hs1⟩ := ih l hrow.1 base (2 * stride) t ht
      obtain ⟨ht2, hs2⟩ := ih r hrow.2 (base + stride) (2 * stride) _ ht1
      refine ⟨ht2, ?_⟩
      rw [hs2, hs1, add_assoc, IntTree.sum_node_leaves]

private lemma IntTree.foldLeavesSplit_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (sd d : ℕ) (row : IntTree) (hrow : row.Full d)
    (step : IntTree → ℕ → ℤ → IntTree) (g : ℕ → ℤ → Matrix ι ι ℂ)
    (hstep : ∀ (t : IntTree) (idx : ℕ) (v : ℤ), t.Full 7 →
      (step t idx v).Full 7 ∧
      ∑ c : Fin N, (((step t idx v).get c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.get c.1 : ℤ) : ℂ) • T c) + g idx v)
    (base stride : ℕ) :
    (row.foldLeavesSplit step sd base stride).Full 7 ∧
    ∑ c : Fin N, (((row.foldLeavesSplit step sd base stride).get c.1 : ℤ) : ℂ) • T c =
      ∑ k : Fin (2 ^ d), g (base + stride * k.1) (row.get k.1) := by
  have hzero : ∑ c : Fin N, (((IntTree.zero 7).get c.1 : ℤ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _; simp [IntTree.get_zero]
  induction sd generalizing d row base stride with
  | zero =>
    obtain ⟨hf, hs⟩ := IntTree.foldLeaves_spec T d row hrow step g hstep base stride
      (IntTree.zero 7) (IntTree.zero_full 7)
    rw [hzero, zero_add] at hs
    exact ⟨hf, hs⟩
  | succ sd ih =>
    cases d with
    | zero =>
      cases row with
      | leaf v =>
        obtain ⟨hf, hs⟩ := hstep (IntTree.zero 7) base v (IntTree.zero_full 7)
        rw [hzero, zero_add] at hs
        refine ⟨hf, ?_⟩
        simp only [IntTree.foldLeavesSplit, Nat.pow_zero, Fin.sum_univ_one, Fin.val_zero,
          mul_zero, add_zero, IntTree.get]
        exact hs
      | node _ _ => exact absurd hrow id
    | succ d =>
      cases row with
      | leaf _ => exact absurd hrow id
      | node l r =>
        simp only [IntTree.foldLeavesSplit]
        obtain ⟨hfl, hsl⟩ := ih d l hrow.1 base (2 * stride)
        obtain ⟨hfr, hsr⟩ := ih d r hrow.2 (base + stride) (2 * stride)
        refine ⟨IntTree.addTree_full 7 _ _ hfl hfr, ?_⟩
        have hadd : ∀ c : Fin N,
            ((((l.foldLeavesSplit step sd base (2 * stride)).addTree
              (r.foldLeavesSplit step sd (base + stride) (2 * stride))).get c.1 : ℤ) : ℂ) • T c =
            (((l.foldLeavesSplit step sd base (2 * stride)).get c.1 : ℤ) : ℂ) • T c +
            (((r.foldLeavesSplit step sd (base + stride) (2 * stride)).get c.1 : ℤ) : ℂ) • T c := by
          intro c
          rw [IntTree.get_addTree 7 _ _ hfl hfr c.1, Int.cast_add, add_smul]
        simp_rw [hadd]
        rw [Finset.sum_add_distrib, hsl, hsr, IntTree.sum_node_leaves]

private lemma sumRangeTree_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (f : ℕ → IntTree) (g : ℕ → Matrix ι ι ℂ)
    (hf : ∀ i : ℕ, (f i).Full 7 ∧ ∑ c : Fin N, (((f i).get c.1 : ℤ) : ℂ) • T c = g i)
    (d base : ℕ) :
    (sumRangeTree f d base).Full 7 ∧
    ∑ c : Fin N, (((sumRangeTree f d base).get c.1 : ℤ) : ℂ) • T c =
      ∑ k : Fin (2 ^ d), g (base + k.1) := by
  induction d generalizing base with
  | zero =>
    obtain ⟨h1, h2⟩ := hf base
    refine ⟨h1, ?_⟩
    simp only [sumRangeTree, Nat.pow_zero, Fin.sum_univ_one, Fin.val_zero, add_zero]
    exact h2
  | succ d ih =>
    simp only [sumRangeTree]
    obtain ⟨hfl, hsl⟩ := ih base
    obtain ⟨hfr, hsr⟩ := ih (base + 2 ^ d)
    refine ⟨IntTree.addTree_full 7 _ _ hfl hfr, ?_⟩
    have hadd : ∀ c : Fin N,
        ((((sumRangeTree f d base).addTree (sumRangeTree f d (base + 2 ^ d))).get c.1 : ℤ) : ℂ) • T c =
        (((sumRangeTree f d base).get c.1 : ℤ) : ℂ) • T c +
        (((sumRangeTree f d (base + 2 ^ d)).get c.1 : ℤ) : ℂ) • T c := by
      intro c
      rw [IntTree.get_addTree 7 _ _ hfl hfr c.1, Int.cast_add, add_smul]
    simp_rw [hadd]
    rw [Finset.sum_add_distrib, hsl, hsr]
    let e : Fin (2 ^ d) ⊕ Fin (2 ^ d) ≃ Fin (2 ^ (d + 1)) :=
      { toFun := Sum.elim
          (fun k => ⟨k.1, by rw [pow_succ]; omega⟩)
          (fun k => ⟨2 ^ d + k.1, by rw [pow_succ]; omega⟩)
        invFun := fun m =>
          if h : m.1 < 2 ^ d then Sum.inl ⟨m.1, h⟩
          else Sum.inr ⟨m.1 - 2 ^ d, by rw [pow_succ] at m; omega⟩
        left_inv := fun x => by
          cases x with
          | inl k => simp only [Sum.elim_inl, k.2, ↓reduceDIte, Fin.eta]
          | inr k =>
            have hge : ¬ (2 ^ d + k.1 < 2 ^ d) := by omega
            simp only [Sum.elim_inr, hge, ↓reduceDIte, show 2 ^ d + k.1 - 2 ^ d = k.1 by omega, Fin.eta]
        right_inv := fun m => by
          by_cases hm : m.1 < 2 ^ d
          · simp only [dif_pos hm, Sum.elim_inl, Fin.eta]
          · simp only [dif_neg hm, Sum.elim_inr]; apply Fin.ext; dsimp only; omega }
    symm
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, Equiv.coe_fn_mk, Sum.elim_inr, add_assoc]

private def vecCoeff {N : ℕ} (v : List (Fin N × ℤ)) (a : Fin N) : ℤ :=
  v.foldl (fun s (x, nx) => if x == a then s + nx else s) 0

private lemma vecCoeff_foldl_add {N : ℕ} (v : List (Fin N × ℤ)) (a : Fin N) (init : ℤ) :
    v.foldl (fun s (x, nx) => if x == a then s + nx else s) init = init + vecCoeff v a := by
  induction v generalizing init with
  | nil => simp [vecCoeff]
  | cons p rest ih =>
    rcases p with ⟨x, nx⟩
    simp only [vecCoeff, List.foldl_cons]
    rw [ih, ih (if x == a then 0 + nx else 0)]
    split_ifs <;> ring

private lemma vecCoeff_cons {N : ℕ} (x : Fin N) (nx : ℤ) (rest : List (Fin N × ℤ)) (a : Fin N) :
    vecCoeff ((x, nx) :: rest) a = (if x = a then nx else 0) + vecCoeff rest a := by
  calc vecCoeff ((x, nx) :: rest) a
      = rest.foldl (fun s (y, ny) => if y == a then s + ny else s)
          (if x == a then 0 + nx else 0) := rfl
    _ = (if x == a then 0 + nx else 0) + vecCoeff rest a := vecCoeff_foldl_add rest a _
    _ = (if x = a then nx else 0) + vecCoeff rest a := by
      by_cases hxa : x = a
      · rw [if_pos (beq_iff_eq.mpr hxa), if_pos hxa, zero_add]
      · rw [if_neg (by simp [beq_iff_eq, hxa]), if_neg hxa]

private lemma intLinComb_eq_sum_vecCoeff {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (v : List (Fin N × ℤ)) :
    intLinComb T v = ∑ a : Fin N, ((vecCoeff v a : ℤ) : ℂ) • T a := by
  induction v with
  | nil => simp [intLinComb, vecCoeff]
  | cons p rest ih =>
    rcases p with ⟨x, nx⟩
    simp only [intLinComb, List.foldr_cons, ih]
    simp_rw [vecCoeff_cons, Int.cast_add, add_smul]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single x]
    · simp
    · intro a _ hax; simp [Ne.symm hax]
    · intro h; exact absurd (Finset.mem_univ _) h

private def gramEntry {N : ℕ} (scaledTerms : List (ℕ × List (Fin N × ℤ))) (a b : Fin N) : ℤ :=
  scaledTerms.foldl (fun s (w, v) => s + (w : ℤ) * vecCoeff v a * vecCoeff v b) 0

private lemma gramEntry_foldl_add {N : ℕ} (terms : List (ℕ × List (Fin N × ℤ))) (a b : Fin N) (init : ℤ) :
    terms.foldl (fun s (w, v) => s + (w : ℤ) * vecCoeff v a * vecCoeff v b) init =
    init + gramEntry terms a b := by
  induction terms generalizing init with
  | nil => simp [gramEntry]
  | cons t rest ih =>
    rcases t with ⟨w, v⟩
    simp only [gramEntry, List.foldl_cons]
    rw [ih, ih (0 + (w : ℤ) * vecCoeff v a * vecCoeff v b)]
    ring

private lemma gramEntry_cons {N : ℕ} (w : ℕ) (v : List (Fin N × ℤ))
    (rest : List (ℕ × List (Fin N × ℤ))) (a b : Fin N) :
    gramEntry ((w, v) :: rest) a b = (w : ℤ) * vecCoeff v a * vecCoeff v b + gramEntry rest a b := by
  calc gramEntry ((w, v) :: rest) a b
      = rest.foldl (fun s (w', v') => s + (w' : ℤ) * vecCoeff v' a * vecCoeff v' b)
          (0 + (w : ℤ) * vecCoeff v a * vecCoeff v b) := rfl
    _ = (0 + (w : ℤ) * vecCoeff v a * vecCoeff v b) + gramEntry rest a b := gramEntry_foldl_add rest a b _
    _ = (w : ℤ) * vecCoeff v a * vecCoeff v b + gramEntry rest a b := by ring

private lemma gramEntry_comm {N : ℕ} (terms : List (ℕ × List (Fin N × ℤ))) (a b : Fin N) :
    gramEntry terms a b = gramEntry terms b a := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨w, v⟩
    simp only [gramEntry, List.foldl_cons]
    rw [gramEntry_foldl_add, gramEntry_foldl_add, ih]
    ring

/-- Pattern-matches on `c : ℤ` so the kernel evaluates `w * vecCoeff v a` once per term. -/
private def addScaledVec {N : ℕ} (aIdx : ℕ) (v : List (Fin N × ℤ)) (row : IntTree) : ℤ → IntTree
  | .ofNat 0 => row
  | .ofNat (n + 1) =>
    v.foldl (fun r (b, nb) => if aIdx ≤ b.1 then r.addAt b.1 (Int.ofNat (n + 1) * nb) else r) row
  | .negSucc n =>
    v.foldl (fun r (b, nb) => if aIdx ≤ b.1 then r.addAt b.1 (Int.negSucc n * nb) else r) row

private def gramRowTree {N : ℕ} (scaledTerms : List (ℕ × List (Fin N × ℤ))) (a : Fin N) : IntTree :=
  scaledTerms.foldl (fun row (w, v) =>
    addScaledVec a.1 v row ((w : ℤ) * vecCoeff v a)) (IntTree.zero 7)

private lemma gramRowTree_spec {N : ℕ} (hN : N ≤ 128)
    (scaledTerms : List (ℕ × List (Fin N × ℤ))) (a : Fin N) :
    (gramRowTree scaledTerms a).Full 7 ∧
    ∀ b : Fin N, a.1 ≤ b.1 → (gramRowTree scaledTerms a).get b.1 = gramEntry scaledTerms a b := by
  have hv_step : ∀ (v : List (Fin N × ℤ)) (r : IntTree) (c : ℤ),
      r.Full 7 →
      (v.foldl (fun r (b, nb) => if a.1 ≤ b.1 then r.addAt b.1 (c * nb) else r) r).Full 7 ∧
      ∀ b : Fin N, a.1 ≤ b.1 →
        (v.foldl (fun r (b, nb) => if a.1 ≤ b.1 then r.addAt b.1 (c * nb) else r) r).get b.1 =
          r.get b.1 + c * vecCoeff v b := by
    intro v r c hr
    induction v generalizing r with
    | nil => simp [vecCoeff, hr]
    | cons p rest ih =>
      rcases p with ⟨x, nx⟩
      simp only [List.foldl_cons]
      let r' := if a.1 ≤ x.1 then r.addAt x.1 (c * nx) else r
      have hr' : r'.Full 7 := by
        dsimp only [r']; split_ifs
        · exact IntTree.addAt_full 7 r x.1 (c * nx) hr
        · exact hr
      obtain ⟨hfull, hget⟩ := ih r' hr'
      refine ⟨hfull, fun b hab => ?_⟩
      rw [hget b hab]
      rw [vecCoeff_cons]
      have hr'_get : r'.get b.1 = r.get b.1 + c * (if x = b then nx else 0) := by
        dsimp only [r']
        by_cases hax : a.1 ≤ x.1
        · rw [if_pos hax, IntTree.get_addAt 7 r x.1 b.1 (c * nx) hr (by omega) (by omega)]
          by_cases hxb : x = b
          · subst hxb; simp
          · have hne : b.1 ≠ x.1 := fun h => hxb (Fin.ext h.symm)
            simp [hxb, hne]
        · rw [if_neg hax]
          have hxb : x ≠ b := fun h => hax (h ▸ hab)
          simp [hxb]
      rw [hr'_get]; ring
  have hadd_scaled : ∀ (v : List (Fin N × ℤ)) (r : IntTree) (c : ℤ),
      r.Full 7 →
      (addScaledVec a.1 v r c).Full 7 ∧
      ∀ b : Fin N, a.1 ≤ b.1 → (addScaledVec a.1 v r c).get b.1 = r.get b.1 + c * vecCoeff v b := by
    intro v r c hr
    cases c with
    | ofNat n =>
      cases n with
      | zero =>
        refine ⟨hr, fun b _ => ?_⟩
        simp [addScaledVec]
      | succ n =>
        exact hv_step v r (Int.ofNat (n + 1)) hr
    | negSucc n =>
      exact hv_step v r (Int.negSucc n) hr
  have hfold : ∀ (terms : List (ℕ × List (Fin N × ℤ))) (row : IntTree),
      row.Full 7 →
      (terms.foldl (fun row (w, v) =>
        addScaledVec a.1 v row ((w : ℤ) * vecCoeff v a)) row).Full 7 ∧
      ∀ b : Fin N, a.1 ≤ b.1 →
        (terms.foldl (fun row (w, v) =>
          addScaledVec a.1 v row ((w : ℤ) * vecCoeff v a)) row).get b.1 =
        row.get b.1 + gramEntry terms a b := by
    intro terms row hrow
    induction terms generalizing row with
    | nil => simp [gramEntry, hrow]
    | cons t rest ih =>
      rcases t with ⟨w, v⟩
      simp only [List.foldl_cons]
      obtain ⟨hr', hget'⟩ := hadd_scaled v row ((w : ℤ) * vecCoeff v a) hrow
      obtain ⟨hfull, hget⟩ := ih _ hr'
      refine ⟨hfull, fun b hab => ?_⟩
      rw [hget b hab, hget' b hab, gramEntry_cons]; ring
  obtain ⟨hfull, hget⟩ := hfold scaledTerms (IntTree.zero 7) (IntTree.zero_full 7)
  refine ⟨hfull, fun b hab => ?_⟩
  dsimp only [gramRowTree]
  rw [hget b hab, IntTree.get_zero, zero_add]

/-- Pattern-matches on `gab : ℤ` so the kernel evaluates `gab` once per nonzero `(a, b)` pair.
Uses the Hermitian half-sum trick (`factor = 1` on diagonal, `2` off-diagonal) to cut `addAt` calls
in half and avoid all `adj c` calls inside the inner loop. -/
private def addMulRow {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (a b : Fin N) (acc2 : IntTree) : ℤ → IntTree
  | .ofNat 0 => acc2
  | .ofNat (n + 1) =>
    if a.1 == b.1 then
      (mulTable (adj a) b).foldl (fun t (c, mc) => t.addAt c.1 (Int.ofNat (n + 1) * mc)) acc2
    else
      (mulTable (adj a) b).foldl (fun t (c, mc) => t.addAt c.1 (Int.ofNat (2 * (n + 1)) * mc)) acc2
  | .negSucc n =>
    if a.1 == b.1 then
      (mulTable (adj a) b).foldl (fun t (c, mc) => t.addAt c.1 (Int.negSucc n * mc)) acc2
    else
      (mulTable (adj a) b).foldl (fun t (c, mc) => t.addAt c.1 (Int.negSucc (2 * n + 1) * mc)) acc2

private def gramSOSTree {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (scaledTerms : List (ℕ × List (Fin N × ℤ))) : IntTree :=
  sumRangeTree (fun aIdx =>
    if ha : aIdx < N then
      let a : Fin N := ⟨aIdx, ha⟩
      (gramRowTree scaledTerms a).foldLeavesSplit (fun acc2 bIdx gab =>
        if hb : bIdx < N then
          if a.1 ≤ bIdx then
            addMulRow adj mulTable a ⟨bIdx, hb⟩ acc2 gab
          else acc2
        else acc2) 0 0 1
    else IntTree.zero 7) 7 0

private lemma gramSOSTree_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : N ≤ 128)
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (scaledTerms : List (ℕ × List (Fin N × ℤ))) :
    (gramSOSTree adj mulTable scaledTerms).Full 7 ∧
    ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, (((gramSOSTree adj mulTable scaledTerms).get c.1 +
          (gramSOSTree adj mulTable scaledTerms).get (adj c).1 : ℤ) : ℂ) • T c = (2 : ℂ) • P := by
  have hadd_one : ∀ (t : IntTree) (c0 : Fin N) (val : ℤ),
      t.Full 7 →
      (t.addAt c0.1 val).Full 7 ∧
      ∑ c : Fin N, (((t.addAt c0.1 val).get c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.get c.1 : ℤ) : ℂ) • T c) + ((val : ℤ) : ℂ) • T c0 := by
    intro t c0 val ht
    refine ⟨IntTree.addAt_full 7 t c0.1 val ht, ?_⟩
    have hterm : ∀ c : Fin N,
        (((t.addAt c0.1 val).get c.1 : ℤ) : ℂ) • T c =
        ((t.get c.1 : ℤ) : ℂ) • T c + (if c = c0 then ((val : ℤ) : ℂ) • T c else 0) := by
      intro c
      rw [IntTree.get_addAt 7 t c0.1 c.1 val ht (by omega) (by omega)]
      by_cases hc : c = c0
      · subst hc; simp [add_smul]
      · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
        simp [hc, hne]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  have hadd_pairs : ∀ (t : IntTree) (pairs : List (Fin N × ℤ)) (s : ℤ),
      t.Full 7 →
      (pairs.foldl (fun t (c, mc) => t.addAt c.1 (s * mc)) t).Full 7 ∧
      ∑ c : Fin N, (((pairs.foldl (fun t (c, mc) => t.addAt c.1 (s * mc)) t).get c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.get c.1 : ℤ) : ℂ) • T c) + ((s : ℤ) : ℂ) • intLinComb T pairs := by
    intro t pairs s ht
    induction pairs generalizing t with
    | nil => simp [intLinComb, ht]
    | cons p rest ih =>
      rcases p with ⟨c0, mc⟩
      simp only [List.foldl_cons, intLinComb, List.foldr_cons]
      obtain ⟨ht', h1⟩ := hadd_one t c0 (s * mc) ht
      obtain ⟨hfull, h2⟩ := ih _ ht'
      refine ⟨hfull, ?_⟩
      rw [h2, h1, smul_add, smul_smul, Int.cast_mul]; abel
  have haddMulRow : ∀ (a b : Fin N) (t : IntTree) (gab : ℤ),
      t.Full 7 →
      (addMulRow adj mulTable a b t gab).Full 7 ∧
      ∑ c : Fin N, (((addMulRow adj mulTable a b t gab).get c.1 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((t.get c.1 : ℤ) : ℂ) • T c) +
          (if a.1 = b.1 then ((gab : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
           else ((2 * gab : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)) := by
    intro a b t gab ht
    cases gab with
    | ofNat n =>
      cases n with
      | zero =>
        refine ⟨ht, ?_⟩
        simp [addMulRow]
      | succ n =>
        simp only [addMulRow]
        by_cases heq : (a.1 == b.1) = true
        · rw [if_pos heq, if_pos (beq_iff_eq.mp heq)]
          exact hadd_pairs t (mulTable (adj a) b) (Int.ofNat (n + 1)) ht
        · rw [if_neg heq, if_neg (fun h => heq (beq_iff_eq.mpr h))]
          have h2 : Int.ofNat (2 * (n + 1)) = 2 * Int.ofNat (n + 1) := by simp only [Int.ofNat_eq_natCast]; push_cast; ring
          rw [← h2]
          exact hadd_pairs t (mulTable (adj a) b) (Int.ofNat (2 * (n + 1))) ht
    | negSucc n =>
      simp only [addMulRow]
      by_cases heq : (a.1 == b.1) = true
      · rw [if_pos heq, if_pos (beq_iff_eq.mp heq)]
        exact hadd_pairs t (mulTable (adj a) b) (Int.negSucc n) ht
      · rw [if_neg heq, if_neg (fun h => heq (beq_iff_eq.mpr h))]
        have h2 : Int.negSucc (2 * n + 1) = 2 * Int.negSucc n := by simp only [Int.negSucc_eq]; push_cast; ring
        rw [← h2]
        exact hadd_pairs t (mulTable (adj a) b) (Int.negSucc (2 * n + 1)) ht
  have hzero : ∑ c : Fin N, (((IntTree.zero 7).get c.1 : ℤ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _; simp [IntTree.get_zero]
  let rowMat : ℕ → Matrix ι ι ℂ := fun aIdx =>
    if ha : aIdx < N then
      let a : Fin N := ⟨aIdx, ha⟩
      ∑ b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then ((gramEntry scaledTerms a b : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
          else ((2 * gramEntry scaledTerms a b : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
        else 0)
    else 0
  have hrow_a : ∀ aIdx : ℕ,
      (if ha : aIdx < N then
        let a : Fin N := ⟨aIdx, ha⟩
        (gramRowTree scaledTerms a).foldLeavesSplit (fun acc2 bIdx gab =>
          if hb : bIdx < N then
            if a.1 ≤ bIdx then addMulRow adj mulTable a ⟨bIdx, hb⟩ acc2 gab else acc2
          else acc2) 0 0 1
       else IntTree.zero 7).Full 7 ∧
      ∑ c : Fin N, (((if ha : aIdx < N then
        let a : Fin N := ⟨aIdx, ha⟩
        (gramRowTree scaledTerms a).foldLeavesSplit (fun acc2 bIdx gab =>
          if hb : bIdx < N then
            if a.1 ≤ bIdx then addMulRow adj mulTable a ⟨bIdx, hb⟩ acc2 gab else acc2
          else acc2) 0 0 1
       else IntTree.zero 7).get c.1 : ℤ) : ℂ) • T c = rowMat aIdx := by
    intro aIdx
    by_cases ha : aIdx < N
    · rw [dif_pos ha]
      simp only [rowMat, dif_pos ha]
      let a : Fin N := ⟨aIdx, ha⟩
      have hrow_spec := gramRowTree_spec hN scaledTerms a
      let g : ℕ → ℤ → Matrix ι ι ℂ := fun bIdx gab =>
        if hb : bIdx < N then
          if a.1 ≤ bIdx then
            if a.1 = bIdx then ((gab : ℤ) : ℂ) • intLinComb T (mulTable (adj a) ⟨bIdx, hb⟩)
            else ((2 * gab : ℤ) : ℂ) • intLinComb T (mulTable (adj a) ⟨bIdx, hb⟩)
          else 0
        else 0
      have hleaf_step : ∀ (t' : IntTree) (bIdx : ℕ) (gab : ℤ), t'.Full 7 →
          (if hb : bIdx < N then
            if a.1 ≤ bIdx then addMulRow adj mulTable a ⟨bIdx, hb⟩ t' gab else t'
           else t').Full 7 ∧
          ∑ c : Fin N, (((if hb : bIdx < N then
            if a.1 ≤ bIdx then addMulRow adj mulTable a ⟨bIdx, hb⟩ t' gab else t'
           else t').get c.1 : ℤ) : ℂ) • T c =
            (∑ c : Fin N, ((t'.get c.1 : ℤ) : ℂ) • T c) + g bIdx gab := by
        intro t' bIdx gab ht'
        by_cases hb : bIdx < N
        · rw [dif_pos hb]
          by_cases hab : a.1 ≤ bIdx
          · rw [if_pos hab]
            obtain ⟨hf, hs⟩ := haddMulRow a ⟨bIdx, hb⟩ t' gab ht'
            refine ⟨hf, ?_⟩
            simp only [g, dif_pos hb, if_pos hab]
            exact hs
          · rw [if_neg hab]
            exact ⟨ht', by simp only [g, dif_pos hb, if_neg hab, add_zero]⟩
        · rw [dif_neg hb]
          exact ⟨ht', by simp only [g, dif_neg hb, add_zero]⟩
      obtain ⟨hfull, hsum⟩ := IntTree.foldLeavesSplit_spec T 0 7 (gramRowTree scaledTerms a) hrow_spec.1
        _ g hleaf_step 0 1
      refine ⟨hfull, ?_⟩
      rw [hsum]
      simp only [zero_add, one_mul]
      have hsum_restrict :
          ∑ k : Fin (2 ^ 7), g k.1 ((gramRowTree scaledTerms a).get k.1) =
          ∑ b : Fin N, g b.1 ((gramRowTree scaledTerms a).get b.1) := by
        rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 ^ 7) => k.1 < N)]
        · refine Finset.sum_bij (fun (k : Fin (2 ^ 7)) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin N))
            (fun _ _ => Finset.mem_univ _)
            (fun k1 _ k2 _ h => Fin.ext (congr_arg (Fin.val (n := N)) h))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        · intro k _ hne
          by_contra hnot
          exact hne (by simp only [g, dif_neg hnot])
      rw [hsum_restrict]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [g, dif_pos b.2]
      by_cases hab : a.1 ≤ b.1
      · rw [if_pos hab, if_pos hab, hrow_spec.2 b hab]
      · rw [if_neg hab, if_neg hab]
    · rw [dif_neg ha]
      simp only [rowMat, dif_neg ha]
      exact ⟨IntTree.zero_full 7, hzero⟩
  obtain ⟨hmain_full, hmain0⟩ := sumRangeTree_spec T _ rowMat hrow_a 7 0
  let H : Matrix ι ι ℂ := ((intScale : ℚ) : ℂ) •
    ∑ c : Fin N, (((gramSOSTree adj mulTable scaledTerms).get c.1 : ℤ) : ℂ) • T c
  have hH_eq : H = ∑ a : Fin N, ∑ b : Fin N,
      (if a.1 ≤ b.1 then
        if a.1 = b.1 then ((gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
        else ((2 * gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
      else 0) := by
    have hmain :
        ∑ c : Fin N, (((gramSOSTree adj mulTable scaledTerms).get c.1 : ℤ) : ℂ) • T c =
        ∑ a : Fin N, ∑ b : Fin N,
          (if a.1 ≤ b.1 then
            if a.1 = b.1 then ((gramEntry scaledTerms a b : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
            else ((2 * gramEntry scaledTerms a b : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
          else 0) := by
      dsimp only [gramSOSTree]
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
      ∑ c : Fin N, (((gramSOSTree adj mulTable scaledTerms).get (adj c).1 : ℤ) : ℂ) • T c := by
    dsimp only [H]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hstarQ : star ((intScale : ℚ) : ℂ) = ((intScale : ℚ) : ℂ) := by simp [Complex.star_def]
    rw [hstarQ]
    congr 1
    have hterm : ∀ c : Fin N,
        ((((gramSOSTree adj mulTable scaledTerms).get c.1 : ℤ) : ℂ) • T c)ᴴ =
        (((gramSOSTree adj mulTable scaledTerms).get c.1 : ℤ) : ℂ) • T (adj c) := by
      intro c
      rw [Matrix.conjTranspose_smul, hadj c]
      have hstarZ : star (((gramSOSTree adj mulTable scaledTerms).get c.1 : ℤ) : ℂ) =
          (((gramSOSTree adj mulTable scaledTerms).get c.1 : ℤ) : ℂ) := by simp [Complex.star_def]
      rw [hstarZ]
    simp_rw [hterm]
    let e : Fin N ≃ Fin N := ⟨adj, adj, hadj_inv, hadj_inv⟩
    exact Fintype.sum_equiv e _ _ (fun c => by simp [e, hadj_inv c])
  have hH_add : H + Hᴴ = ((intScale : ℚ) : ℂ) •
      ∑ c : Fin N, (((gramSOSTree adj mulTable scaledTerms).get c.1 +
        (gramSOSTree adj mulTable scaledTerms).get (adj c).1 : ℤ) : ℂ) • T c := by
    rw [hH_conj]
    dsimp only [H]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Int.cast_add, add_smul]
  have hH_add_eq : H + Hᴴ = (2 : ℂ) •
      ∑ a : Fin N, ∑ b : Fin N, ((gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b) := by
    let F : Fin N → Fin N → Matrix ι ι ℂ := fun a b => ((gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
    have hF_conj : ∀ a b : Fin N, (F a b)ᴴ = F b a := by
      intro a b
      dsimp only [F]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hadj b, ← hadj a,
        Matrix.conjTranspose_conjTranspose, gramEntry_comm scaledTerms a b]
      have hstarZ : star ((gramEntry scaledTerms b a : ℤ) : ℂ) =
          ((gramEntry scaledTerms b a : ℤ) : ℂ) := by simp [Complex.star_def]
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
          have h2 : ((2 * gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b) = (2 : ℂ) • F a b := by
            dsimp only [F]; rw [Int.cast_mul, Int.cast_ofNat, smul_smul]
          rw [h2, Matrix.conjTranspose_smul, hF_conj a b]
          have hstar2 : star (2 : ℂ) = (2 : ℂ) := by simp [Complex.star_def]
          rw [hstar2]
      · rw [if_neg hab, if_neg hab, Matrix.conjTranspose_zero]
    rw [hH_conj2, hH_eq, ← Finset.sum_add_distrib]
    have hsplitL : ∀ a b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then ((gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
          else ((2 * gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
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
          have h2 : ((2 * gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b) = (2 : ℂ) • F a b := by
            dsimp only [F]; rw [Int.cast_mul, Int.cast_ofNat, smul_smul]
          rw [h2, smul_add]
      · have heq : a.1 ≠ b.1 := by omega
        have hlt : ¬ a.1 < b.1 := by omega
        simp [hab, heq, hlt]
    have hinner_add : ∀ a : Fin N,
        (∑ b : Fin N,
          if a.1 ≤ b.1 then
            if a.1 = b.1 then ((gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
            else ((2 * gramEntry scaledTerms a b : ℤ) : ℂ) • (T (adj a) * T b)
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
        F a b = (if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) + (if b.1 < a.1 then F a b else 0) := by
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
  have hgram_eq : ∀ terms : List (ℕ × List (Fin N × ℤ)),
      ∑ a : Fin N, ∑ b : Fin N, ((gramEntry terms a b : ℤ) : ℂ) • (T (adj a) * T b) =
      terms.foldr (fun (w, v) acc => ((w : ℕ) : ℂ) • ((intLinComb T v)ᴴ * intLinComb T v) + acc) 0 := by
    intro terms
    induction terms with
    | nil => simp [gramEntry]
    | cons t rest ih =>
      rcases t with ⟨w, v⟩
      simp only [List.foldr_cons]
      simp_rw [gramEntry_cons, Int.cast_add, add_smul, Finset.sum_add_distrib, ih]
      congr 1
      rw [intLinComb_eq_sum_vecCoeff T v, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.conjTranspose_smul, hadj a, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
      congr 1
      have hstar : star ((vecCoeff v a : ℤ) : ℂ) = ((vecCoeff v a : ℤ) : ℂ) := by simp [Complex.star_def]
      rw [hstar]; push_cast; ring
  have hpsd : ∀ terms : List (ℕ × List (Fin N × ℤ)),
      (terms.foldr (fun (w, v) acc => ((w : ℕ) : ℂ) • ((intLinComb T v)ᴴ * intLinComb T v) + acc) 0).PosSemidef := by
    intro terms
    induction terms with
    | nil => exact Matrix.PosSemidef.zero
    | cons t rest ih =>
      rcases t with ⟨w, v⟩
      simp only [List.foldr_cons]
      have hwc : (0 : ℂ) ≤ ((w : ℕ) : ℂ) := by rw [Complex.le_def]; exact ⟨by exact_mod_cast Nat.zero_le w, by simp⟩
      exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul hwc).add ih
  refine ⟨hmain_full, _, hpsd scaledTerms, ?_⟩
  rw [← hH_add, hH_add_eq, hgram_eq scaledTerms]

/-- Evaluates `gramSOSTree` ONCE (by matching on `IntTree`) and checks the symmetrized leaves
`(tree.get c + tree.get (adj c)) * q.2 == q.1 * (2 * commonDen * scaleDen)`. -/
private def checkSymTree {N : ℕ} (adj : Fin N → Fin N) (ds2 : ℤ)
    (targetND : Fin N → ℤ × ℕ) : IntTree → Bool
  | .leaf v =>
    if hc : 0 < N then
      let q := targetND ⟨0, hc⟩
      (v + v) * (q.2 : ℤ) == q.1 * ds2
    else true
  | .node l r =>
    let tree := IntTree.node l r
    tree.allLeaves (fun c val =>
      if hc : c < N then
        let q := targetND ⟨c, hc⟩
        (val + tree.get (adj ⟨c, hc⟩).1) * (q.2 : ℤ) == q.1 * ds2
      else true) 0 1

/-- Single-pass pure-integer SOS certificate checker using Gram-matrix collapse, Hermitian half-sum,
and divide-and-conquer `IntTree` reduction for O(log N) kernel stack depth.
Takes raw `(num, den) : ℤ × ℕ` pairs so zero `ℚ`/`Rat.div`/`Nat.gcd` ever enters kernel reduction. -/
def checkScaledIntSOS {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (commonDen scaleDen : ℕ)
    (scaledTerms : List (ℕ × List (Fin N × ℤ)))
    (targetND : Fin N → ℤ × ℕ) : Bool :=
  if N ≤ 128 then
    let ds2 : ℤ := ((2 * commonDen * scaleDen : ℕ) : ℤ)
    checkSymTree adj ds2 targetND (gramSOSTree adj mulTable scaledTerms)
  else false

/-- **Pure-Integer Gram-Collapsed SOS Positivity Theorem**:
Eliminates all rational arithmetic, `Nat.gcd`, big-integer `Nat.pow`, and deep kernel recursion
from the SOS kernel check. -/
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
  by_cases hN : N ≤ 128
  · obtain ⟨hfull, P, hP, hsum⟩ := gramSOSTree_spec hN T adj hadj_inv intScale mulTable hadj hmul scaledTerms
    have hmatch' : ∀ c : Fin N,
        ((gramSOSTree adj mulTable scaledTerms).get c.1 +
          (gramSOSTree adj mulTable scaledTerms).get (adj c).1) * ((targetND c).2 : ℤ) =
        (targetND c).1 * ((2 * commonDen * scaleDen : ℕ) : ℤ) := by
      intro c
      unfold checkScaledIntSOS at hmatch
      rw [if_pos hN] at hmatch
      cases ht : gramSOSTree adj mulTable scaledTerms with
      | leaf v =>
        rw [ht] at hfull
        exact absurd hfull id
      | node l r =>
        rw [ht] at hmatch hfull
        simp only [checkSymTree] at hmatch
        have hleaf := IntTree.allLeaves_eq_true 7 (IntTree.node l r) hfull _ 0 1 hmatch c.1 (by omega)
        simp only [zero_add, one_mul, dif_pos c.2, Fin.eta, beq_iff_eq] at hleaf
        exact hleaf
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
          (((gramSOSTree adj mulTable scaledTerms).get c.1 +
            (gramSOSTree adj mulTable scaledTerms).get (adj c).1 : ℤ) : ℚ) := by
        have hden : ((targetND c).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hden_pos c).ne'
        have hDS : ((2 * commonDen * scaleDen : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hD.ne') hS.ne')
        have hm : (((gramSOSTree adj mulTable scaledTerms).get c.1 +
              (gramSOSTree adj mulTable scaledTerms).get (adj c).1 : ℤ) : ℚ) * ((targetND c).2 : ℚ) =
            ((targetND c).1 : ℚ) * ((2 * commonDen * scaleDen : ℕ) : ℚ) := by
          exact_mod_cast hmatch' c
        rw [htarget c]
        field_simp
        linarith [hm]
      have hc : ((target c : ℚ) : ℂ) =
          (inv2D * ((intScale : ℚ) : ℂ)) *
          (((gramSOSTree adj mulTable scaledTerms).get c.1 +
            (gramSOSTree adj mulTable scaledTerms).get (adj c).1 : ℤ) : ℂ) := by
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
