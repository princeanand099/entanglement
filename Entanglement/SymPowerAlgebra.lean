/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.WalledBrauer
import Entanglement.Basic
import Entanglement.ChoiOps

/-!
# Symmetric-Power Walled Brauer Double-Coset Algebra & Rational SOS Engine

This module provides the general infrastructure for Section 6 (`d = 5, 6, 7, 8`, `k = 2, 3`):
1. Fast deterministic alternating-step walled Brauer multiplication (`wbStep1`, `wbStep2`).
2. General rational SOS positivity lemma (`linComb_posSemidef_of_ratSOS`) for any finite
   `*`-algebra basis `T : Fin N → Matrix ι ι ℂ` with exact rational structure constants.
3. Symmetric-power projection `symProj k d`, double-coset operators `symOp k d scale π`,
   adjoint law, `|H|`-sum multiplication reduction, and `partialTransposeIn` compatibility.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

/-! ### 1. Symmetric-Power Walled Brauer Double-Coset Algebra -/

namespace SymPower

/-- Dual-slot indicator for `V_k ⊗ V_k^* ⊗ W ⊗ W` on `n = 2k + 2` slots:
slots `{0, ..., k-1}` (`V_k`) and `{2k, 2k+1}` (`W ⊗ W`) are covariant (`false`),
and slots `{k, ..., 2k-1}` (`V_k^*`) are contravariant (`true`). -/
def symDual (k : ℕ) : Fin (2 * k + 2) → Bool :=
  fun m => decide (k ≤ m.1 ∧ m.1 < 2 * k)

/-- Embed `(p0, p1) ∈ S_k × S_k` into `S_{2k+2}` acting on blocks `0` and `1` and fixing `2k, 2k+1`. -/
def embedH (k : ℕ) (p0 p1 : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k + 2)) where
  toFun m :=
    if h0 : m.1 < k then ⟨(p0 ⟨m.1, h0⟩).1, by omega⟩
    else if h1 : m.1 < 2 * k then ⟨k + (p1 ⟨m.1 - k, by omega⟩).1, by omega⟩
    else m
  invFun m :=
    if h0 : m.1 < k then ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩
    else if h1 : m.1 < 2 * k then ⟨k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1, by omega⟩
    else m
  left_inv m := by
    by_cases h0 : m.1 < k
    · have hp : (p0 ⟨m.1, h0⟩).1 < k := (p0 ⟨m.1, h0⟩).2
      simp [h0, hp]
    · by_cases h1 : m.1 < 2 * k
      · have hp1 : ¬ (k + (p1 ⟨m.1 - k, by omega⟩).1 < k) := by omega
        have hp2 : k + (p1 ⟨m.1 - k, by omega⟩).1 < 2 * k := by
          have := (p1 ⟨m.1 - k, by omega⟩).2; omega
        simp only [h0, h1, hp1, hp2, ↓reduceDIte]
        apply Fin.ext
        have hsub : k + (p1 ⟨m.1 - k, by omega⟩).1 - k = (p1 ⟨m.1 - k, by omega⟩).1 := by omega
        have hinv : p1⁻¹ ⟨k + (p1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ = ⟨m.1 - k, by omega⟩ := by
          have : (⟨k + (p1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) = p1 ⟨m.1 - k, by omega⟩ :=
            Fin.ext hsub
          rw [this, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
        simp only [hinv]; omega
      · simp [h0, h1]
  right_inv m := by
    by_cases h0 : m.1 < k
    · have hp : (p0⁻¹ ⟨m.1, h0⟩).1 < k := (p0⁻¹ ⟨m.1, h0⟩).2
      simp [h0, hp]
    · by_cases h1 : m.1 < 2 * k
      · have hp1 : ¬ (k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 < k) := by omega
        have hp2 : k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 < 2 * k := by
          have := (p1⁻¹ ⟨m.1 - k, by omega⟩).2; omega
        simp only [h0, h1, hp1, hp2, ↓reduceDIte]
        apply Fin.ext
        have hsub : k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 - k = (p1⁻¹ ⟨m.1 - k, by omega⟩).1 := by omega
        have hinv : p1 ⟨k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ = ⟨m.1 - k, by omega⟩ := by
          have : (⟨k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) = p1⁻¹ ⟨m.1 - k, by omega⟩ :=
            Fin.ext hsub
          rw [this, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
        simp only [hinv]; omega
      · simp [h0, h1]

lemma embedH_inv (k : ℕ) (p0 p1 : Equiv.Perm (Fin k)) :
    (embedH k p0 p1)⁻¹ = embedH k p0⁻¹ p1⁻¹ := by
  ext m
  rfl

lemma symDual_embedH (k : ℕ) (p0 p1 : Equiv.Perm (Fin k)) (m : Fin (2 * k + 2)) :
    symDual k (embedH k p0 p1 m) = symDual k m := by
  simp only [symDual, embedH, Equiv.coe_fn_mk]
  by_cases h0 : m.1 < k
  · have hp := (p0 ⟨m.1, h0⟩).2
    simp only [h0, ↓reduceDIte, decide_eq_decide]
    exact iff_of_false (by omega) (by omega)
  · by_cases h1 : m.1 < 2 * k
    · have hp := (p1 ⟨m.1 - k, by omega⟩).2
      simp only [h0, h1, ↓reduceDIte]
      have hL : k ≤ k + (p1 ⟨m.1 - k, by omega⟩).1 ∧ k + (p1 ⟨m.1 - k, by omega⟩).1 < 2 * k :=
        ⟨by omega, by omega⟩
      have hR : k ≤ m.1 ∧ m.1 < 2 * k := ⟨by omega, by omega⟩
      simp [hL, hR]
    · simp only [h0, h1, ↓reduceDIte]

lemma embedH_mul (k : ℕ) (p0 p1 q0 q1 : Equiv.Perm (Fin k)) :
    embedH k p0 p1 * embedH k q0 q1 = embedH k (p0 * q0) (p1 * q1) := by
  ext m
  simp only [Equiv.Perm.mul_apply, embedH, Equiv.coe_fn_mk]
  by_cases h0 : m.1 < k
  · have hq := (q0 ⟨m.1, h0⟩).2
    simp [h0, hq]
  · by_cases h1 : m.1 < 2 * k
    · have hq1 : ¬ (k + (q1 ⟨m.1 - k, by omega⟩).1 < k) := by omega
      have hq2 : k + (q1 ⟨m.1 - k, by omega⟩).1 < 2 * k := by
        have := (q1 ⟨m.1 - k, by omega⟩).2; omega
      simp only [h0, h1, hq1, hq2, ↓reduceDIte]
      have hsub : (⟨k + (q1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) = q1 ⟨m.1 - k, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp [hsub]
    · simp [h0, h1]

/-- Multiplying two Young-subgroup walled Brauer operators has zero loops. -/
lemma wbOp_embedH_mul (k d : ℕ) (p0 p1 q0 q1 : Equiv.Perm (Fin k)) :
    wbOp (d := d) (symDual k) (embedH k p0 p1) * wbOp (d := d) (symDual k) (embedH k q0 q1) =
    wbOp (d := d) (symDual k) (embedH k (q0 * p0) (p1 * q1)) := by
  ext r c
  simp only [Matrix.mul_apply, wbOp, Matrix.of_apply]
  let x0 : Fin (2 * k + 2) → Fin d := fun m =>
    if h0 : m.1 < k then r ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩
    else if h1 : m.1 < 2 * k then r ⟨k + (p1 ⟨m.1 - k, by omega⟩).1, by omega⟩
    else r m
  have hx0_iff : ∀ x : Fin (2 * k + 2) → Fin d,
      (∀ m : Fin (2 * k + 2),
        (if symDual k m then x m else r m) =
        (if symDual k (embedH k p0 p1 m) then r (embedH k p0 p1 m) else x (embedH k p0 p1 m))) ↔
      x = x0 := by
    intro x
    constructor
    · intro h
      funext m
      by_cases h0 : m.1 < k
      · have hm := h ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩
        have hp : (p0⁻¹ ⟨m.1, h0⟩).1 < k := (p0⁻¹ ⟨m.1, h0⟩).2
        have hd1 : symDual k ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩ = false := by
          simp only [symDual, decide_eq_false_iff_not]; omega
        have heq : embedH k p0 p1 ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩ = m := by
          apply Fin.ext; simp [embedH, hp]
        rw [heq, hd1] at hm
        have hd2 : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [hd2] at hm
        simpa [x0, h0] using hm.symm
      · by_cases h1 : m.1 < 2 * k
        · have hm := h m
          have hd : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
          rw [symDual_embedH, hd] at hm
          simpa [x0, h0, h1, embedH] using hm
        · have hm := h m
          have hd : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
          have heq : embedH k p0 p1 m = m := by simp [embedH, h0, h1]
          rw [heq, hd] at hm
          simpa [x0, h0, h1] using hm.symm
    · rintro rfl m
      by_cases h0 : m.1 < k
      · have hp : (p0 ⟨m.1, h0⟩).1 < k := (p0 ⟨m.1, h0⟩).2
        have hd1 : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [symDual_embedH, hd1]
        simp only [Bool.false_eq_true, ↓reduceIte, x0, embedH, Equiv.coe_fn_mk, h0, hp, ↓reduceDIte]
        congr 1; apply Fin.ext; simp
      · by_cases h1 : m.1 < 2 * k
        · have hd1 : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
          rw [symDual_embedH, hd1]
          simp [x0, embedH, h0, h1]
        · have hd1 : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
          rw [symDual_embedH, hd1]
          simp [x0, embedH, h0, h1]
  rw [Finset.sum_eq_single x0]
  · simp only [(hx0_iff x0).mpr rfl, implies_true, ↓reduceIte, one_mul]
    congr 1
    apply propext
    constructor
    · intro h m
      by_cases h0 : m.1 < k
      · have hm := h ⟨(p0 ⟨m.1, h0⟩).1, by omega⟩
        have hp : (p0 ⟨m.1, h0⟩).1 < k := (p0 ⟨m.1, h0⟩).2
        have hd1 : symDual k ⟨(p0 ⟨m.1, h0⟩).1, by omega⟩ = false := by
          simp only [symDual, decide_eq_false_iff_not]; omega
        rw [symDual_embedH, hd1] at hm
        have hd2 : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [symDual_embedH, hd2]
        simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
        simp only [x0, hp, ↓reduceDIte, Equiv.symm_apply_apply] at hm
        simpa [embedH, h0, hp, Equiv.Perm.mul_apply] using hm
      · by_cases h1 : m.1 < 2 * k
        · have hm := h m
          have hd : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
          rw [symDual_embedH, hd] at hm ⊢
          simp only [↓reduceIte] at hm ⊢
          have hq1 : ¬ (k + (q1 ⟨m.1 - k, by omega⟩).1 < k) := by omega
          have hq2 : k + (q1 ⟨m.1 - k, by omega⟩).1 < 2 * k := by
            have := (q1 ⟨m.1 - k, by omega⟩).2; omega
          simp only [embedH, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte, x0, hq1, hq2] at hm ⊢
          have hsub : k + (q1 ⟨m.1 - k, by omega⟩).1 - k = (q1 ⟨m.1 - k, by omega⟩).1 := by omega
          have hfin : (⟨k + (q1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) =
              q1 ⟨m.1 - k, by omega⟩ := Fin.ext hsub
          have harg : (⟨k + (p1 ⟨k + (q1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩).1, by omega⟩ : Fin (2 * k + 2)) =
              ⟨k + ((p1 * q1) ⟨m.1 - k, by omega⟩).1, by omega⟩ := by
            apply Fin.ext; dsimp [Equiv.Perm.mul_apply]; rw [hfin]
          rw [harg] at hm; exact hm
        · have hm := h m
          have hd : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
          rw [symDual_embedH, hd] at hm ⊢
          simpa [x0, embedH, h0, h1] using hm
    · intro h m
      by_cases h0 : m.1 < k
      · have hm := h ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩
        have hp : (p0⁻¹ ⟨m.1, h0⟩).1 < k := (p0⁻¹ ⟨m.1, h0⟩).2
        have hd1 : symDual k ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩ = false := by
          simp only [symDual, decide_eq_false_iff_not]; omega
        rw [symDual_embedH, hd1] at hm
        have hd2 : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [symDual_embedH, hd2]
        simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
        simp only [x0, h0, ↓reduceDIte]
        simpa [embedH, h0, hp, Equiv.Perm.mul_apply] using hm
      · by_cases h1 : m.1 < 2 * k
        · have hm := h m
          have hd : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
          rw [symDual_embedH, hd] at hm ⊢
          simp only [↓reduceIte] at hm ⊢
          have hq1 : ¬ (k + (q1 ⟨m.1 - k, by omega⟩).1 < k) := by omega
          have hq2 : k + (q1 ⟨m.1 - k, by omega⟩).1 < 2 * k := by
            have := (q1 ⟨m.1 - k, by omega⟩).2; omega
          simp only [embedH, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte, x0, hq1, hq2] at hm ⊢
          have hsub : k + (q1 ⟨m.1 - k, by omega⟩).1 - k = (q1 ⟨m.1 - k, by omega⟩).1 := by omega
          have hfin : (⟨k + (q1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) =
              q1 ⟨m.1 - k, by omega⟩ := Fin.ext hsub
          have harg : (⟨k + (p1 ⟨k + (q1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩).1, by omega⟩ : Fin (2 * k + 2)) =
              ⟨k + ((p1 * q1) ⟨m.1 - k, by omega⟩).1, by omega⟩ := by
            apply Fin.ext; dsimp [Equiv.Perm.mul_apply]; rw [hfin]
          rw [harg]; exact hm
        · have hm := h m
          have hd : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
          rw [symDual_embedH, hd] at hm ⊢
          simpa [x0, embedH, h0, h1] using hm
  · intro x _ hne
    have hnot : ¬ (∀ m : Fin (2 * k + 2),
        (if symDual k m then x m else r m) =
        (if symDual k (embedH k p0 p1 m) then r (embedH k p0 p1 m) else x (embedH k p0 p1 m))) :=
      fun h => hne ((hx0_iff x).mp h)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ x0) h

/-- Orthogonal projection `P_Sym` onto `Sym^k(ℂ^d) ⊗ Sym^k(ℂ^d)^* ⊗ ℂ^d ⊗ ℂ^d`. -/
def symProj (k d : ℕ) : Matrix (Fin (2 * k + 2) → Fin d) (Fin (2 * k + 2) → Fin d) ℂ :=
  ((1 / ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ))) : ℂ) •
    ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      wbOp (d := d) (symDual k) (embedH k p.1 p.2)

lemma symProj_herm (k d : ℕ) : (symProj k d)ᴴ = symProj k d := by
  simp only [symProj, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hsc : star (1 / ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ))) =
      1 / ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ)) := by
    simp [Complex.star_def]
  rw [hsc]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k)) |>.prodCongr (Equiv.inv (Equiv.Perm (Fin k))))
    _ _ fun ⟨p0, p1⟩ => ?_
  simp only [wbOp_conjTranspose, embedH_inv, Equiv.prodCongr_apply, Equiv.inv_apply, Prod.map_apply]

lemma symProj_mul_embedH (k d : ℕ) (q0 q1 : Equiv.Perm (Fin k)) :
    symProj k d * wbOp (d := d) (symDual k) (embedH k q0 q1) = symProj k d := by
  simp only [symProj, Matrix.smul_mul, Finset.sum_mul]
  congr 1
  refine Fintype.sum_equiv
    ((Equiv.mulLeft q0).prodCongr (Equiv.mulRight q1)) _ _ fun ⟨p0, p1⟩ => ?_
  simp only [wbOp_embedH_mul, Equiv.prodCongr_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, Prod.map_apply]

lemma embedH_mul_symProj (k d : ℕ) (p0 p1 : Equiv.Perm (Fin k)) :
    wbOp (d := d) (symDual k) (embedH k p0 p1) * symProj k d = symProj k d := by
  have h := congr_arg Matrix.conjTranspose (symProj_mul_embedH k d p0⁻¹ p1⁻¹)
  simpa [Matrix.conjTranspose_mul, symProj_herm, wbOp_conjTranspose, embedH_inv] using h

lemma symProj_sq (k d : ℕ) : symProj k d * symProj k d = symProj k d := by
  conv_lhs => rhs; unfold symProj
  rw [Matrix.mul_smul, Finset.mul_sum]
  have hsum : ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      symProj k d * wbOp (d := d) (symDual k) (embedH k p.1 p.2) =
      ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ)) • symProj k d := by
    have hconst : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        symProj k d * wbOp (d := d) (symDual k) (embedH k p.1 p.2) = symProj k d :=
      fun ⟨p0, p1⟩ => symProj_mul_embedH k d p0 p1
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ]
    push_cast; rfl
  rw [hsum, smul_smul]
  have hne : ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ)) ≠ 0 := by
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [one_div_mul_cancel hne, one_smul]

/-- Double-coset operator `T_M = scale • (P_Sym * B_π * P_Sym)` on `(ℂ^d)^{⊗ (2k+2)}`. -/
def symOp (k d : ℕ) (scale : ℚ) (π : Equiv.Perm (Fin (2 * k + 2))) :
    Matrix (Fin (2 * k + 2) → Fin d) (Fin (2 * k + 2) → Fin d) ℂ :=
  ((scale : ℚ) : ℂ) • (symProj k d * wbOp (d := d) (symDual k) π * symProj k d)

lemma symOp_conjTranspose (k d : ℕ) (scale : ℚ) (π : Equiv.Perm (Fin (2 * k + 2))) :
    (symOp k d scale π)ᴴ = symOp k d scale π⁻¹ := by
  simp only [symOp, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, symProj_herm,
    wbOp_conjTranspose, Matrix.mul_assoc, Complex.star_def, map_ratCast]

lemma symOp_mul_eq_sum_H (k d : ℕ) (s1 s2 : ℚ) (π1 π2 : Equiv.Perm (Fin (2 * k + 2))) :
    symOp k d s1 π1 * symOp k d s2 π2 =
    (((s1 * s2 / ((Nat.factorial k : ℚ) * (Nat.factorial k : ℚ)) : ℚ) : ℂ)) •
      ∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        symProj k d * (wbOp (d := d) (symDual k) π1 *
          (wbOp (d := d) (symDual k) (embedH k h.1 h.2) * wbOp (d := d) (symDual k) π2)) *
        symProj k d := by
  simp only [symOp, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hmid :
      symProj k d * wbOp (d := d) (symDual k) π1 * symProj k d *
        (symProj k d * wbOp (d := d) (symDual k) π2 * symProj k d) =
      symProj k d * (wbOp (d := d) (symDual k) π1 * symProj k d * wbOp (d := d) (symDual k) π2) *
        symProj k d := by
    calc
      symProj k d * wbOp (d := d) (symDual k) π1 * symProj k d *
          (symProj k d * wbOp (d := d) (symDual k) π2 * symProj k d)
          = symProj k d * wbOp (d := d) (symDual k) π1 * (symProj k d * symProj k d) *
              wbOp (d := d) (symDual k) π2 * symProj k d := by simp only [Matrix.mul_assoc]
      _ = symProj k d * (wbOp (d := d) (symDual k) π1 * symProj k d * wbOp (d := d) (symDual k) π2) *
            symProj k d := by rw [symProj_sq]; simp only [Matrix.mul_assoc]
  rw [hmid]
  conv_lhs =>
    arg 2; arg 1; arg 2; arg 1; rhs
    unfold symProj
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Finset.mul_sum, Finset.sum_mul,
    Matrix.mul_assoc]
  congr 1
  push_cast; ring

end SymPower

/-! ### 3. Young-Subgroup Left/Right Absorption, Partial Transpose, and Local Choi Operators -/

namespace SymPower

/-- Left multiplication of an arbitrary `wbOp` by a Young-subgroup element `embedH k p0 p1`. -/
lemma wbOp_embedH_mul_any (k d : ℕ) (p0 p1 : Equiv.Perm (Fin k))
    (π : Equiv.Perm (Fin (2 * k + 2))) :
    wbOp (d := d) (symDual k) (embedH k p0 p1) * wbOp (d := d) (symDual k) π =
    wbOp (d := d) (symDual k) (embedH k 1 p1 * π * embedH k p0 1) := by
  ext r c
  simp only [Matrix.mul_apply, wbOp, Matrix.of_apply]
  let x0 : Fin (2 * k + 2) → Fin d := fun m =>
    if h0 : m.1 < k then r ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩
    else if h1 : m.1 < 2 * k then r ⟨k + (p1 ⟨m.1 - k, by omega⟩).1, by omega⟩
    else r m
  have hx0_iff : ∀ x : Fin (2 * k + 2) → Fin d,
      (∀ m : Fin (2 * k + 2),
        (if symDual k m then x m else r m) =
        (if symDual k (embedH k p0 p1 m) then r (embedH k p0 p1 m) else x (embedH k p0 p1 m))) ↔
      x = x0 := by
    intro x
    constructor
    · intro h
      funext m
      by_cases h0 : m.1 < k
      · have hm := h ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩
        have hp : (p0⁻¹ ⟨m.1, h0⟩).1 < k := (p0⁻¹ ⟨m.1, h0⟩).2
        have hd1 : symDual k ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩ = false := by
          simp only [symDual, decide_eq_false_iff_not]; omega
        have heq : embedH k p0 p1 ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩ = m := by
          apply Fin.ext; simp [embedH, hp]
        rw [heq, hd1] at hm
        have hd2 : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [hd2] at hm
        simpa [x0, h0] using hm.symm
      · by_cases h1 : m.1 < 2 * k
        · have hm := h m
          have hd : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
          rw [symDual_embedH, hd] at hm
          simpa [x0, h0, h1, embedH] using hm
        · have hm := h m
          have hd : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
          have heq : embedH k p0 p1 m = m := by simp [embedH, h0, h1]
          rw [heq, hd] at hm
          simpa [x0, h0, h1] using hm.symm
    · rintro rfl m
      by_cases h0 : m.1 < k
      · have hp : (p0 ⟨m.1, h0⟩).1 < k := (p0 ⟨m.1, h0⟩).2
        have hd1 : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [symDual_embedH, hd1]
        simp only [Bool.false_eq_true, ↓reduceIte, x0, embedH, Equiv.coe_fn_mk, h0, hp, ↓reduceDIte]
        congr 1; apply Fin.ext; simp
      · by_cases h1 : m.1 < 2 * k
        · have hd1 : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
          rw [symDual_embedH, hd1]
          simp [x0, embedH, h0, h1]
        · have hd1 : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
          rw [symDual_embedH, hd1]
          simp [x0, embedH, h0, h1]
  have hx0_nondual : ∀ m : Fin (2 * k + 2), symDual k m = false →
      x0 m = r ((embedH k p0 1)⁻¹ m) := by
    intro m hm
    simp only [symDual, decide_eq_false_iff_not] at hm
    by_cases h0 : m.1 < k
    · simp [x0, embedH, h0]
    · have h1 : ¬ m.1 < 2 * k := by omega
      simp [x0, embedH, h0, h1]
  have hx0_dual : ∀ m : Fin (2 * k + 2), symDual k m = true →
      x0 m = r (embedH k 1 p1 m) := by
    intro m hm
    simp only [symDual, decide_eq_true_eq] at hm
    have h0 : ¬ m.1 < k := by omega
    simp [x0, embedH, h0, hm.2]
  have h1_nondual : ∀ m : Fin (2 * k + 2), symDual k m = false → embedH k 1 p1 m = m := by
    intro m hm
    simp only [symDual, decide_eq_false_iff_not] at hm
    by_cases h0 : m.1 < k
    · apply Fin.ext; simp [embedH, h0]
    · have h1 : ¬ m.1 < 2 * k := by omega
      simp [embedH, h0, h1]
  have h0_dual : ∀ m : Fin (2 * k + 2), symDual k m = true → embedH k p0 1 m = m := by
    intro m hm
    simp only [symDual, decide_eq_true_eq] at hm
    have h0 : ¬ m.1 < k := by omega
    apply Fin.ext; simp [embedH, h0, hm.2]; omega
  rw [Finset.sum_eq_single x0]
  · simp only [(hx0_iff x0).mpr rfl, implies_true, ↓reduceIte, one_mul]
    congr 1
    apply propext
    constructor
    · intro h m
      have hm := h (embedH k p0 1 m)
      have hd1 : symDual k (embedH k p0 1 m) = symDual k m := symDual_embedH k p0 1 m
      have hd2 : symDual k (embedH k 1 p1 (π (embedH k p0 1 m))) = symDual k (π (embedH k p0 1 m)) :=
        symDual_embedH k 1 p1 _
      simp only [Equiv.Perm.mul_apply, hd2]
      cases hdm : symDual k m
      · rw [hd1, hdm] at hm
        simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
        rw [hx0_nondual _ (by rw [hd1, hdm]), ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at hm
        cases hdp : symDual k (π (embedH k p0 1 m))
        · simp only [hdp, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          rw [h1_nondual _ hdp]; exact hm
        · simp only [hdp, ↓reduceIte] at hm ⊢
          rw [hx0_dual _ hdp] at hm; exact hm
      · rw [hd1, hdm] at hm
        simp only [↓reduceIte] at hm ⊢
        rw [h0_dual _ hdm] at hm ⊢
        cases hdp : symDual k (π m)
        · simp only [hdp, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          rw [h1_nondual _ hdp]; exact hm
        · simp only [hdp, ↓reduceIte] at hm ⊢
          rw [hx0_dual _ hdp] at hm; exact hm
    · intro h m
      have hm := h ((embedH k p0 1)⁻¹ m)
      have hd1 : symDual k ((embedH k p0 1)⁻¹ m) = symDual k m := by
        rw [embedH_inv]; exact symDual_embedH k p0⁻¹ 1⁻¹ m
      have hcancel : embedH k p0 1 ((embedH k p0 1)⁻¹ m) = m := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      simp only [Equiv.Perm.mul_apply, hcancel, symDual_embedH] at hm
      cases hdm : symDual k m
      · rw [hd1, hdm] at hm
        simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢
        rw [hx0_nondual _ hdm]
        cases hdp : symDual k (π m)
        · simp only [hdp, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          rw [h1_nondual _ hdp] at hm; exact hm
        · simp only [hdp, ↓reduceIte] at hm ⊢
          rw [hx0_dual _ hdp]; exact hm
      · rw [hd1, hdm] at hm
        simp only [↓reduceIte] at hm ⊢
        have h0inv : (embedH k p0 1)⁻¹ m = m := by
          have h1 : (embedH k p0 1)⁻¹ (embedH k p0 1 m) = (embedH k p0 1)⁻¹ m :=
            congrArg _ (h0_dual m hdm)
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply] at h1
          exact h1.symm
        rw [h0inv] at hm
        cases hdp : symDual k (π m)
        · simp only [hdp, Bool.false_eq_true, ↓reduceIte] at hm ⊢
          rw [h1_nondual _ hdp] at hm; exact hm
        · simp only [hdp, ↓reduceIte] at hm ⊢
          rw [hx0_dual _ hdp]; exact hm
  · intro x _ hne
    have hnot : ¬ (∀ m : Fin (2 * k + 2),
        (if symDual k m then x m else r m) =
        (if symDual k (embedH k p0 p1 m) then r (embedH k p0 p1 m) else x (embedH k p0 p1 m))) :=
      fun h => hne ((hx0_iff x).mp h)
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ x0) h

/-- Right multiplication of an arbitrary `wbOp` by a Young-subgroup element `embedH k p0 p1`. -/
lemma wbOp_mul_embedH_any (k d : ℕ) (p0 p1 : Equiv.Perm (Fin k))
    (π : Equiv.Perm (Fin (2 * k + 2))) :
    wbOp (d := d) (symDual k) π * wbOp (d := d) (symDual k) (embedH k p0 p1) =
    wbOp (d := d) (symDual k) (embedH k p0 1 * π * embedH k 1 p1) := by
  have h := congr_arg Matrix.conjTranspose (wbOp_embedH_mul_any k d p0⁻¹ p1⁻¹ π⁻¹)
  simp only [Matrix.conjTranspose_mul, wbOp_conjTranspose, embedH_inv, mul_inv_rev, inv_inv,
    inv_one, mul_assoc] at h
  exact h

/-- `symProj * wbOp π * symProj` depends only on the `H`-double coset of `π`. -/
lemma symProj_wbOp_double_coset (k d : ℕ) (p0 p1 q0 q1 : Equiv.Perm (Fin k))
    (π : Equiv.Perm (Fin (2 * k + 2))) :
    symProj k d * wbOp (d := d) (symDual k) (embedH k p0 p1 * π * embedH k q0 q1) * symProj k d =
    symProj k d * wbOp (d := d) (symDual k) π * symProj k d := by
  have hdecomp : embedH k p0 p1 * π * embedH k q0 q1 =
      embedH k 1 p1 * (embedH k p0 1 * π * embedH k 1 q1) * embedH k q0 1 := by
    have hL : embedH k p0 p1 = embedH k 1 p1 * embedH k p0 1 := by
      rw [embedH_mul, one_mul, mul_one]
    have hR : embedH k q0 q1 = embedH k 1 q1 * embedH k q0 1 := by
      rw [embedH_mul, one_mul, mul_one]
    rw [hL, hR]
    simp only [mul_assoc]
  rw [hdecomp, ← wbOp_embedH_mul_any k d q0 p1, ← wbOp_mul_embedH_any k d p0 q1]
  calc
    symProj k d * (wbOp (d := d) (symDual k) (embedH k q0 p1) *
        (wbOp (d := d) (symDual k) π * wbOp (d := d) (symDual k) (embedH k p0 q1))) * symProj k d
        = (symProj k d * wbOp (d := d) (symDual k) (embedH k q0 p1)) *
          wbOp (d := d) (symDual k) π *
          (wbOp (d := d) (symDual k) (embedH k p0 q1) * symProj k d) := by
          simp only [Matrix.mul_assoc]
    _ = symProj k d * wbOp (d := d) (symDual k) π * symProj k d := by
          rw [symProj_mul_embedH, embedH_mul_symProj]

end SymPower

/-! ### 4. Reindexing `eKFin`, `partialTransposeIn`, and Fast Alternating-Step Multiplication -/

namespace SymPower

/-- Equivalence between `((Fin k → Fin d) × (Fin k → Fin d)) × (Fin d × Fin d)` and `Fin (2k+2) → Fin d`. -/
def eK (k d : ℕ) : ((Fin k → Fin d) × (Fin k → Fin d)) × (Fin d × Fin d) ≃ (Fin (2 * k + 2) → Fin d) where
  toFun p m :=
    if h0 : m.1 < k then p.1.1 ⟨m.1, h0⟩
    else if h1 : m.1 < 2 * k then p.1.2 ⟨m.1 - k, by omega⟩
    else if m.1 = 2 * k then p.2.1
    else p.2.2
  invFun f :=
    ((fun i => f ⟨i.1, by omega⟩, fun i => f ⟨k + i.1, by omega⟩),
     (f ⟨2 * k, by omega⟩, f ⟨2 * k + 1, by omega⟩))
  left_inv := by
    rintro ⟨⟨a0, a1⟩, ⟨i0, i1⟩⟩
    ext i
    · simp [i.2]
    · have h1 : ¬ (k + i.1 < k) := by omega
      have h2 : k + i.1 < 2 * k := by have := i.2; omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg a1 (Fin.ext (by simp))
    · have h1 : ¬ (2 * k < k) := by omega
      have h2 : ¬ (2 * k < 2 * k) := by omega
      simp [h1, h2]
    · have h1 : ¬ (2 * k + 1 < k) := by omega
      have h2 : ¬ (2 * k + 1 < 2 * k) := by omega
      have h3 : ¬ (2 * k + 1 = 2 * k) := by omega
      simp [h1, h2, h3]
  right_inv f := by
    funext m
    by_cases h0 : m.1 < k
    · simp [h0]
    · by_cases h1 : m.1 < 2 * k
      · simp only [h0, h1, ↓reduceDIte]
        congr 1; apply Fin.ext; dsimp; omega
      · by_cases h2 : m.1 = 2 * k
        · simp only [h0, h1, ↓reduceDIte]
          rw [if_pos h2]; congr 1; exact Fin.ext h2.symm
        · simp only [h0, h1, ↓reduceDIte]
          rw [if_neg h2]; congr 1; apply Fin.ext; dsimp; omega

/-- Equivalence `Fin (d ^ k) ≃ (Fin k → Fin d)`. -/
def finPowEquiv (k d : ℕ) : Fin (d ^ k) ≃ (Fin k → Fin d) :=
  (Fintype.equivFinOfCardEq (by simp [Fintype.card_fun, Fintype.card_fin])).symm

/-- Reindexing equivalence `(Fin (d^k) × Fin (d^k)) × (Fin d × Fin d) ≃ (Fin (2k+2) → Fin d)`. -/
def eKFin (k d : ℕ) : (Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d) ≃ (Fin (2 * k + 2) → Fin d) :=
  (((finPowEquiv k d).prodCongr (finPowEquiv k d)).prodCongr (Equiv.refl (Fin d × Fin d))).trans (eK k d)

/-- Involution swapping block `0` (`{0..k-1}`) and block `1` (`{k..2k-1}`) while fixing `{2k, 2k+1}`. -/
def swap01Perm (k : ℕ) : Equiv.Perm (Fin (2 * k + 2)) where
  toFun m :=
    if h0 : m.1 < k then ⟨k + m.1, by omega⟩
    else if h1 : m.1 < 2 * k then ⟨m.1 - k, by omega⟩
    else m
  invFun m :=
    if h0 : m.1 < k then ⟨k + m.1, by omega⟩
    else if h1 : m.1 < 2 * k then ⟨m.1 - k, by omega⟩
    else m
  left_inv m := by
    by_cases h0 : m.1 < k
    · have h1 : ¬ (k + m.1 < k) := by omega
      have h2 : k + m.1 < 2 * k := by omega
      simp only [h0, h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp; omega
    · by_cases h1 : m.1 < 2 * k
      · have h2 : m.1 - k < k := by omega
        simp only [h0, h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      · simp [h0, h1]
  right_inv m := by
    by_cases h0 : m.1 < k
    · have h1 : ¬ (k + m.1 < k) := by omega
      have h2 : k + m.1 < 2 * k := by omega
      simp only [h0, h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp; omega
    · by_cases h1 : m.1 < 2 * k
      · have h2 : m.1 - k < k := by omega
        simp only [h0, h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp; omega
      · simp [h0, h1]

lemma swap01Perm_sq (k : ℕ) (m : Fin (2 * k + 2)) : swap01Perm k (swap01Perm k m) = m :=
  (swap01Perm k).left_inv m

/-- Equivalence swapping the two input registers `((a0, a1), (i0, i1)) ↦ ((a1, a0), (i0, i1))`. -/
def swapInEquiv (k d : ℕ) :
    ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d)) ≃
    ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d)) where
  toFun p := ((p.1.2, p.1.1), p.2)
  invFun p := ((p.1.2, p.1.1), p.2)
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl

/-- Conjugating `partialTransposeIn` by `swapInEquiv` sends `B_π` to `B_{swap01 * π * swap01}`. -/
lemma partialTransposeIn_conj_wbOp (k d : ℕ) (π : Equiv.Perm (Fin (2 * k + 2))) :
    (partialTransposeIn ((wbOp (d := d) (symDual k) π).submatrix (eKFin k d) (eKFin k d))).submatrix
      (swapInEquiv k d) (swapInEquiv k d) =
    (wbOp (d := d) (symDual k) (swap01Perm k * π * swap01Perm k)).submatrix (eKFin k d) (eKFin k d) := by
  ext ⟨⟨a0, a1⟩, ⟨i0, i1⟩⟩ ⟨⟨b0, b1⟩, ⟨j0, j1⟩⟩
  simp only [partialTransposeIn, swapInEquiv, Matrix.submatrix_apply, Equiv.coe_fn_mk,
    wbOp, Matrix.of_apply]
  congr 1
  apply propext
  set r1 := eKFin k d ((b1, b0), (i0, i1))
  set c1 := eKFin k d ((a1, a0), (j0, j1))
  set r2 := eKFin k d ((a0, a1), (i0, i1))
  set c2 := eKFin k d ((b0, b1), (j0, j1))
  have ha_eq : ∀ m : Fin (2 * k + 2),
      (if symDual k (swap01Perm k m) then c1 (swap01Perm k m) else r1 (swap01Perm k m)) =
      (if symDual k m then c2 m else r2 m) := by
    intro m
    by_cases h0 : m.1 < k
    · have hs : (swap01Perm k m).1 = k + m.1 := by simp [swap01Perm, h0]
      have hd1 : symDual k (swap01Perm k m) = true := by
        simp only [symDual, hs, decide_eq_true_eq]; omega
      have hd2 : symDual k m = false := by
        simp only [symDual, decide_eq_false_iff_not]; omega
      rw [hd1, hd2]
      have h1 : ¬ ((swap01Perm k m).1 < k) := by omega
      have h2 : (swap01Perm k m).1 < 2 * k := by omega
      simp only [↓reduceIte, Bool.false_eq_true, c1, r2, eKFin, eK, Equiv.trans_apply,
        Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, h0, h1, h2, ↓reduceDIte]
      exact congrArg (finPowEquiv k d a0) (Fin.ext (by dsimp; omega))
    · by_cases h1 : m.1 < 2 * k
      · have hs : (swap01Perm k m).1 = m.1 - k := by simp [swap01Perm, h0, h1]
        have hd1 : symDual k (swap01Perm k m) = false := by
          simp only [symDual, hs, decide_eq_false_iff_not]; omega
        have hd2 : symDual k m = true := by
          simp only [symDual, decide_eq_true_eq]; omega
        rw [hd1, hd2]
        have h2 : (swap01Perm k m).1 < k := by omega
        simp only [↓reduceIte, Bool.false_eq_true, r1, c2, eKFin, eK, Equiv.trans_apply,
          Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, h0, h1, h2, ↓reduceDIte]
        exact congrArg (finPowEquiv k d b1) (Fin.ext (by dsimp; omega))
      · have hs : swap01Perm k m = m := by simp [swap01Perm, h0, h1]
        have hd : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [hs, hd]
        simp only [Bool.false_eq_true, ↓reduceIte, r1, r2, eKFin, eK, Equiv.trans_apply,
          Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
  have hb_eq : ∀ m : Fin (2 * k + 2),
      (if symDual k (swap01Perm k m) then r1 (swap01Perm k m) else c1 (swap01Perm k m)) =
      (if symDual k m then r2 m else c2 m) := by
    intro m
    by_cases h0 : m.1 < k
    · have hs : (swap01Perm k m).1 = k + m.1 := by simp [swap01Perm, h0]
      have hd1 : symDual k (swap01Perm k m) = true := by
        simp only [symDual, hs, decide_eq_true_eq]; omega
      have hd2 : symDual k m = false := by
        simp only [symDual, decide_eq_false_iff_not]; omega
      rw [hd1, hd2]
      have h1 : ¬ ((swap01Perm k m).1 < k) := by omega
      have h2 : (swap01Perm k m).1 < 2 * k := by omega
      simp only [↓reduceIte, Bool.false_eq_true, r1, c2, eKFin, eK, Equiv.trans_apply,
        Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, h0, h1, h2, ↓reduceDIte]
      exact congrArg (finPowEquiv k d b0) (Fin.ext (by dsimp; omega))
    · by_cases h1 : m.1 < 2 * k
      · have hs : (swap01Perm k m).1 = m.1 - k := by simp [swap01Perm, h0, h1]
        have hd1 : symDual k (swap01Perm k m) = false := by
          simp only [symDual, hs, decide_eq_false_iff_not]; omega
        have hd2 : symDual k m = true := by
          simp only [symDual, decide_eq_true_eq]; omega
        rw [hd1, hd2]
        have h2 : (swap01Perm k m).1 < k := by omega
        simp only [↓reduceIte, Bool.false_eq_true, c1, r2, eKFin, eK, Equiv.trans_apply,
          Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, h0, h1, h2, ↓reduceDIte]
        exact congrArg (finPowEquiv k d a1) (Fin.ext (by dsimp; omega))
      · have hs : swap01Perm k m = m := by simp [swap01Perm, h0, h1]
        have hd : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [hs, hd]
        simp only [Bool.false_eq_true, ↓reduceIte, c1, c2, eKFin, eK, Equiv.trans_apply,
          Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, Equiv.coe_fn_mk, h0, h1, ↓reduceDIte]
  constructor
  · intro h m
    have hm := h (swap01Perm k m)
    rw [ha_eq m] at hm
    have hbm := hb_eq (swap01Perm k (π (swap01Perm k m)))
    rw [swap01Perm_sq] at hbm
    simp only [Equiv.Perm.mul_apply]
    rw [hbm] at hm
    exact hm
  · intro h m
    have hm := h (swap01Perm k m)
    simp only [Equiv.Perm.mul_apply, swap01Perm_sq] at hm
    have ham := ha_eq (swap01Perm k m)
    rw [swap01Perm_sq] at ham
    have hbm := hb_eq (swap01Perm k (π m))
    rw [swap01Perm_sq] at hbm
    rw [← ham, ← hbm] at hm
    exact hm

lemma partialTransposeIn_posSemidef_of_conj {k d : ℕ}
    (Q : Matrix ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d))
                ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d)) ℂ)
    (h : ((partialTransposeIn Q).submatrix (swapInEquiv k d) (swapInEquiv k d)).PosSemidef) :
    (partialTransposeIn Q).PosSemidef := by
  have heq : partialTransposeIn Q =
      ((partialTransposeIn Q).submatrix (swapInEquiv k d) (swapInEquiv k d)).submatrix
        (swapInEquiv k d).symm (swapInEquiv k d).symm := by
    ext i j; simp
  rw [heq]
  exact h.submatrix _

end SymPower

/-! ### 5. Local Symmetric-Power Choi Matrices `symJL`, `symJM` and Positivity -/

namespace SymPower

lemma partialTransposeIn_conj_symOp (k d : ℕ) (scale : ℚ) (π : Equiv.Perm (Fin (2 * k + 2))) :
    (partialTransposeIn ((symOp k d scale π).submatrix (eKFin k d) (eKFin k d))).submatrix
      (swapInEquiv k d) (swapInEquiv k d) =
    (symOp k d scale (swap01Perm k * π * swap01Perm k)).submatrix (eKFin k d) (eKFin k d) := by
  have hsymProj_expand : ∀ (σ : Equiv.Perm (Fin (2 * k + 2))),
      symOp k d scale σ =
      (((scale / (((Nat.factorial k : ℚ) * (Nat.factorial k : ℚ)) ^ 2) : ℚ) : ℂ)) •
        ∑ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
            wbOp (d := d) (symDual k) (embedH k q.1 p.2 * σ * embedH k p.1 q.2) := by
    intro σ
    simp only [symOp, symProj, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    congr 1
    · push_cast; ring
    · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [wbOp_embedH_mul_any, wbOp_mul_embedH_any]
      congr 1
      have hL : embedH k q.1 1 * embedH k 1 p.2 = embedH k q.1 p.2 := by
        rw [embedH_mul, mul_one, one_mul]
      have hR : embedH k p.1 1 * embedH k 1 q.2 = embedH k p.1 q.2 := by
        rw [embedH_mul, mul_one, one_mul]
      calc
        embedH k q.1 1 * (embedH k 1 p.2 * σ * embedH k p.1 1) * embedH k 1 q.2
            = (embedH k q.1 1 * embedH k 1 p.2) * σ * (embedH k p.1 1 * embedH k 1 q.2) := by
              simp only [mul_assoc]
        _ = embedH k q.1 p.2 * σ * embedH k p.1 q.2 := by rw [hL, hR]
  have hswap_embedH : ∀ (p0 p1 : Equiv.Perm (Fin k)),
      swap01Perm k * embedH k p0 p1 * swap01Perm k = embedH k p1 p0 := by
    intro p0 p1
    ext m
    simp only [Equiv.Perm.mul_apply, swap01Perm, embedH, Equiv.coe_fn_mk]
    by_cases h0 : m.1 < k
    · have h1 : ¬ (k + m.1 < k) := by omega
      have h2 : k + m.1 < 2 * k := by omega
      have hp1 : ¬ (k + (p1 ⟨k + m.1 - k, by omega⟩).1 < k) := by omega
      have hp2 : k + (p1 ⟨k + m.1 - k, by omega⟩).1 < 2 * k := by
        have := (p1 ⟨k + m.1 - k, by omega⟩).2; omega
      simp only [h0, h1, h2, hp1, hp2, ↓reduceDIte]
      have hsub : (⟨k + m.1 - k, by omega⟩ : Fin k) = ⟨m.1, h0⟩ := Fin.ext (by dsimp; omega)
      simp only [hsub]; omega
    · by_cases h1 : m.1 < 2 * k
      · have h2 : m.1 - k < k := by omega
        have hp : (p0 ⟨m.1 - k, h2⟩).1 < k := (p0 ⟨m.1 - k, h2⟩).2
        simp only [h0, h1, h2, hp, ↓reduceDIte]
      · simp [h0, h1]
  have hlin : ∀ (c : ℂ) (M : Matrix ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d))
      ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d)) ℂ),
      (partialTransposeIn (c • M)).submatrix (swapInEquiv k d) (swapInEquiv k d) =
      c • ((partialTransposeIn M).submatrix (swapInEquiv k d) (swapInEquiv k d)) := by
    intro c M; ext i j; simp [partialTransposeIn]
  have hsum_lin : ∀ {α : Type*} (s : Finset α)
      (f : α → Matrix ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d))
        ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d)) ℂ),
      (partialTransposeIn (∑ x ∈ s, f x)).submatrix (swapInEquiv k d) (swapInEquiv k d) =
      ∑ x ∈ s, (partialTransposeIn (f x)).submatrix (swapInEquiv k d) (swapInEquiv k d) := by
    intro α s f; ext i j; simp [partialTransposeIn, Matrix.sum_apply]
  have hsub_sum : ∀ {α : Type*} (s : Finset α)
      (f : α → Matrix (Fin (2 * k + 2) → Fin d) (Fin (2 * k + 2) → Fin d) ℂ),
      (∑ x ∈ s, f x).submatrix (eKFin k d) (eKFin k d) =
      ∑ x ∈ s, (f x).submatrix (eKFin k d) (eKFin k d) := by
    intro α s f; ext i j; simp [Matrix.sum_apply]
  rw [hsymProj_expand π, hsymProj_expand (swap01Perm k * π * swap01Perm k)]
  simp only [Matrix.submatrix_smul, hsub_sum, hlin, hsum_lin]
  refine congrArg (fun M : Matrix ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d)) ((Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d)) ℂ =>
    (((scale / (((Nat.factorial k : ℚ) * (Nat.factorial k : ℚ)) ^ 2) : ℚ) : ℂ)) • M) ?_
  refine Fintype.sum_equiv (Equiv.prodComm (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)))
    (fun p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
      ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        (partialTransposeIn ((wbOp (d := d) (symDual k) (embedH k q.1 p.2 * π * embedH k p.1 q.2)).submatrix (eKFin k d) (eKFin k d))).submatrix (swapInEquiv k d) (swapInEquiv k d))
    (fun p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
      ∑ q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        (wbOp (d := d) (symDual k) (embedH k q.1 p.2 * (swap01Perm k * π * swap01Perm k) * embedH k p.1 q.2)).submatrix (eKFin k d) (eKFin k d))
    fun p => ?_
  refine Fintype.sum_equiv (Equiv.prodComm (Equiv.Perm (Fin k)) (Equiv.Perm (Fin k)))
    (fun q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
      (partialTransposeIn ((wbOp (d := d) (symDual k) (embedH k q.1 p.2 * π * embedH k p.1 q.2)).submatrix (eKFin k d) (eKFin k d))).submatrix (swapInEquiv k d) (swapInEquiv k d))
    (fun q : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
      (wbOp (d := d) (symDual k) (embedH k q.1 (Equiv.prodComm _ _ p).2 * (swap01Perm k * π * swap01Perm k) * embedH k (Equiv.prodComm _ _ p).1 q.2)).submatrix (eKFin k d) (eKFin k d))
    fun q => ?_
  rw [partialTransposeIn_conj_wbOp]
  congr 2
  have hsq : swap01Perm k * swap01Perm k = 1 := by ext m; exact swap01Perm_sq k m
  calc
    swap01Perm k * (embedH k q.1 p.2 * π * embedH k p.1 q.2) * swap01Perm k
        = (swap01Perm k * embedH k q.1 p.2 * swap01Perm k) *
          (swap01Perm k * π * swap01Perm k) *
          (swap01Perm k * embedH k p.1 q.2 * swap01Perm k) := by
          simp only [mul_assoc]
          rw [← mul_assoc (swap01Perm k) (swap01Perm k), hsq, one_mul,
              ← mul_assoc (swap01Perm k) (swap01Perm k), hsq, one_mul]
    _ = embedH k p.2 q.1 * (swap01Perm k * π * swap01Perm k) * embedH k q.2 p.1 := by
          rw [hswap_embedH, hswap_embedH]
    _ = embedH k (Equiv.prodComm _ _ q).1 (Equiv.prodComm _ _ p).2 *
          (swap01Perm k * π * swap01Perm k) *
          embedH k (Equiv.prodComm _ _ p).1 (Equiv.prodComm _ _ q).2 := rfl

end SymPower

/-! ### 6. Fast O(n) Alternating-Step Walled Brauer Multiplication Witness -/

/-- Deterministic `π`-edge involution on `WBVert n = Fin 3 × Fin n`. -/
def wbStep1 {n : ℕ} (dual : Fin n → Bool) (π : Equiv.Perm (Fin n)) : WBVert n → WBVert n
  | (⟨0, _⟩, m) => if dual m then (if dual (π⁻¹ m) then (2, π⁻¹ m) else (0, π⁻¹ m))
                   else (if dual (π m) then (0, π m) else (2, π m))
  | (⟨1, _⟩, m) => (1, m)
  | (⟨2, _⟩, m) => if dual m then (if dual (π m) then (0, π m) else (2, π m))
                   else (if dual (π⁻¹ m) then (2, π⁻¹ m) else (0, π⁻¹ m))

/-- Deterministic `σ`-edge involution on `WBVert n = Fin 3 × Fin n`. -/
def wbStep2 {n : ℕ} (dual : Fin n → Bool) (σ : Equiv.Perm (Fin n)) : WBVert n → WBVert n
  | (⟨0, _⟩, m) => (0, m)
  | (⟨1, _⟩, m) => if dual m then (if dual (σ m) then (2, σ m) else (1, σ m))
                   else (if dual (σ⁻¹ m) then (1, σ⁻¹ m) else (2, σ⁻¹ m))
  | (⟨2, _⟩, m) => if dual m then (if dual (σ⁻¹ m) then (1, σ⁻¹ m) else (2, σ⁻¹ m))
                   else (if dual (σ m) then (2, σ m) else (1, σ m))

lemma wbStep1_eqv {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) (v : WBVert n) :
    Relation.EqvGen (wbAdj dual π σ) v (wbStep1 dual π v) := by
  rcases v with ⟨k, m⟩
  fin_cases k
  · change Relation.EqvGen (wbAdj dual π σ) (0, m) (wbStep1 dual π (0, m))
    cases hd : dual m
    · apply Relation.EqvGen.rel
      left; refine ⟨m, Or.inl ⟨by simp [hd], by simp [wbStep1, hd]⟩⟩
    · apply Relation.EqvGen.rel
      left; refine ⟨π⁻¹ m, Or.inr ⟨by simp [wbStep1, hd], by simp [hd]⟩⟩
  · exact Relation.EqvGen.refl _
  · change Relation.EqvGen (wbAdj dual π σ) (2, m) (wbStep1 dual π (2, m))
    cases hd : dual m
    · apply Relation.EqvGen.rel
      left; refine ⟨π⁻¹ m, Or.inr ⟨by simp [wbStep1, hd], by simp [hd]⟩⟩
    · apply Relation.EqvGen.rel
      left; refine ⟨m, Or.inl ⟨by simp [hd], by simp [wbStep1, hd]⟩⟩

lemma wbStep2_eqv {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) (v : WBVert n) :
    Relation.EqvGen (wbAdj dual π σ) v (wbStep2 dual σ v) := by
  rcases v with ⟨k, m⟩
  fin_cases k
  · exact Relation.EqvGen.refl _
  · change Relation.EqvGen (wbAdj dual π σ) (1, m) (wbStep2 dual σ (1, m))
    cases hd : dual m
    · apply Relation.EqvGen.rel
      right; refine ⟨σ⁻¹ m, Or.inr ⟨by simp [wbStep2, hd], by simp [hd]⟩⟩
    · apply Relation.EqvGen.rel
      right; refine ⟨m, Or.inl ⟨by simp [hd], by simp [wbStep2, hd]⟩⟩
  · change Relation.EqvGen (wbAdj dual π σ) (2, m) (wbStep2 dual σ (2, m))
    cases hd : dual m
    · apply Relation.EqvGen.rel
      right; refine ⟨m, Or.inl ⟨by simp [hd], by simp [wbStep2, hd]⟩⟩
    · apply Relation.EqvGen.rel
      right; refine ⟨σ⁻¹ m, Or.inr ⟨by simp [wbStep2, hd], by simp [hd]⟩⟩

/-- Alternating walk from `v` for `t` steps, starting with `wbStep2` if `use2` else `wbStep1`. -/
def wbWalkReachesAux {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ℕ → Bool → WBVert n → WBVert n → Bool
  | 0, _, u, target => u == target
  | fuel + 1, use2, u, target =>
      (u == target) ||
      wbWalkReachesAux dual π σ fuel (!use2) (if use2 then wbStep2 dual σ u else wbStep1 dual π u) target

/-- O(n) deterministic reachability along alternating `wbStep1`/`wbStep2` walks. -/
def wbWalkReaches {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n))
    (fuel : ℕ) (u target : WBVert n) : Bool :=
  wbWalkReachesAux dual π σ fuel false u target || wbWalkReachesAux dual π σ fuel true u target

lemma wbWalkReachesAux_sound {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ∀ (fuel : ℕ) (use2 : Bool) (u target : WBVert n),
      wbWalkReachesAux dual π σ fuel use2 u target = true →
      Relation.EqvGen (wbAdj dual π σ) u target := by
  intro fuel
  induction fuel with
  | zero =>
    intro use2 u target h
    simp only [wbWalkReachesAux, beq_iff_eq] at h
    subst h; exact Relation.EqvGen.refl u
  | succ fuel ih =>
    intro use2 u target h
    simp only [wbWalkReachesAux, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | hrec
    · exact Relation.EqvGen.refl u
    · have hstep : Relation.EqvGen (wbAdj dual π σ) u (if use2 then wbStep2 dual σ u else wbStep1 dual π u) := by
        cases use2
        · exact wbStep1_eqv dual π σ u
        · exact wbStep2_eqv dual π σ u
      exact Relation.EqvGen.trans _ _ _ hstep (ih (!use2) _ target hrec)

lemma wbWalkReaches_sound {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n))
    (fuel : ℕ) (u target : WBVert n) (h : wbWalkReaches dual π σ fuel u target = true) :
    Relation.EqvGen (wbAdj dual π σ) u target := by
  simp only [wbWalkReaches, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact wbWalkReachesAux_sound dual π σ fuel false u target h1
  · exact wbWalkReachesAux_sound dual π σ fuel true u target h2

/-- **Fast O(n) Walled Brauer Multiplication Law** (uses deterministic alternating walks
instead of BFS, ~100x faster in the kernel for `n = 6, 8`). -/
lemma wbOp_mul_of_fast_witness {d n L : ℕ} (fuel : ℕ) (dual : Fin n → Bool)
    (π σ τ : Equiv.Perm (Fin n))
    (label : WBVert n → Fin (n + L))
    (loopRep : Fin L → Fin n)
    (h_aout : ∀ m : Fin n, label (wbAOut dual m) = ⟨m.1, by omega⟩)
    (h_bout : ∀ m : Fin n, label (wbBOut dual (τ m)) = ⟨m.1, by omega⟩)
    (h_loop : ∀ ℓ : Fin L, label (2, loopRep ℓ) = ⟨n + ℓ.1, by omega⟩)
    (h_pi : ∀ m : Fin n,
      label (if dual m then (2, m) else (0, m)) =
      label (if dual (π m) then (0, π m) else (2, π m)))
    (h_sigma : ∀ m : Fin n,
      label (if dual m then (1, m) else (2, m)) =
      label (if dual (σ m) then (2, σ m) else (1, σ m)))
    (h_reach_tau : ∀ m : Fin n,
      wbWalkReaches dual π σ fuel (wbAOut dual m) (wbBOut dual (τ m)) = true)
    (h_reach_x : ∀ m : Fin n,
      wbWalkReaches dual π σ fuel (2, m) (wbCanonVert dual loopRep (label (2, m))) = true) :
    wbOp (d := d) dual π * wbOp (d := d) dual σ = (d : ℂ) ^ L • wbOp (d := d) dual τ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, wbOp, Matrix.of_apply]
  let P (x : Fin n → Fin d) : Prop :=
    (∀ m : Fin n, (if dual m then x m else r m) = (if dual (π m) then r (π m) else x (π m))) ∧
    (∀ m : Fin n, (if dual m then c m else x m) = (if dual (σ m) then x (σ m) else c (σ m)))
  have hsum_card :
      ∑ x : Fin n → Fin d,
        (if ∀ m : Fin n, (if dual m then x m else r m) = (if dual (π m) then r (π m) else x (π m))
          then (1 : ℂ) else 0) *
        (if ∀ m : Fin n, (if dual m then c m else x m) = (if dual (σ m) then x (σ m) else c (σ m))
          then (1 : ℂ) else 0) =
      ((Finset.univ.filter P).card : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    congr 1; ext x
    by_cases h1 : ∀ m : Fin n, (if dual m then x m else r m) = (if dual (π m) then r (π m) else x (π m))
    · by_cases h2 : ∀ m : Fin n, (if dual m then c m else x m) = (if dual (σ m) then x (σ m) else c (σ m))
      · simp [P, h1, h2]
      · simp [P, h1, h2]
    · simp [P, h1]
  rw [hsum_card]
  by_cases hτ : ∀ m : Fin n,
      (if dual m then c m else r m) = (if dual (τ m) then r (τ m) else c (τ m))
  · simp only [hτ, ↓reduceIte, mul_one]
    let evalComp (lv : Fin L → Fin d) (k : Fin (n + L)) : Fin d :=
      if h : k.1 < n then (if dual ⟨k.1, h⟩ then c ⟨k.1, h⟩ else r ⟨k.1, h⟩)
      else lv ⟨k.1 - n, by omega⟩
    let mkX (lv : Fin L → Fin d) : Fin n → Fin d := fun m => evalComp lv (label (2, m))
    have hcard : (Finset.univ.filter P).card = Fintype.card (Fin L → Fin d) := by
      refine Finset.card_bij (fun x _ ℓ => x (loopRep ℓ)) ?_ ?_ ?_
      · intro x _; exact Finset.mem_univ _
      · intro x hx y hy hxy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
        funext m
        have hxm := wbEvalVert_eq_of_eqv dual π σ r c x hx.1 hx.2
          (wbWalkReaches_sound dual π σ fuel _ _ (h_reach_x m))
        have hym := wbEvalVert_eq_of_eqv dual π σ r c y hy.1 hy.2
          (wbWalkReaches_sound dual π σ fuel _ _ (h_reach_x m))
        change wbEvalVert r c x (2, m) = wbEvalVert r c y (2, m)
        rw [hxm, hym]
        simp only [wbCanonVert]
        split_ifs with hlt
        · rw [wbEvalVert_wbAOut, wbEvalVert_wbAOut]
        · exact congr_fun hxy ⟨(label (2, m)).1 - n, by omega⟩
      · intro lv _
        refine ⟨mkX lv, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hval : ∀ v : WBVert n, wbEvalVert r c (mkX lv) v = evalComp lv (label v) := by
            rintro ⟨k, m⟩
            fin_cases k
            · change wbEvalVert r c (mkX lv) (0, m) = evalComp lv (label (0, m))
              by_cases hd : dual m
              · have h1 := h_bout (τ⁻¹ m)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
                have hbo : wbBOut dual m = (0, m) := by simp [wbBOut, hd]
                rw [hbo] at h1; rw [h1]
                simp only [wbEvalVert, evalComp, (τ.symm m).isLt, ↓reduceDIte]
                have hτm := hτ (τ⁻¹ m)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hτm
                simp [hd] at hτm; exact hτm.symm
              · have hao : wbAOut dual m = (0, m) := by simp [wbAOut, hd]
                have h1 := h_aout m; rw [hao] at h1; rw [h1]
                simp [wbEvalVert, evalComp, hd]
            · change wbEvalVert r c (mkX lv) (1, m) = evalComp lv (label (1, m))
              by_cases hd : dual m
              · have hao : wbAOut dual m = (1, m) := by simp [wbAOut, hd]
                have h1 := h_aout m; rw [hao] at h1; rw [h1]
                simp [wbEvalVert, evalComp, hd]
              · have h1 := h_bout (τ⁻¹ m)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
                have hbo : wbBOut dual m = (1, m) := by simp [wbBOut, hd]
                rw [hbo] at h1; rw [h1]
                simp only [wbEvalVert, evalComp, (τ.symm m).isLt, ↓reduceDIte]
                have hτm := hτ (τ⁻¹ m)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hτm
                simp [hd] at hτm; exact hτm.symm
            · rfl
          constructor
          · intro m
            have h1 := hval (if dual m then (2, m) else (0, m))
            have h2 := hval (if dual (π m) then (0, π m) else (2, π m))
            have he : wbEvalVert r c (mkX lv) (if dual m then (2, m) else (0, m)) =
                wbEvalVert r c (mkX lv) (if dual (π m) then (0, π m) else (2, π m)) := by
              rw [h1, h2, h_pi m]
            cases hd1 : dual m <;> cases hd2 : dual (π m) <;> simp_all [wbEvalVert]
          · intro m
            have h1 := hval (if dual m then (1, m) else (2, m))
            have h2 := hval (if dual (σ m) then (2, σ m) else (1, σ m))
            have he : wbEvalVert r c (mkX lv) (if dual m then (1, m) else (2, m)) =
                wbEvalVert r c (mkX lv) (if dual (σ m) then (2, σ m) else (1, σ m)) := by
              rw [h1, h2, h_sigma m]
            cases hd1 : dual m <;> cases hd2 : dual (σ m) <;> simp_all [wbEvalVert]
        · funext ℓ
          simp only [mkX, h_loop ℓ, evalComp]
          rw [dif_neg (by omega)]
          exact congr_arg lv (Fin.ext (by simp))
    rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast; simp
  · simp only [hτ, ↓reduceIte, mul_zero]
    have hempty : Finset.univ.filter P = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hτ
      intro m
      have he := wbEvalVert_eq_of_eqv dual π σ r c x hx.1 hx.2
        (wbWalkReaches_sound dual π σ fuel _ _ (h_reach_tau m))
      cases hd1 : dual m <;> cases hd2 : dual (τ m) <;> simp_all [wbAOut, wbBOut, wbEvalVert]
    rw [hempty]; simp

/-! ### 7. Local Symmetric-Power Choi Operators `symJL`, `symJM` and Positivity -/

namespace SymPower

/-- Single-copy symmetrization projection `P_Sym^{(k)}` on `Fin k → Fin d`. -/
def symProjSingle (k d : ℕ) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
  ((1 / (Nat.factorial k : ℂ)) : ℂ) •
    ∑ p : Equiv.Perm (Fin k),
      Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (p i) then (1 : ℂ) else 0

lemma symProjSingle_herm (k d : ℕ) : (symProjSingle k d)ᴴ = symProjSingle k d := by
  simp only [symProjSingle, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hsc : star (1 / (Nat.factorial k : ℂ)) = 1 / (Nat.factorial k : ℂ) := by
    simp [Complex.star_def]
  rw [hsc]; congr 1
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun p => ?_
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Equiv.inv_apply]
  have hiff : (∀ i : Fin k, y i = x (p i)) ↔ (∀ i : Fin k, x i = y (p⁻¹ i)) := by
    constructor
    · intro h i; have hi := h (p⁻¹ i); simpa using hi.symm
    · intro h i; have hi := h (p i); simpa using hi.symm
  by_cases h1 : ∀ i : Fin k, y i = x (p i)
  · rw [if_pos h1, if_pos (hiff.mp h1), star_one]
  · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h)), star_zero]

lemma symProjSingle_sq (k d : ℕ) : symProjSingle k d * symProjSingle k d = symProjSingle k d := by
  have hperm_mul : ∀ (p q : Equiv.Perm (Fin k)),
      (Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (p i) then (1 : ℂ) else 0) *
      (Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (q i) then (1 : ℂ) else 0) =
      Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y ((q * p) i) then (1 : ℂ) else 0 := by
    intro p q; ext x y
    simp only [Matrix.mul_apply, Matrix.of_apply]
    let z0 : Fin k → Fin d := fun j => x (p⁻¹ j)
    rw [Finset.sum_eq_single z0]
    · have hz : ∀ i : Fin k, x i = z0 (p i) := fun i => by simp [z0]
      simp only [hz, implies_true, ↓reduceIte, one_mul]
      congr 1; apply propext
      constructor
      · intro h i; have hi := h (p i); simpa [z0, Equiv.Perm.mul_apply] using hi
      · intro h i; have hi := h (p⁻¹ i); simpa [z0, Equiv.Perm.mul_apply] using hi
    · intro z _ hne
      have hnot : ¬ ∀ i : Fin k, x i = z (p i) := by
        intro h; apply hne; funext j; have hj := h (p⁻¹ j); simpa [z0] using hj.symm
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ z0) h
  simp only [symProjSingle, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hsum : ∑ p : Equiv.Perm (Fin k), ∑ q : Equiv.Perm (Fin k),
      (Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (p i) then (1 : ℂ) else 0) *
      (Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (q i) then (1 : ℂ) else 0) =
      (Nat.factorial k : ℂ) • ∑ r : Equiv.Perm (Fin k),
        Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (r i) then (1 : ℂ) else 0 := by
    have hinner : ∀ p : Equiv.Perm (Fin k),
        ∑ q : Equiv.Perm (Fin k),
          (Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (p i) then (1 : ℂ) else 0) *
          (Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (q i) then (1 : ℂ) else 0) =
        ∑ r : Equiv.Perm (Fin k),
          Matrix.of fun (x y : Fin k → Fin d) => if ∀ i : Fin k, x i = y (r i) then (1 : ℂ) else 0 := by
      intro p
      refine Fintype.sum_equiv (Equiv.mulRight p) _ _ fun q => hperm_mul p q
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, smul_smul]
  congr 1
  have hne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hne]

/-- Reindexing equivalence `((Fin k → Fin d) × Fin d) ≃ (Fin (k + 1) → Fin d)`. -/
def snocEquiv (k d : ℕ) : ((Fin k → Fin d) × Fin d) ≃ (Fin (k + 1) → Fin d) where
  toFun p i := if h : i.1 < k then p.1 ⟨i.1, h⟩ else p.2
  invFun f := (fun i => f ⟨i.1, by omega⟩, f ⟨k, by omega⟩)
  left_inv := by
    rintro ⟨x, a⟩; ext i
    · simp [i.2]
    · simp
  right_inv f := by
    funext i
    by_cases h : i.1 < k
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact congrArg f (Fin.ext (by dsimp; omega))

/-- Projection onto `Sym^{k+1}(ℂ^d)` inside `(Fin k → Fin d) × Fin d`. -/
def symProjNext (k d : ℕ) : Matrix ((Fin k → Fin d) × Fin d) ((Fin k → Fin d) × Fin d) ℂ :=
  (symProjSingle (k + 1) d).submatrix (snocEquiv k d) (snocEquiv k d)

lemma submatrix_mul_equiv_eq {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A B : Matrix β β ℂ) :
    A.submatrix e e * B.submatrix e e = (A * B).submatrix e e := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

lemma symProjNext_herm (k d : ℕ) : (symProjNext k d)ᴴ = symProjNext k d := by
  ext i j
  have h := congr_fun (congr_fun (symProjSingle_herm (k + 1) d) (snocEquiv k d i)) (snocEquiv k d j)
  simpa [symProjNext, Matrix.conjTranspose_apply] using h

lemma symProjNext_sq (k d : ℕ) : symProjNext k d * symProjNext k d = symProjNext k d := by
  simp only [symProjNext, submatrix_mul_equiv_eq, symProjSingle_sq]

lemma symProjNext_mul_kron (k d : ℕ) :
    symProjNext k d * kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ) = symProjNext k d := by
  have hkron_eq : kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ) =
      (((1 / (Nat.factorial k : ℂ)) : ℂ) •
        ∑ p : Equiv.Perm (Fin k),
          Matrix.of fun (x y : Fin (k + 1) → Fin d) =>
            if ∀ i : Fin (k + 1), x i = y ((if h : i.1 < k then ⟨(p ⟨i.1, h⟩).1, by omega⟩ else i))
            then (1 : ℂ) else 0).submatrix (snocEquiv k d) (snocEquiv k d) := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [kronMat, symProjSingle, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, Matrix.one_apply, smul_eq_mul, snocEquiv, Equiv.coe_fn_mk]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have hiff :
        ((∀ i : Fin k, x i = y (p i)) ∧ a = b) ↔
        (∀ i : Fin (k + 1),
          (if h : i.1 < k then x ⟨i.1, h⟩ else a) =
          (if h : (if h' : i.1 < k then (⟨(p ⟨i.1, h'⟩).1, by omega⟩ : Fin (k + 1)) else i).1 < k
           then y ⟨(if h' : i.1 < k then (⟨(p ⟨i.1, h'⟩).1, by omega⟩ : Fin (k + 1)) else i).1, h⟩
           else b)) := by
      constructor
      · rintro ⟨hx, rfl⟩ i
        by_cases h : i.1 < k
        · have hp : (p ⟨i.1, h⟩).1 < k := (p ⟨i.1, h⟩).2
          simp [h, hp, hx]
        · simp [h]
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · have hi := h ⟨i.1, by omega⟩
          have hp : (p i).1 < k := (p i).2
          simpa [i.2, hp] using hi
        · have hk := h ⟨k, by omega⟩
          simpa using hk
    by_cases h1 : ∀ i : Fin k, x i = y (p i)
    · by_cases h2 : a = b
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩), mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1), zero_mul]
  rw [hkron_eq, symProjNext, submatrix_mul_equiv_eq]
  congr 1
  simp only [Matrix.mul_smul, Finset.mul_sum]
  have heach : ∀ p : Equiv.Perm (Fin k),
      symProjSingle (k + 1) d *
        (Matrix.of fun (x y : Fin (k + 1) → Fin d) =>
          if ∀ i : Fin (k + 1), x i = y (if h : i.1 < k then ⟨(p ⟨i.1, h⟩).1, by omega⟩ else i)
          then (1 : ℂ) else 0) =
      symProjSingle (k + 1) d := by
    intro p
    let pExt : Equiv.Perm (Fin (k + 1)) :=
      { toFun := fun i => if h : i.1 < k then ⟨(p ⟨i.1, h⟩).1, by omega⟩ else i
        invFun := fun i => if h : i.1 < k then ⟨(p⁻¹ ⟨i.1, h⟩).1, by omega⟩ else i
        left_inv := fun i => by
          by_cases h : i.1 < k
          · have hp := (p ⟨i.1, h⟩).2; simp [h, hp]
          · simp [h]
        right_inv := fun i => by
          by_cases h : i.1 < k
          · have hp := (p⁻¹ ⟨i.1, h⟩).2; simp [h, hp]
          · simp [h] }
    have hmul : ∀ q : Equiv.Perm (Fin (k + 1)),
        (Matrix.of fun (x y : Fin (k + 1) → Fin d) => if ∀ i, x i = y (q i) then (1 : ℂ) else 0) *
        (Matrix.of fun (x y : Fin (k + 1) → Fin d) => if ∀ i, x i = y (pExt i) then (1 : ℂ) else 0) =
        Matrix.of fun (x y : Fin (k + 1) → Fin d) => if ∀ i, x i = y ((pExt * q) i) then (1 : ℂ) else 0 := by
      intro q; ext x y
      simp only [Matrix.mul_apply, Matrix.of_apply]
      let z0 : Fin (k + 1) → Fin d := fun j => x (q⁻¹ j)
      rw [Finset.sum_eq_single z0]
      · have hz : ∀ i, x i = z0 (q i) := fun i => by simp [z0]
        simp only [hz, implies_true, ↓reduceIte, one_mul]
        congr 1; apply propext
        constructor
        · intro h i; have hi := h (q i); simpa [z0, Equiv.Perm.mul_apply] using hi
        · intro h i; have hi := h (q⁻¹ i); simpa [z0, Equiv.Perm.mul_apply] using hi
      · intro z _ hne
        have hnot : ¬ ∀ i, x i = z (q i) := by
          intro h; apply hne; funext j; have hj := h (q⁻¹ j); simpa [z0] using hj.symm
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ z0) h
    simp only [symProjSingle, Matrix.smul_mul, Finset.sum_mul]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft pExt) _ _ fun q => hmul q
  simp_rw [heach]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [one_div_mul_cancel hne, one_smul]

/-- Core rank-`d^{k-1}` PSD operator `|Φ⁺⟩⟨Φ⁺|_0 ⊗ I_{1..k-1}` on `(Fin k → Fin d) × Fin d`. -/
def eContraCore (k d : ℕ) (hk : 0 < k) :
    Matrix ((Fin k → Fin d) × Fin d) ((Fin k → Fin d) × Fin d) ℂ :=
  let col : Matrix (Fin (k - 1) → Fin d) ((Fin k → Fin d) × Fin d) ℂ :=
    Matrix.of fun w p =>
      if p.1 ⟨0, hk⟩ = p.2 ∧ (∀ j : Fin (k - 1), p.1 ⟨j.1 + 1, by omega⟩ = w j) then 1 else 0
  colᴴ * col

lemma eContraCore_posSemidef (k d : ℕ) (hk : 0 < k) : (eContraCore k d hk).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

/-- Local left channel Choi matrix `J_L(l1)` on `Fin (d^k) × Fin d`. -/
def symJL (k d : ℕ) (l1 : ℚ) : Matrix (Fin (d ^ k) × Fin d) (Fin (d ^ k) × Fin d) ℂ :=
  let P0 := kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)
  let P1 := symProjNext k d
  (((l1 : ℚ) : ℂ) • P1 + (P0 - P1)).submatrix
    (Prod.map (finPowEquiv k d) id) (Prod.map (finPowEquiv k d) id)

/-- Local right channel Choi matrix `J_M(m1)` on `Fin (d^k) × Fin d`. -/
def symJM (k d : ℕ) (hk : 0 < k) (m1 : ℚ) : Matrix (Fin (d ^ k) × Fin d) (Fin (d ^ k) × Fin d) ℂ :=
  let P0 := kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)
  let E := (k : ℂ) • (P0 * eContraCore k d hk * P0)
  (((m1 : ℚ) : ℂ) • P0 + (((1 - m1) / ((d + k - 1 : ℕ) : ℚ) : ℚ) : ℂ) • E).submatrix
    (Prod.map (finPowEquiv k d) id) (Prod.map (finPowEquiv k d) id)

lemma symJL_posSemidef (k d : ℕ) (l1 : ℚ) (hl1 : 0 ≤ l1) : (symJL k d l1).PosSemidef := by
  let P0 := kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)
  let P1 := symProjNext k d
  have hP0_h : P0ᴴ = P0 := by
    simp only [P0, kronMat_conjTranspose, symProjSingle_herm, Matrix.conjTranspose_one]
  have hP0_sq : P0 * P0 = P0 := by
    simp only [P0, kronMat_mul, symProjSingle_sq, Matrix.one_mul]
  have hP1_h : P1ᴴ = P1 := symProjNext_herm k d
  have hP1_sq : P1 * P1 = P1 := symProjNext_sq k d
  have hP1P0 : P1 * P0 = P1 := symProjNext_mul_kron k d
  have hP0P1 : P0 * P1 = P1 := by
    have := congr_arg Matrix.conjTranspose hP1P0
    simpa [Matrix.conjTranspose_mul, hP0_h, hP1_h] using this
  have hP1_psd : P1.PosSemidef := by
    have h : P1 = P1ᴴ * P1 := by rw [hP1_h, hP1_sq]
    rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self P1
  have hhook_psd : (P0 - P1).PosSemidef := by
    have hsq : (P0 - P1)ᴴ * (P0 - P1) = P0 - P1 := by
      rw [Matrix.conjTranspose_sub, hP0_h, hP1_h, sub_mul, mul_sub, mul_sub,
        hP0_sq, hP0P1, hP1P0, hP1_sq]
      abel
    rw [← hsq]; exact Matrix.posSemidef_conjTranspose_mul_self (P0 - P1)
  have hl1c : (0 : ℂ) ≤ ((l1 : ℚ) : ℂ) := by
    rw [Complex.le_def]; exact ⟨by exact_mod_cast hl1, by simp⟩
  exact ((hP1_psd.smul hl1c).add hhook_psd).submatrix _

lemma symJM_posSemidef (k d : ℕ) (hk : 0 < k) (m1 : ℚ) (hm1_lo : 0 ≤ m1) (hm1_hi : m1 ≤ 1) :
    (symJM k d hk m1).PosSemidef := by
  let P0 := kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)
  have hP0_h : P0ᴴ = P0 := by
    simp only [P0, kronMat_conjTranspose, symProjSingle_herm, Matrix.conjTranspose_one]
  have hP0_sq : P0 * P0 = P0 := by
    simp only [P0, kronMat_mul, symProjSingle_sq, Matrix.one_mul]
  have hP0_psd : P0.PosSemidef := by
    have h : P0 = P0ᴴ * P0 := by rw [hP0_h, hP0_sq]
    rw [h]; exact Matrix.posSemidef_conjTranspose_mul_self P0
  have hE_psd : ((k : ℂ) • (P0 * eContraCore k d hk * P0)).PosSemidef := by
    have hconj : (P0ᴴ * eContraCore k d hk * P0).PosSemidef := by
      simpa [Matrix.mul_assoc] using (eContraCore_posSemidef k d hk).conjTranspose_mul_mul_same P0
    rw [hP0_h] at hconj
    have hkc : (0 : ℂ) ≤ (k : ℂ) := by rw [Complex.le_def]; exact ⟨by simp, by simp⟩
    exact hconj.smul hkc
  have hm1c : (0 : ℂ) ≤ ((m1 : ℚ) : ℂ) := by
    rw [Complex.le_def]; exact ⟨by exact_mod_cast hm1_lo, by simp⟩
  have hcoeff_nn : (0 : ℚ) ≤ (1 - m1) / ((d + k - 1 : ℕ) : ℚ) :=
    div_nonneg (sub_nonneg.mpr hm1_hi) (Nat.cast_nonneg _)
  have hcc : (0 : ℂ) ≤ (((1 - m1) / ((d + k - 1 : ℕ) : ℚ) : ℚ) : ℂ) := by
    rw [Complex.le_def]; exact ⟨by exact_mod_cast hcoeff_nn, by simp⟩
  exact ((hP0_psd.smul hm1c).add (hE_psd.smul hcc)).submatrix _

end SymPower

end Entanglement
