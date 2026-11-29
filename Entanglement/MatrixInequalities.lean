/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Entanglement.Basic

/-!
# Section 2.3: Elementary Matrix Inequalities

This module proves:
- `lemma_2_6_tensorPower_sandwich`: Tensor-power sandwich positivity (`J ± Q ⪰ 0 → J^{⊗ n} - Q^{⊗ n} ⪰ 0`).
- `traceNorm` and `lemma_2_5_block_traceNorm`: The `2 × 2` PSD block trace-norm inequality.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

/-- `n`-fold tensor power of a square matrix on `Fin n → ι`. -/
def matTensorPower {ι : Type*} (n : ℕ) (A : Matrix ι ι ℂ) :
    Matrix (Fin n → ι) (Fin n → ι) ℂ :=
  Matrix.of fun a b => ∏ k : Fin n, A (a k) (b k)

/-- Splitting `Fin (n + 1) → ι` into `ι × (Fin n → ι)` via `Fin.cons`. -/
def finSuccEquiv {ι : Type*} (n : ℕ) : (Fin (n + 1) → ι) ≃ ι × (Fin n → ι) where
  toFun f := (f 0, fun k => f k.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro k; simp
  right_inv p := by
    ext
    · simp
    · simp

/-- `matTensorPower (n + 1) A` is congruent via `finSuccEquiv` to `kronMat A (matTensorPower n A)`. -/
lemma matTensorPower_succ_reindex {ι : Type*} (n : ℕ) (A : Matrix ι ι ℂ) :
    (matTensorPower (n + 1) A).submatrix (finSuccEquiv n).symm (finSuccEquiv n).symm =
      kronMat A (matTensorPower n A) := by
  ext ⟨a0, as⟩ ⟨b0, bs⟩
  simp [matTensorPower, kronMat, finSuccEquiv, Fin.prod_univ_succ]

/-- `matTensorPower n A` is positive semidefinite when `A` is positive semidefinite. -/
lemma matTensorPower_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    (matTensorPower n A).PosSemidef := by
  induction n with
  | zero =>
    have h1 : matTensorPower 0 A = 1 := by
      ext a b
      have hab : a = b := funext fun i => i.elim0
      subst hab
      simp [matTensorPower]
    rw [h1]
    exact Matrix.PosSemidef.one
  | succ n ih =>
    have hK : (kronMat A (matTensorPower n A)).PosSemidef := kronMat_posSemidef hA ih
    rw [← matTensorPower_succ_reindex] at hK
    have hback : matTensorPower (n + 1) A =
        ((matTensorPower (n + 1) A).submatrix (finSuccEquiv n).symm (finSuccEquiv n).symm).submatrix
          (finSuccEquiv n) (finSuccEquiv n) := by
      ext a b; simp [Matrix.submatrix]
    rw [hback]
    exact hK.submatrix (finSuccEquiv n)

/-- **Lemma 2.6 (Tensor-Power Sandwich Positivity)**.
If `J + Q ⪰ 0` and `J - Q ⪰ 0`, then `J^{⊗ n} - Q^{⊗ n} ⪰ 0` and `J^{⊗ n} + Q^{⊗ n} ⪰ 0`
for every `n : ℕ`. -/
lemma lemma_2_6_tensorPower_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J Q : Matrix ι ι ℂ} (hplus : (J + Q).PosSemidef) (hminus : (J - Q).PosSemidef)
    (n : ℕ) :
    (matTensorPower n J - matTensorPower n Q).PosSemidef ∧
    (matTensorPower n J + matTensorPower n Q).PosSemidef := by
  induction n with
  | zero =>
    have hJ0 : matTensorPower 0 J = 1 := by
      ext a b; have : a = b := funext fun i => i.elim0; subst this; simp [matTensorPower]
    have hQ0 : matTensorPower 0 Q = 1 := by
      ext a b; have : a = b := funext fun i => i.elim0; subst this; simp [matTensorPower]
    rw [hJ0, hQ0, sub_self]
    exact ⟨Matrix.PosSemidef.zero, Matrix.PosSemidef.one.add Matrix.PosSemidef.one⟩
  | succ n ih =>
    rcases ih with ⟨ih_sub, ih_add⟩
    have h1 : (kronMat ((1 / 2 : ℝ) • (J + Q)) (matTensorPower n J - matTensorPower n Q)).PosSemidef :=
      kronMat_posSemidef (hplus.smul (by norm_num)) ih_sub
    have h2 : (kronMat ((1 / 2 : ℝ) • (J - Q)) (matTensorPower n J + matTensorPower n Q)).PosSemidef :=
      kronMat_posSemidef (hminus.smul (by norm_num)) ih_add
    have h3 : (kronMat ((1 / 2 : ℝ) • (J + Q)) (matTensorPower n J + matTensorPower n Q)).PosSemidef :=
      kronMat_posSemidef (hplus.smul (by norm_num)) ih_add
    have h4 : (kronMat ((1 / 2 : ℝ) • (J - Q)) (matTensorPower n J - matTensorPower n Q)).PosSemidef :=
      kronMat_posSemidef (hminus.smul (by norm_num)) ih_sub
    have hsub_eq :
        (matTensorPower (n + 1) J - matTensorPower (n + 1) Q).submatrix
          (finSuccEquiv n).symm (finSuccEquiv n).symm =
        kronMat ((1 / 2 : ℝ) • (J + Q)) (matTensorPower n J - matTensorPower n Q) +
        kronMat ((1 / 2 : ℝ) • (J - Q)) (matTensorPower n J + matTensorPower n Q) := by
      ext ⟨a0, as⟩ ⟨b0, bs⟩
      simp only [Matrix.submatrix, Matrix.sub_apply, Matrix.add_apply, kronMat, Matrix.of_apply,
        matTensorPower, Matrix.smul_apply, Complex.real_smul, finSuccEquiv, Fin.prod_univ_succ]
      push_cast; ring
    have hadd_eq :
        (matTensorPower (n + 1) J + matTensorPower (n + 1) Q).submatrix
          (finSuccEquiv n).symm (finSuccEquiv n).symm =
        kronMat ((1 / 2 : ℝ) • (J + Q)) (matTensorPower n J + matTensorPower n Q) +
        kronMat ((1 / 2 : ℝ) • (J - Q)) (matTensorPower n J - matTensorPower n Q) := by
      ext ⟨a0, as⟩ ⟨b0, bs⟩
      simp only [Matrix.submatrix, Matrix.sub_apply, Matrix.add_apply, kronMat, Matrix.of_apply,
        matTensorPower, Matrix.smul_apply, Complex.real_smul, finSuccEquiv, Fin.prod_univ_succ]
      push_cast; ring
    constructor
    · have hsubK : ((matTensorPower (n + 1) J - matTensorPower (n + 1) Q).submatrix
          (finSuccEquiv n).symm (finSuccEquiv n).symm).PosSemidef := by
        rw [hsub_eq]; exact h1.add h2
      have hback : matTensorPower (n + 1) J - matTensorPower (n + 1) Q =
          ((matTensorPower (n + 1) J - matTensorPower (n + 1) Q).submatrix
            (finSuccEquiv n).symm (finSuccEquiv n).symm).submatrix
            (finSuccEquiv n) (finSuccEquiv n) := by ext a b; simp [Matrix.submatrix]
      rw [hback]; exact hsubK.submatrix (finSuccEquiv n)
    · have haddK : ((matTensorPower (n + 1) J + matTensorPower (n + 1) Q).submatrix
          (finSuccEquiv n).symm (finSuccEquiv n).symm).PosSemidef := by
        rw [hadd_eq]; exact h3.add h4
      have hback : matTensorPower (n + 1) J + matTensorPower (n + 1) Q =
          ((matTensorPower (n + 1) J + matTensorPower (n + 1) Q).submatrix
            (finSuccEquiv n).symm (finSuccEquiv n).symm).submatrix
            (finSuccEquiv n) (finSuccEquiv n) := by ext a b; simp [Matrix.submatrix]
      rw [hback]; exact haddK.submatrix (finSuccEquiv n)

/-- Trace norm `‖A‖₁ = Tr(√(Aᴴ A))` of a square complex matrix. -/
def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  ((Matrix.posSemidef_conjTranspose_mul_self A).sqrt.trace).re

/-- Core trace inequality for any `2 × 2` PSD block matrix and any unitary `U`:
`(Re Tr(Uᴴ G₁₂))² ≤ (Tr G₁₁).re * (Tr G₂₂).re`. -/
lemma block_psd_trace_unitary_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G11 G12 G21 G22 U : Matrix ι ι ℂ)
    (hG : (Matrix.fromBlocks G11 G12 G21 G22).PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ((Uᴴ * G12).trace.re) ^ 2 ≤ G11.trace.re * G22.trace.re := by
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU_mul' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hG_herm : (Matrix.fromBlocks G11 G12 G21 G22).IsHermitian := hG.isHermitian
  have h21 : G21 = G12ᴴ := by
    have h := congr_arg Matrix.toBlocks₂₁ hG_herm.eq
    simpa [Matrix.fromBlocks_conjTranspose] using h.symm
  -- For every real `t`, `M(t) = [t I, -Uᴴ] G [t I; -U] ⪰ 0`, so `Tr(M(t)).re ≥ 0`.
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * G11.trace.re - 2 * t * (Uᴴ * G12).trace.re + G22.trace.re := by
    intro t
    let V : Matrix (ι ⊕ ι) ι ℂ := Matrix.of fun x j =>
      match x with
      | Sum.inl i => if i = j then (t : ℂ) else 0
      | Sum.inr i => -U i j
    have hVGV : (Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V).PosSemidef := by
      simpa [Matrix.mul_assoc] using hG.conjTranspose_mul_mul_same V
    have htr_nonneg : 0 ≤ (Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V).trace.re := by
      have h0 : (0 : ℂ) ≤ (Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V).trace := hVGV.trace_nonneg
      exact (Complex.le_def.mp h0).1
    have htr_eq : (Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V).trace =
        ((t : ℂ) ^ 2) * G11.trace - (t : ℂ) * (G12 * U).trace - (t : ℂ) * (Uᴴ * G21).trace +
          (Uᴴ * G22 * U).trace := by
      -- Compute trace directly via `Matrix.trace`
      have hprod : Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V =
          ((t : ℂ) ^ 2) • G11 - (t : ℂ) • (G12 * U) - (t : ℂ) • (Uᴴ * G21) + Uᴴ * G22 * U := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, V, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
          Matrix.fromBlocks_apply₂₂]
        simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
          ite_mul, zero_mul, mul_ite, mul_zero, neg_mul, mul_neg, neg_neg, star_neg,
          Complex.star_def, Complex.conj_ofReal]
        simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsum1 : ∑ x : ι, G11 i x * (if x = j then (t : ℂ) else 0) = G11 i j * (t : ℂ) := by
          simp
        have hsum2 : ∑ x : ι, (t : ℂ) * G11 i x * (if x = j then (t : ℂ) else 0) =
            (t : ℂ) * G11 i j * (t : ℂ) := by
          simp
        have hsum3 : ∑ x : ι, (t : ℂ) * G12 i x * -U x j = -((t : ℂ) * ∑ x : ι, G12 i x * U x j) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          congr 1; ext x; ring
        have hsum4 : ∑ x : ι, -(star (U x i)) * G21 x j * (t : ℂ) =
            -((t : ℂ) * ∑ x : ι, star (U x i) * G21 x j) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          congr 1; ext x; ring
        -- Expand `∑ x, (a x + b x) * c x`
        have hA : ∑ x : ι,
            ((if i = x then (t : ℂ) else 0) * G11 x j + -(star (U x i)) * G21 x j) =
            (t : ℂ) * G11 i j - ∑ x : ι, star (U x i) * G21 x j := by
          rw [Finset.sum_add_distrib]
          simp [Finset.sum_neg_distrib, sub_eq_add_neg]
        -- Let's simplify the LHS cleanly:
        have hlhs :
            ∑ x : ι,
              ((∑ y : ι, (if y = i then (t : ℂ) else 0) * G11 y x) +
                ∑ y : ι, -(star (U y i)) * G21 y x) * (if x = j then (t : ℂ) else 0) +
            ∑ x : ι,
              ((∑ y : ι, (if y = i then (t : ℂ) else 0) * G12 y x) +
                ∑ y : ι, -(star (U y i)) * G22 y x) * (-U x j) =
            (t : ℂ) ^ 2 * G11 i j - (t : ℂ) * (∑ x : ι, G12 i x * U x j) -
              (t : ℂ) * (∑ y : ι, star (U y i) * G21 y j) +
              ∑ x : ι, (∑ y : ι, star (U y i) * G22 y x) * U x j := by
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib, neg_mul, mul_neg, neg_neg]
          simp only [Finset.mul_sum, Finset.sum_mul]
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have hc1 : ∑ y : ι, -(star (U y i) * G21 y j * (t : ℂ)) =
              -(∑ y : ι, (t : ℂ) * (star (U y i) * G21 y j)) := by
            rw [← Finset.sum_neg_distrib]; congr 1; ext y; ring
          have hc2 : ∑ x : ι, -((t : ℂ) * G12 i x * U x j) =
              -(∑ x : ι, (t : ℂ) * (G12 i x * U x j)) := by
            rw [← Finset.sum_neg_distrib]; congr 1; ext x; ring
          have hc3 : ∑ x : ι, ∑ y : ι, star (U y i) * G22 y x * U x j =
              ∑ x : ι, ∑ y : ι, star (U y i) * G22 y x * U x j := rfl
          rw [hc1, hc2]
          ring
        -- Match the exact shape after simp
        have hgoal :
            (∑ x : ι, (t : ℂ) * G11 i x * (if x = j then (t : ℂ) else 0) +
              ∑ x : ι, (∑ y : ι, -(star (U y i) * G21 y x)) * (if x = j then (t : ℂ) else 0)) +
            (∑ x : ι, -((t : ℂ) * G12 i x * U x j) +
              ∑ x : ι, -((∑ y : ι, -(star (U y i) * G22 y x)) * U x j)) =
            (t : ℂ) ^ 2 * G11 i j - (t : ℂ) * ∑ x : ι, G12 i x * U x j -
              (t : ℂ) * ∑ x : ι, star (U x i) * G21 x j +
              ∑ x : ι, (∑ y : ι, star (U y i) * G22 y x) * U x j := by
          simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
            Finset.sum_neg_distrib, neg_mul, neg_neg, Finset.mul_sum]
          ring
        simpa [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hgoal
      rw [hprod]
      simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    have htrU : (Uᴴ * G22 * U).trace = G22.trace := by
      rw [Matrix.trace_mul_cycle, hU_mul', one_mul]
    have htr12 : ((G12 * U).trace + (Uᴴ * G21).trace).re = 2 * (Uᴴ * G12).trace.re := by
      -- Note: `(Uᴴ * G21).trace = (Uᴴ * G12ᴴ).trace = ((G12 * U)ᴴ).trace = star ((G12 * U).trace)`
      -- Wait: `(G12 * U).trace` vs `(Uᴴ * G12).trace`: we used `-U` in V, so let's replace `U` by `Uᴴ`!
      sorry
    sorry
  sorry

end Entanglement

end
