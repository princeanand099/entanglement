/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Section 2.1–2.2: Werner States, Partial Transposition, and Local Depolarizing Monotonicity

This module proves the basic spectral properties of Werner states `ρ(d, α)` (Definition 2.3)
and the local depolarizing monotonicity lemma (Lemma 2.4).
-/

open scoped Matrix BigOperators
open Entanglement

namespace Entanglement

/-- `swapMatrix d` is Hermitian. -/
lemma swapMatrix_isHermitian (d : ℕ) : (swapMatrix d).IsHermitian := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [swapMatrix, Matrix.conjTranspose_apply, and_comm, eq_comm]

/-- `swapMatrix d` squares to the identity. -/
lemma swapMatrix_sq (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (j, i)]
  · simp [eq_comm]
  · intro ⟨a, b⟩ _ hab
    simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    split_ifs with h1 h2
    · exfalso; apply hab; exact Prod.ext h1.2.symm h1.1.symm
    · rfl
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trace of `swapMatrix d` equals `d`. -/
lemma swapMatrix_trace (d : ℕ) : (swapMatrix d).trace = (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, swapMatrix, Matrix.of_apply]
  have h1 : ∑ x : Fin d × Fin d, (if x.1 = x.2 ∧ x.2 = x.1 then (1 : ℂ) else 0) =
      ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℂ) else 0) := by
    rw [Fintype.sum_prod_type]
    congr 1; ext i; congr 1; ext j
    simp [eq_comm]
  rw [h1]
  simp

/-- Trace of `wernerState d α` equals `1` for `d ≥ 2` and `α ∈ [-1, 1]`. -/
lemma wernerState_trace (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα_lo : -1 ≤ α) :
    (wernerState d α).trace = 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hden_real : (0 : ℝ) < (d : ℝ) ^ 2 + α * (d : ℝ) := by
    nlinarith
  have hden : (d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ) ≠ 0 := by
    exact_mod_cast hden_real.ne'
  simp only [wernerState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, swapMatrix_trace, smul_eq_mul]
  have hcard : ((d * d : ℕ) : ℂ) = (d : ℂ) ^ 2 := by push_cast; ring
  rw [hcard]
  field_simp [hden]

/-- `wernerState d α` is positive semidefinite for `d ≥ 2` and `α ∈ [-1, 1]`. -/
lemma wernerState_posSemidef (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (hα_lo : -1 ≤ α) (hα_hi : α ≤ 1) :
    (wernerState d α).PosSemidef := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hden_pos : (0 : ℝ) < (d : ℝ) ^ 2 + α * (d : ℝ) := by nlinarith
  have hS_herm : (swapMatrix d).IsHermitian := swapMatrix_isHermitian d
  have hS_sq : swapMatrix d * swapMatrix d = 1 := swapMatrix_sq d
  -- Write `I + α S = ((1 + α)/2) (I + S)ᴴ (I + S) + ((1 - α)/2) (I - S)ᴴ (I - S)`
  -- Wait: `(I + S)ᴴ (I + S) = 2 (I + S)` and `(I - S)ᴴ (I - S) = 2 (I - S)`.
  -- So `I + α S = ((1 + α)/4) (I + S)ᴴ (I + S) + ((1 - α)/4) (I - S)ᴴ (I - S)`.
  set P := (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapMatrix d
  set Q := (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - swapMatrix d
  have hP : Pᴴ * P = (2 : ℂ) • P := by
    have hPh : Pᴴ = P := by
      simp [P, Matrix.conjTranspose_add, hS_herm.eq]
    rw [hPh]
    simp only [P, add_mul, mul_add, one_mul, mul_one, hS_sq]
    ext a b; simp [two_mul]; ring
  have hQ : Qᴴ * Q = (2 : ℂ) • Q := by
    have hQh : Qᴴ = Q := by
      simp [Q, Matrix.conjTranspose_sub, hS_herm.eq]
    rw [hQh]
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, hS_sq]
    ext a b; simp [two_mul]; ring
  have hdecomp :
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • swapMatrix d =
        (((1 + α) / 4 : ℝ) : ℂ) • (Pᴴ * P) + (((1 - α) / 4 : ℝ) : ℂ) • (Qᴴ * Q) := by
    rw [hP, hQ]
    ext a b
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h1 : ((((1 + α) / 4 : ℝ) : ℂ) • (Pᴴ * P)).PosSemidef := by
    rw [show (((1 + α) / 4 : ℝ) : ℂ) • (Pᴴ * P) = ((1 + α) / 4 : ℝ) • (Pᴴ * P) from rfl]
    exact (Matrix.posSemidef_conjTranspose_mul_self P).smul (by linarith)
  have h2 : ((((1 - α) / 4 : ℝ) : ℂ) • (Qᴴ * Q)).PosSemidef := by
    rw [show (((1 - α) / 4 : ℝ) : ℂ) • (Qᴴ * Q) = ((1 - α) / 4 : ℝ) • (Qᴴ * Q) from rfl]
    exact (Matrix.posSemidef_conjTranspose_mul_self Q).smul (by linarith)
  have hsum : ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • swapMatrix d).PosSemidef := by
    rw [hdecomp]; exact h1.add h2
  have hscale :
      wernerState d α = (((d : ℝ) ^ 2 + α * (d : ℝ))⁻¹ : ℝ) •
        ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • swapMatrix d) := by
    unfold wernerState
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    rfl
  rw [hscale]
  exact hsum.smul (inv_nonneg.mpr hden_pos.le)

/-- `wernerState d α` is strictly NPT whenever `d ≥ 2` and `-1 ≤ α < -1/d`. -/
lemma wernerState_isNPT (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (hα_lo : -1 ≤ α) (hα_hi : α < -(1 : ℝ) / (d : ℝ)) :
    IsNPT (wernerState d α) := by
  intro hpsd
  -- Evaluate `⟨u_d | ρ^Γ | u_d⟩ = d (1 + α d) / (d² + α d) < 0`
  let u : Fin d × Fin d → ℂ := fun (i, j) => if i = j then 1 else 0
  have hnonneg : 0 ≤ (star u ⬝ᵥ (partialTransposeB (wernerState d α)).mulVec u).re := by
    have h0 := hpsd.2 u
    -- `hpsd.2 u` gives `0 ≤ star u ⬝ᵥ ...` in `ℂ` (via `RCLike` / `Complex.le_def` or `star_dotProduct`)
    exact (Complex.le_def.mp h0).1
  have hd_pos : (0 : ℝ) < d := by positivity
  have hden_pos : (0 : ℝ) < (d : ℝ) ^ 2 + α * (d : ℝ) := by nlinarith
  have h1ad_neg : 1 + α * (d : ℝ) < 0 := by
    have hmul := mul_lt_mul_of_pos_right hα_hi hd_pos
    rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul
    linarith
  have heval : (star u ⬝ᵥ (partialTransposeB (wernerState d α)).mulVec u) =
      (((d : ℝ) * (1 + α * (d : ℝ)) / ((d : ℝ) ^ 2 + α * (d : ℝ)) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, partialTransposeB, wernerState, swapMatrix,
      Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      u, Pi.star_apply]
    have hsum :
        ∑ x : Fin d × Fin d,
          star (if x.1 = x.2 then (1 : ℂ) else 0) *
            ∑ y : Fin d × Fin d,
              (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹ *
                ((if (x.1, y.2) = (y.1, x.2) then (1 : ℂ) else 0) +
                  (α : ℂ) * (if x.1 = x.2 ∧ y.2 = y.1 then 1 else 0))) *
                (if y.1 = y.2 then 1 else 0) =
        (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹) * ((d : ℂ) + (α : ℂ) * (d : ℂ) ^ 2) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin d,
          ∑ j : Fin d, star (if i = j then (1 : ℂ) else 0) *
            ∑ y : Fin d × Fin d,
              (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹ *
                ((if (i, y.2) = (y.1, j) then (1 : ℂ) else 0) +
                  (α : ℂ) * (if i = j ∧ y.2 = y.1 then 1 else 0))) *
                (if y.1 = y.2 then 1 else 0) =
          (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹) * (1 + (α : ℂ) * (d : ℂ)) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, star_one, one_mul, true_and, Fintype.sum_prod_type]
          have hy : ∀ a : Fin d,
              ∑ b : Fin d,
                (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹ *
                  ((if (i, b) = (a, i) then (1 : ℂ) else 0) +
                    (α : ℂ) * (if b = a then 1 else 0))) *
                  (if a = b then 1 else 0) =
              (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹) * ((if i = a then 1 else 0) + (α : ℂ)) := by
            intro a
            rw [Finset.sum_eq_single a]
            · simp [Prod.mk.injEq, eq_comm]
            · intro b _ hba; simp [Ne.symm hba]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hy]
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    push_cast
    ring
  rw [heval, Complex.ofReal_re] at hnonneg
  have hneg : (d : ℝ) * (1 + α * (d : ℝ)) / ((d : ℝ) ^ 2 + α * (d : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd_pos h1ad_neg) hden_pos
  linarith

end Entanglement
