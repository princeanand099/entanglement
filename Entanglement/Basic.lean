/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Section 2.1–2.2: Werner States, Partial Transposition, and Local Depolarizing Monotonicity

This module proves the basic spectral properties of Werner states `ρ(d, α)` (Definition 2.3),
Kronecker-product identities, and the local depolarizing monotonicity lemma (Lemma 2.4).
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

/-- `kronMat` is bilinear in multiplication: `(A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)`. -/
lemma kronMat_mul {m₁ k₁ n₁ m₂ k₂ n₂ : Type*} [Fintype k₁] [Fintype k₂]
    (A : Matrix m₁ k₁ ℂ) (B : Matrix m₂ k₂ ℂ)
    (C : Matrix k₁ n₁ ℂ) (D : Matrix k₂ n₂ ℂ) :
    kronMat A B * kronMat C D = kronMat (A * C) (B * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    ∑ a : k₁, ∑ b : k₂, (A i₁ a * B i₂ b) * (C a j₁ * D b j₂)
        = ∑ a : k₁, ∑ b : k₂, (A i₁ a * C a j₁) * (B i₂ b * D b j₂) := by
          congr 1; ext a; congr 1; ext b; ring
    _ = (∑ a : k₁, A i₁ a * C a j₁) * (∑ b : k₂, B i₂ b * D b j₂) := by
          rw [Finset.sum_mul]
          congr 1; ext a
          rw [Finset.mul_sum]

/-- Conjugate transpose of a Kronecker product: `(A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`. -/
lemma kronMat_conjTranspose {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kronMat, Matrix.conjTranspose_apply, mul_comm]

/-- Trace of a Kronecker product: `Tr(A ⊗ B) = Tr(A) * Tr(B)`. -/
lemma kronMat_trace {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ m₁ ℂ) (B : Matrix m₂ m₂ ℂ) :
    (kronMat A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  congr 1; ext i
  rw [Finset.mul_sum]

/-- Kronecker product of identities is the identity. -/
lemma kronMat_one {m₁ m₂ : Type*} [DecidableEq m₁] [DecidableEq m₂] :
    kronMat (1 : Matrix m₁ m₁ ℂ) (1 : Matrix m₂ m₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kronMat, Matrix.one_apply, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Kronecker product of positive semidefinite matrices is positive semidefinite. -/
lemma kronMat_posSemidef {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix m₁ m₁ ℂ} {B : Matrix m₂ m₂ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (kronMat A B).PosSemidef := by
  have hAsq : hA.sqrtᴴ * hA.sqrt = A := by
    rw [hA.posSemidef_sqrt.isHermitian.eq, hA.sqrt_mul_self]
  have hBsq : hB.sqrtᴴ * hB.sqrt = B := by
    rw [hB.posSemidef_sqrt.isHermitian.eq, hB.sqrt_mul_self]
  have h : kronMat A B = (kronMat hA.sqrt hB.sqrt)ᴴ * kronMat hA.sqrt hB.sqrt := by
    rw [kronMat_conjTranspose, kronMat_mul, hAsq, hBsq]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `swapMatrix d` is Hermitian. -/
lemma swapMatrix_isHermitian (d : ℕ) : (swapMatrix d).IsHermitian := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [swapMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs with h1 h2
  · simp
  · exfalso; exact h2 ⟨h1.2.symm, h1.1.symm⟩
  · exfalso; exact h1 ⟨h2.2.symm, h2.1.symm⟩
  · simp

/-- `swapMatrix d` squares to the identity. -/
lemma swapMatrix_sq (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (j, i)]
  · simp [eq_comm, and_comm]
  · intro ⟨a, b⟩ _ hab
    split_ifs with h1
    · exfalso; apply hab; exact Prod.ext h1.2.symm h1.1.symm
    · simp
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

/-- Trace of `wernerState d α` equals `1` for `d ≥ 2` and `α ≥ -1`. -/
lemma wernerState_trace (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα_lo : -1 ≤ α) :
    (wernerState d α).trace = 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_real : (0 : ℝ) < (d : ℝ) ^ 2 + α * (d : ℝ) := by nlinarith
  have hden : (d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ) ≠ 0 := by
    exact_mod_cast hden_real.ne'
  simp only [wernerState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, swapMatrix_trace, smul_eq_mul]
  have hcard : ((d * d : ℕ) : ℂ) = (d : ℂ) ^ 2 := by push_cast; ring
  rw [hcard]
  exact inv_mul_cancel₀ hden

/-- `wernerState d α` is positive semidefinite for `d ≥ 2` and `α ∈ [-1, 1]`. -/
lemma wernerState_posSemidef (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (hα_lo : -1 ≤ α) (hα_hi : α ≤ 1) :
    (wernerState d α).PosSemidef := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < (d : ℝ) ^ 2 + α * (d : ℝ) := by nlinarith
  have hS_herm : (swapMatrix d).IsHermitian := swapMatrix_isHermitian d
  have hS_sq : swapMatrix d * swapMatrix d = 1 := swapMatrix_sq d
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
  let u : Fin d × Fin d → ℂ := fun (i, j) => if i = j then 1 else 0
  have hnonneg : 0 ≤ (star u ⬝ᵥ (partialTransposeB (wernerState d α)).mulVec u).re := by
    have h0 := hpsd.dotProduct_mulVec_nonneg u
    exact (Complex.le_def.mp h0).1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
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
          simp [mul_comm]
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

/-- Convex combination identity in Lemma 2.4: mixing `ρ(d, α_*)` with `I_{d²}/d²`
using weight `t = α (d + α_*) / (α_* (d + α))` reproduces `ρ(d, α)`. -/
lemma wernerState_depolarize_eq (d : ℕ) (hd : 2 ≤ d) (αstar α : ℝ)
    (hlo : -1 ≤ αstar) (hstar_neg : αstar < 0)
    (hα_lo : αstar ≤ α) (hα_hi : α ≤ 0) :
    let t : ℝ := α * ((d : ℝ) + αstar) / (αstar * ((d : ℝ) + α))
    0 ≤ t ∧ t ≤ 1 ∧
    wernerState d α =
      (t : ℂ) • wernerState d αstar +
      (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hda : (0 : ℝ) < (d : ℝ) + α := by linarith
  have hds : (0 : ℝ) < (d : ℝ) + αstar := by linarith
  have hden_neg : αstar * ((d : ℝ) + α) < 0 := mul_neg_of_neg_of_pos hstar_neg hda
  set t : ℝ := α * ((d : ℝ) + αstar) / (αstar * ((d : ℝ) + α))
  have ht0 : 0 ≤ t := by
    apply div_nonneg_of_nonpos
    · exact mul_nonpos_of_nonpos_of_nonneg hα_hi hds.le
    · exact hden_neg.le
  have ht1 : t ≤ 1 := by
    rw [div_le_one_of_neg₀ hden_neg]
    nlinarith
  refine ⟨ht0, ht1, ?_⟩
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d).ne'
  have hda_ne : (d : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast hda.ne'
  have hds_ne : (d : ℂ) + (αstar : ℂ) ≠ 0 := by exact_mod_cast hds.ne'
  have hstar_ne : (αstar : ℂ) ≠ 0 := by exact_mod_cast hstar_neg.ne
  have hd2a_ne : (d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ) ≠ 0 := by
    have : (d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ) = (d : ℂ) * ((d : ℂ) + (α : ℂ)) := by ring
    rw [this]; exact mul_ne_zero hd_ne hda_ne
  have hd2s_ne : (d : ℂ) ^ 2 + (αstar : ℂ) * (d : ℂ) ≠ 0 := by
    have : (d : ℂ) ^ 2 + (αstar : ℂ) * (d : ℂ) = (d : ℂ) * ((d : ℂ) + (αstar : ℂ)) := by ring
    rw [this]; exact mul_ne_zero hd_ne hds_ne
  ext i j
  simp only [wernerState, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, t]
  push_cast
  field_simp [hd_ne, hda_ne, hds_ne, hstar_ne, hd2a_ne, hd2s_ne]
  ring

end Entanglement

end
