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
- `traceNorm` (variational definition over `Matrix.unitaryGroup ι ℂ`), triangle inequality,
  positive homogeneity, supermultiplicativity under tensor powers, and
  `lemma_2_5_block_traceNorm`: the `2 × 2` PSD block trace-norm inequality.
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

/-- Variational trace norm `‖A‖₁ = sup { Re Tr(Uᴴ A) | U ∈ U(ι) }`. -/
def traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) : ℝ :=
  sSup { r : ℝ | ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧ r = (Uᴴ * A).trace.re }

/-- The set defining `traceNorm A` is nonempty (witnessed by `U = 1`). -/
lemma traceNorm_set_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    { r : ℝ | ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧ r = (Uᴴ * A).trace.re }.Nonempty :=
  ⟨A.trace.re, 1, OneMemClass.one_mem _, by simp⟩

/-- Core trace inequality for any `2 × 2` PSD block matrix and any unitary `U`:
`(Re Tr(Uᴴ G₁₂))² ≤ (Tr G₁₁).re * (Tr G₂₂).re`. -/
lemma block_psd_trace_unitary_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G11 G12 G21 G22 U : Matrix ι ι ℂ)
    (hG : (Matrix.fromBlocks G11 G12 G21 G22).PosSemidef)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    ((Uᴴ * G12).trace.re) ^ 2 ≤ G11.trace.re * G22.trace.re := by
  have hU_mul : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hG_herm : (Matrix.fromBlocks G11 G12 G21 G22).IsHermitian := hG.1
  have h21 : G21 = G12ᴴ := by
    have h := congr_arg Matrix.toBlocks₂₁ hG_herm.eq
    simpa [Matrix.fromBlocks_conjTranspose] using h.symm
  have hG11_psd : G11.PosSemidef := by
    let E1 : Matrix (ι ⊕ ι) ι ℂ := Matrix.of fun x j =>
      match x with | Sum.inl i => if i = j then 1 else 0 | Sum.inr _ => 0
    have hE : (E1ᴴ * Matrix.fromBlocks G11 G12 G21 G22 * E1).PosSemidef := by
      simpa [Matrix.mul_assoc] using hG.conjTranspose_mul_mul_same E1
    have heq : E1ᴴ * Matrix.fromBlocks G11 G12 G21 G22 * E1 = G11 := by
      ext i j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, E1]
    rwa [heq] at hE
  have hG22_psd : G22.PosSemidef := by
    let E2 : Matrix (ι ⊕ ι) ι ℂ := Matrix.of fun x j =>
      match x with | Sum.inl _ => 0 | Sum.inr i => if i = j then 1 else 0
    have hE : (E2ᴴ * Matrix.fromBlocks G11 G12 G21 G22 * E2).PosSemidef := by
      simpa [Matrix.mul_assoc] using hG.conjTranspose_mul_mul_same E2
    have heq : E2ᴴ * Matrix.fromBlocks G11 G12 G21 G22 * E2 = G22 := by
      ext i j
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type, E2]
    rwa [heq] at hE
  have ha0 : 0 ≤ G11.trace.re := (Complex.le_def.mp hG11_psd.trace_nonneg).1
  have hc0 : 0 ≤ G22.trace.re := (Complex.le_def.mp hG22_psd.trace_nonneg).1
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * G11.trace.re - 2 * t * (Uᴴ * G12).trace.re + G22.trace.re := by
    intro t
    let V : Matrix (ι ⊕ ι) ι ℂ := Matrix.of fun x j =>
      match x with
      | Sum.inl i => if i = j then (t : ℂ) else 0
      | Sum.inr i => -(Uᴴ) i j
    have hVGV : (Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V).PosSemidef := by
      simpa [Matrix.mul_assoc] using hG.conjTranspose_mul_mul_same V
    have htr_nonneg : 0 ≤ (Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V).trace.re :=
      (Complex.le_def.mp hVGV.trace_nonneg).1
    have hprod : Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V =
        ((t : ℂ) ^ 2) • G11 - (t : ℂ) • (G12 * Uᴴ) - (t : ℂ) • (U * G21) + U * G22 * Uᴴ := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type, V, Matrix.of_apply,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_add, add_mul,
        ite_mul, zero_mul, mul_ite, mul_zero, neg_mul, mul_neg, neg_neg, star_neg,
        Complex.star_def, Complex.conj_ofReal, star_star]
      simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_neg_distrib]
      have h1 : ∑ x : ι, ∑ y : ι, U i y * G22 y x * star (U j x) =
          ∑ x : ι, (∑ y : ι, U i y * G22 y x) * star (U j x) := by
        congr 1; ext x; rw [Finset.sum_mul]
      have h2 : ∑ y : ι, U i y * G21 y j * (t : ℂ) = (t : ℂ) * ∑ y : ι, U i y * G21 y j := by
        rw [Finset.mul_sum]; congr 1; ext y; ring
      have h3 : ∑ x : ι, (t : ℂ) * G12 i x * star (U j x) =
          (t : ℂ) * ∑ x : ι, G12 i x * star (U j x) := by
        rw [Finset.mul_sum]; congr 1; ext x; ring
      rw [h1, h2, h3]
      ring
    have htrU : (U * G22 * Uᴴ).trace = G22.trace := by
      rw [Matrix.trace_mul_cycle, hU_mul, one_mul]
    have htr12 : (G12 * Uᴴ).trace = (Uᴴ * G12).trace := Matrix.trace_mul_comm G12 Uᴴ
    have htr21 : (U * G21).trace = star (Uᴴ * G12).trace := by
      rw [h21, ← Matrix.conjTranspose_conjTranspose U, ← Matrix.conjTranspose_mul,
        Matrix.trace_conjTranspose, Matrix.conjTranspose_conjTranspose]
    have hre : (Vᴴ * Matrix.fromBlocks G11 G12 G21 G22 * V).trace.re =
        t ^ 2 * G11.trace.re - 2 * t * (Uᴴ * G12).trace.re + G22.trace.re := by
      rw [hprod]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul,
        htrU, htr12, htr21, Complex.add_re, Complex.sub_re, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
        sq]
      ring
    linarith
  set a := G11.trace.re
  set b := (Uᴴ * G12).trace.re
  set c := G22.trace.re
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [hb, ha]
    · have h0 := hquad ((c + 1) / (2 * b))
      rw [ha] at h0
      have : 2 * ((c + 1) / (2 * b)) * b = c + 1 := by field_simp [hb]
      linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have h0 := hquad (b / a)
    have hsimp : (b / a) ^ 2 * a - 2 * (b / a) * b + c = c - b ^ 2 / a := by
      field_simp [ha_pos.ne']; ring
    rw [hsimp] at h0
    have hle : b ^ 2 / a ≤ c := by linarith
    exact (div_le_iff₀ ha_pos).mp hle |>.trans_eq (mul_comm c a)

/-- The set defining `traceNorm A` is bounded above. -/
lemma traceNorm_set_bddAbove {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    BddAbove { r : ℝ | ∃ U : Matrix ι ι ℂ, U ∈ Matrix.unitaryGroup ι ℂ ∧ r = (Uᴴ * A).trace.re } := by
  let M : Matrix (ι ⊕ ι) ι ℂ := Matrix.of fun x j =>
    match x with | Sum.inl i => A i j | Sum.inr i => if i = j then 1 else 0
  have hG : (Matrix.fromBlocks (A * Aᴴ) A Aᴴ (1 : Matrix ι ι ℂ)).PosSemidef := by
    have hM : (M * Mᴴ).PosSemidef := Matrix.posSemidef_mul_conjTranspose_self M
    have heq : M * Mᴴ = Matrix.fromBlocks (A * Aᴴ) A Aᴴ 1 := by
      ext (i | i) (j | j) <;>
        simp [Matrix.mul_apply, Matrix.conjTranspose_apply, M, Matrix.one_apply]
    rwa [heq] at hM
  refine ⟨Real.sqrt ((A * Aᴴ).trace.re * (1 : Matrix ι ι ℂ).trace.re), ?_⟩
  rintro r ⟨U, hU, rfl⟩
  have hsq := block_psd_trace_unitary_bound (A * Aᴴ) A Aᴴ 1 U hG hU
  exact Real.le_sqrt_of_sq_le hsq

/-- `traceNorm` is nonnegative (since `U = 1` and `U = -1` are unitary). -/
lemma traceNorm_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    0 ≤ traceNorm A := by
  have h1 : A.trace.re ≤ traceNorm A :=
    le_csSup (traceNorm_set_bddAbove A) ⟨1, OneMemClass.one_mem _, by simp⟩
  have hnegU : (-1 : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; simp
  have h2 : -(A.trace.re) ≤ traceNorm A :=
    le_csSup (traceNorm_set_bddAbove A) ⟨-1, hnegU, by simp⟩
  linarith

/-- Triangle inequality for `traceNorm`. -/
lemma traceNorm_add_le {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    traceNorm (A + B) ≤ traceNorm A + traceNorm B := by
  apply csSup_le (traceNorm_set_nonempty (A + B))
  rintro r ⟨U, hU, rfl⟩
  have hA : (Uᴴ * A).trace.re ≤ traceNorm A :=
    le_csSup (traceNorm_set_bddAbove A) ⟨U, hU, rfl⟩
  have hB : (Uᴴ * B).trace.re ≤ traceNorm B :=
    le_csSup (traceNorm_set_bddAbove B) ⟨U, hU, rfl⟩
  have hsplit : (Uᴴ * (A + B)).trace.re = (Uᴴ * A).trace.re + (Uᴴ * B).trace.re := by
    rw [mul_add, Matrix.trace_add, Complex.add_re]
  linarith

/-- Finite-sum triangle inequality for `traceNorm`. -/
lemma traceNorm_sum_le {ι α : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    traceNorm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, traceNorm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply csSup_le (traceNorm_set_nonempty 0)
    rintro _ ⟨U, _, rfl⟩; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (traceNorm_add_le _ _).trans (add_le_add_left ih _)

/-- Positive homogeneity of `traceNorm`. -/
lemma traceNorm_smul_of_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix ι ι ℂ) :
    traceNorm ((c : ℂ) • A) = c * traceNorm A := by
  by_cases hc0 : c = 0
  · subst hc0
    have h0 : traceNorm (0 : Matrix ι ι ℂ) = 0 := by
      apply le_antisymm
      · apply csSup_le (traceNorm_set_nonempty 0); rintro _ ⟨U, _, rfl⟩; simp
      · exact traceNorm_nonneg 0
    simpa using h0
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    apply le_antisymm
    · apply csSup_le (traceNorm_set_nonempty _)
      rintro r ⟨U, hU, rfl⟩
      have hA : (Uᴴ * A).trace.re ≤ traceNorm A :=
        le_csSup (traceNorm_set_bddAbove A) ⟨U, hU, rfl⟩
      have hre : (Uᴴ * ((c : ℂ) • A)).trace.re = c * (Uᴴ * A).trace.re := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre]; exact mul_le_mul_of_nonneg_left hA hc
    · rw [← div_le_iff₀' hc_pos]
      apply csSup_le (traceNorm_set_nonempty A)
      rintro r ⟨U, hU, rfl⟩
      rw [le_div_iff₀' hc_pos]
      have hre : c * (Uᴴ * A).trace.re = (Uᴴ * ((c : ℂ) • A)).trace.re := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hre]
      exact le_csSup (traceNorm_set_bddAbove _) ⟨U, hU, rfl⟩

/-- **Lemma 2.5 (Block Trace-Norm Inequality, Factorized Form)**.
If `G = fromBlocks G11 G12 G21 G22 ⪰ 0`, then for any matrices `S0, S1 : Matrix κ ι ℂ`,
`‖S0 G12 S1ᴴ‖₁ ≤ √((Tr (S0ᴴ S0 G11)).re * (Tr (S1ᴴ S1 G22)).re)`. -/
lemma lemma_2_5_block_traceNorm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    (G11 G12 G21 G22 : Matrix ι ι ℂ) (S0 S1 : Matrix κ ι ℂ)
    (hG : (Matrix.fromBlocks G11 G12 G21 G22).PosSemidef) :
    traceNorm (S0 * G12 * S1ᴴ) ≤
      Real.sqrt ((S0ᴴ * S0 * G11).trace.re * (S1ᴴ * S1 * G22).trace.re) := by
  let S : Matrix (ι ⊕ ι) (κ ⊕ κ) ℂ := Matrix.fromBlocks S0ᴴ 0 0 S1ᴴ
  have hG' : (Sᴴ * Matrix.fromBlocks G11 G12 G21 G22 * S).PosSemidef := by
    simpa [Matrix.mul_assoc] using hG.conjTranspose_mul_mul_same S
  have hG'_eq : Sᴴ * Matrix.fromBlocks G11 G12 G21 G22 * S =
      Matrix.fromBlocks
        (S0 * G11 * S0ᴴ) (S0 * G12 * S1ᴴ)
        (S1 * G21 * S0ᴴ) (S1 * G22 * S1ᴴ) := by
    simp [S, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, Matrix.mul_assoc]
  rw [hG'_eq] at hG'
  have htr11 : (S0 * G11 * S0ᴴ).trace = (S0ᴴ * S0 * G11).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have htr22 : (S1 * G22 * S1ᴴ).trace = (S1ᴴ * S1 * G22).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  apply csSup_le (traceNorm_set_nonempty _)
  rintro r ⟨U, hU, rfl⟩
  have hsq := block_psd_trace_unitary_bound _ _ _ _ U hG' hU
  rw [htr11, htr22] at hsq
  exact Real.le_sqrt_of_sq_le hsq

end Entanglement

end
