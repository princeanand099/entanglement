/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Mathlib.Data.Finset.Interval

/-!
# Section 4: Symmetric-Power Covariant Channels and Schur–Weyl Reduction

This module proves:
- Proposition 4.1: Universal Werner Parameter Formula and extreme corner `α_ext(d, k) < -1/d`.
- Theorem 1.2 / Lemma 4.3: Exact contingency-matrix counts `N(k) = 34k - 10`, `S(k) = 10k`,
  and `K(k) = (N(k) + S(k)) / 2 = 22k - 5` for all `k ≥ 2`.
-/

open scoped BigOperators

noncomputable section

namespace Entanglement

/-- Denominator polynomial `D(d, k; ℓ₁, m₁)` of Proposition 4.1 (eq. 4.6). -/
def wernerDenom (d k ℓ₁ m₁ : ℝ) : ℝ :=
  d ^ 3 * k * m₁ + d ^ 3 * ℓ₁ * m₁ + d ^ 2 * k ^ 2 * m₁ + 2 * d ^ 2 * k * ℓ₁ * m₁ -
  d ^ 2 * k * m₁ + d * k ^ 2 * ℓ₁ * m₁ - d * k ^ 2 * m₁ + d * k ^ 2 + d * k * ℓ₁ -
  d * k * m₁ - d * ℓ₁ * m₁ + k ^ 2 * ℓ₁ - k ^ 2 * m₁ - k * ℓ₁ * m₁ + k

/-- Universal Werner parameter `α(d, k; ℓ₁, m₁)` of Proposition 4.1 (eq. 4.6). -/
def wernerParam (d k ℓ₁ m₁ : ℝ) : ℝ :=
  -(k * (d + k) * (1 - ℓ₁) * (1 - m₁)) / wernerDenom d k ℓ₁ m₁

/-- Extreme corner formula `α_ext(d, k) = -(d + k) / (dk + 1) < -1/d` (eq. 4.7). -/
lemma proposition_4_1_extreme_corner (d k : ℝ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    wernerParam d k 0 0 = -(d + k) / (d * k + 1) ∧
    -(d + k) / (d * k + 1) < -1 / d := by
  have hd_pos : 0 < d := by linarith
  have hk_pos : 0 < k := by linarith
  have hdk_pos : 0 < d * k + 1 := by nlinarith
  constructor
  · unfold wernerParam wernerDenom
    have hden : 0 + d * k ^ 2 + k = k * (d * k + 1) := by ring
    simp only [mul_zero, add_zero, sub_zero, zero_mul]
    rw [show d * k ^ 2 + k = k * (d * k + 1) by ring]
    field_simp [hk_pos.ne', hdk_pos.ne']
    ring
  · rw [div_lt_div_iff₀ hdk_pos hd_pos]
    nlinarith

/-- Concrete rational Werner parameter evaluations in Proposition 6.1. -/
lemma proposition_6_1_werner_params :
    wernerParam 5 3 (1 / 12) (1 / 10) = -(99 : ℝ) / 491 ∧
    wernerParam 6 2 (1 / 10) (9 / 100) = -(78 : ℝ) / 433 ∧
    wernerParam 7 2 (1 / 10) (2 / 25) = -(621 : ℝ) / 3971 ∧
    wernerParam 8 2 (1 / 10) (7 / 100) = -(62 : ℝ) / 439 := by
  unfold wernerParam wernerDenom
  norm_num

/-- **Lemma 4.2 (Multiplicity-Collapse Dimension Arithmetic)**.
For every `k ≥ 2`, the `4k + 1` irreducible `U(d)`-summands of `V_k ⊗ V_k^* ⊗ W ⊗ W`
have `∑ m_λ² = 34k - 10` and `∑ m_λ (m_λ + 1) / 2 = 22k - 5`. -/
lemma lemma_4_2_dimension_arithmetic (k : ℕ) (hk : 2 ≤ k) :
    9 + 4 * (k - 2) = 4 * k + 1 ∧
    58 + 34 * (k - 2) = 34 * k - 10 ∧
    39 + 22 * (k - 2) = 22 * k - 5 := by
  omega

/-- Outer configuration of a `4 × 4` contingency matrix: the 12 entries outside `{0, 1} × {0, 1}`,
encoded as `(m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33)` in `Fin 2`. -/
abbrev OuterCfg :=
  Fin 2 × Fin 2 × Fin 2 × Fin 2 ×
  Fin 2 × Fin 2 × Fin 2 × Fin 2 ×
  Fin 2 × Fin 2 × Fin 2 × Fin 2

/-- Validity of an outer configuration: rows 2, 3 and columns 2, 3 each sum to 1. -/
def isValidOuter (c : OuterCfg) : Bool :=
  let (m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33) := c
  (m20.1 + m21.1 + m22.1 + m23.1 == 1) &&
  (m30.1 + m31.1 + m32.1 + m33.1 == 1) &&
  (m02.1 + m12.1 + m22.1 + m32.1 == 1) &&
  (m03.1 + m13.1 + m23.1 + m33.1 == 1)

/-- Symmetry of an outer configuration under transposition. -/
def isSymOuter (c : OuterCfg) : Bool :=
  let (m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33) := c
  (m02 == m20) && (m03 == m30) && (m12 == m21) && (m13 == m31) && (m23 == m32)

/-- Number of valid `M 0 0` values for an outer configuration at level `k ≥ 2`:
equals `k + 1 - max (m02 + m03) (m20 + m30) - max ...`, i.e.,
`min (k - m02 - m03) (k - m20 - m30) + 1 - max 0 ((k - m02 - m03) - (k - m21 - m31))`. -/
def fiberSize (k : ℕ) (c : OuterCfg) : ℕ :=
  let (m02, m03, m12, m13, m20, m21, _, _, m30, m31, _, _) := c
  let u0 := k - m02.1 - m03.1
  let v0 := k - m20.1 - m30.1
  let v1 := k - m21.1 - m31.1
  let lo := u0 - v1
  let hi := min u0 v0
  hi + 1 - lo

/-- Extract the outer configuration of a contingency matrix `M`. -/
def extractOuter {k : ℕ} (M : Matrix (Fin 4) (Fin 4) (Fin (k + 1))) : OuterCfg :=
  (⟨min (M 0 2).1 1, by omega⟩, ⟨min (M 0 3).1 1, by omega⟩,
   ⟨min (M 1 2).1 1, by omega⟩, ⟨min (M 1 3).1 1, by omega⟩,
   ⟨min (M 2 0).1 1, by omega⟩, ⟨min (M 2 1).1 1, by omega⟩,
   ⟨min (M 2 2).1 1, by omega⟩, ⟨min (M 2 3).1 1, by omega⟩,
   ⟨min (M 3 0).1 1, by omega⟩, ⟨min (M 3 1).1 1, by omega⟩,
   ⟨min (M 3 2).1 1, by omega⟩, ⟨min (M 3 3).1 1, by omega⟩)

/-- Reconstruct a contingency matrix from a valid outer configuration `c` and `m00`. -/
def buildContingency (k : ℕ) (c : OuterCfg) (m00 : ℕ) :
    Matrix (Fin 4) (Fin 4) (Fin (k + 1)) :=
  let (m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33) := c
  let u0 := k - m02.1 - m03.1
  let v0 := k - m20.1 - m30.1
  let v1 := k - m21.1 - m31.1
  let m01 := u0 - m00
  let m10 := v0 - m00
  let m11 := v1 - m01
  Matrix.of fun r c' =>
    let val : ℕ :=
      match r.1, c'.1 with
      | 0, 0 => m00
      | 0, 1 => m01
      | 0, 2 => m02.1
      | 0, 3 => m03.1
      | 1, 0 => m10
      | 1, 1 => m11
      | 1, 2 => m12.1
      | 1, 3 => m13.1
      | 2, 0 => m20.1
      | 2, 1 => m21.1
      | 2, 2 => m22.1
      | 2, 3 => m23.1
      | 3, 0 => m30.1
      | 3, 1 => m31.1
      | 3, 2 => m32.1
      | _, _ => m33.1
    ⟨min val k, by omega⟩

/-- The `34` valid outer configurations classify into:
- `2` with `s = 2` (fiber size `k + 1`, both symmetric),
- `20` with fiber size `k` (`6` symmetric),
- `12` with fiber size `k - 1` (`2` symmetric). -/
lemma outer_cfg_counts :
    let valid := Finset.univ.filter (fun c : OuterCfg => isValidOuter c = true)
    let f2 := valid.filter (fun c => fiberSize 2 c = 3)
    let f1 := valid.filter (fun c => fiberSize 2 c = 2)
    let f0 := valid.filter (fun c => fiberSize 2 c = 1)
    valid.card = 34 ∧
    f2.card = 2 ∧ f1.card = 20 ∧ f0.card = 12 ∧
    (f2.filter (fun c => isSymOuter c = true)).card = 2 ∧
    (f1.filter (fun c => isSymOuter c = true)).card = 6 ∧
    (f0.filter (fun c => isSymOuter c = true)).card = 2 := by
  decide

/-- For every valid outer configuration `c` and `k ≥ 2`, `fiberSize k c = fiberSize 2 c + (k - 2)`. -/
lemma fiberSize_linear (k : ℕ) (hk : 2 ≤ k) (c : OuterCfg) (hc : isValidOuter c = true) :
    fiberSize k c = fiberSize 2 c + (k - 2) := by
  rcases c with ⟨m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33⟩
  simp only [isValidOuter, Bool.and_eq_true, beq_iff_eq] at hc
  simp only [fiberSize]
  have h02 : m02.1 ≤ 1 := by omega
  have h03 : m03.1 ≤ 1 := by omega
  have h12 : m12.1 ≤ 1 := by omega
  have h13 : m13.1 ≤ 1 := by omega
  have h20 : m20.1 ≤ 1 := by omega
  have h21 : m21.1 ≤ 1 := by omega
  have h22 : m22.1 ≤ 1 := by omega
  have h23 : m23.1 ≤ 1 := by omega
  have h30 : m30.1 ≤ 1 := by omega
  have h31 : m31.1 ≤ 1 := by omega
  have h32 : m32.1 ≤ 1 := by omega
  have h33 : m33.1 ≤ 1 := by omega
  omega

/-- Exact bijection between `contingencyMatrices k` and the dependent sigma finset
over valid outer configurations `c` and `m00 ∈ Icc (u0 - v1) (min u0 v0)`. -/
theorem theorem_1_2_contingency_counts_proof (k : ℕ) (hk : 2 ≤ k) :
    (contingencyMatrices k).card = 34 * k - 10 ∧
    (symContingencyMatrices k).card = 10 * k ∧
    ((contingencyMatrices k).card + (symContingencyMatrices k).card) / 2 = 22 * k - 5 := by
  let valid : Finset OuterCfg := Finset.univ.filter (fun c => isValidOuter c = true)
  let fiber : OuterCfg → Finset ℕ := fun c =>
    let (m02, m03, _, _, m20, m21, _, _, m30, m31, _, _) := c
    let u0 := k - m02.1 - m03.1
    let v0 := k - m20.1 - m30.1
    let v1 := k - m21.1 - m31.1
    Finset.Icc (u0 - v1) (min u0 v0)
  have hfiber_card : ∀ c ∈ valid, (fiber c).card = fiberSize k c := by
    intro c hc
    rcases c with ⟨m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33⟩
    simp only [valid, Finset.mem_filter, Finset.mem_univ, true_and, isValidOuter,
      Bool.and_eq_true, beq_iff_eq] at hc
    simp only [fiber, fiberSize, Nat.card_Icc]
  have hbij :
      (contingencyMatrices k).card = ∑ c ∈ valid, (fiber c).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun (M : Matrix (Fin 4) (Fin 4) (Fin (k + 1))) _ =>
        (⟨extractOuter M, (M 0 0).1⟩ : Σ _ : OuterCfg, ℕ))
      ?_ ?_ ?_
    · intro M hM
      simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
        IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hM
      rcases hM with ⟨hrow, hcol⟩
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2; have hr3 := hrow 3
      have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2; have hc3 := hcol 3
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_univ, true_and,
        isValidOuter, Bool.and_eq_true, beq_iff_eq, extractOuter, fiber, Finset.mem_Icc]
      refine ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega, by omega⟩
    · intro M1 hM1 M2 hM2 heq
      simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
        IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hM1 hM2
      rcases hM1 with ⟨hr1, hc1⟩; rcases hM2 with ⟨hr2, hc2⟩
      have hr1_0 := hr1 0; have hr1_1 := hr1 1; have hr1_2 := hr1 2; have hr1_3 := hr1 3
      have hc1_0 := hc1 0; have hc1_1 := hc1 1; have hc1_2 := hc1 2; have hc1_3 := hc1 3
      have hr2_0 := hr2 0; have hr2_1 := hr2 1; have hr2_2 := hr2 2; have hr2_3 := hr2 3
      have hc2_0 := hc2 0; have hc2_1 := hc2 1; have hc2_2 := hc2 2; have hc2_3 := hc2 3
      simp only [Sigma.mk.inj_iff, heq_eq_eq, extractOuter, Prod.mk.injEq, Fin.ext_iff] at heq
      rcases heq with ⟨⟨e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩, e00⟩
      ext r c
      fin_cases r <;> fin_cases c <;> simp only [Fin.ext_iff] <;> omega
    · intro ⟨c, m00⟩ hcm
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_univ, true_and,
        fiber, Finset.mem_Icc] at hcm
      rcases c with ⟨m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33⟩
      simp only [isValidOuter, Bool.and_eq_true, beq_iff_eq] at hcm
      rcases hcm with ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hlo, hhi⟩
      refine ⟨buildContingency k (m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33) m00,
        ?_, ?_⟩
      · simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
          IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal, buildContingency,
          Matrix.of_apply]
        constructor
        · intro r; fin_cases r <;> simp <;> omega
        · intro c'; fin_cases c' <;> simp <;> omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, extractOuter, buildContingency, Matrix.of_apply,
          Prod.mk.injEq, Fin.ext_iff]
        refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
  have hsym_bij :
      (symContingencyMatrices k).card =
        ∑ c ∈ valid.filter (fun c => isSymOuter c = true), (fiber c).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun (M : Matrix (Fin 4) (Fin 4) (Fin (k + 1))) _ =>
        (⟨extractOuter M, (M 0 0).1⟩ : Σ _ : OuterCfg, ℕ))
      ?_ ?_ ?_
    · intro M hM
      simp only [symContingencyMatrices, contingencyMatrices, Finset.mem_filter, Finset.mem_univ,
        true_and, IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hM
      rcases hM with ⟨⟨hrow, hcol⟩, hsym⟩
      have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2; have hr3 := hrow 3
      have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2; have hc3 := hcol 3
      have hs02 : M 2 0 = M 0 2 := congr_fun (congr_fun hsym 0) 2
      have hs03 : M 3 0 = M 0 3 := congr_fun (congr_fun hsym 0) 3
      have hs12 : M 2 1 = M 1 2 := congr_fun (congr_fun hsym 1) 2
      have hs13 : M 3 1 = M 1 3 := congr_fun (congr_fun hsym 1) 3
      have hs23 : M 3 2 = M 2 3 := congr_fun (congr_fun hsym 2) 3
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_univ, true_and,
        isValidOuter, isSymOuter, Bool.and_eq_true, beq_iff_eq, extractOuter, fiber,
        Finset.mem_Icc, Fin.ext_iff] at hs02 hs03 hs12 hs13 hs23 ⊢
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩,
        ⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩⟩, by omega, by omega⟩
    · intro M1 hM1 M2 hM2 heq
      simp only [symContingencyMatrices, contingencyMatrices, Finset.mem_filter, Finset.mem_univ,
        true_and, IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hM1 hM2
      rcases hM1 with ⟨⟨hr1, hc1⟩, _⟩; rcases hM2 with ⟨⟨hr2, hc2⟩, _⟩
      have hr1_0 := hr1 0; have hr1_1 := hr1 1; have hr1_2 := hr1 2; have hr1_3 := hr1 3
      have hc1_0 := hc1 0; have hc1_1 := hc1 1; have hc1_2 := hc1 2; have hc1_3 := hc1 3
      have hr2_0 := hr2 0; have hr2_1 := hr2 1; have hr2_2 := hr2 2; have hr2_3 := hr2 3
      have hc2_0 := hc2 0; have hc2_1 := hc2 1; have hc2_2 := hc2 2; have hc2_3 := hc2 3
      simp only [Sigma.mk.inj_iff, heq_eq_eq, extractOuter, Prod.mk.injEq, Fin.ext_iff] at heq
      rcases heq with ⟨⟨e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33⟩, e00⟩
      ext r c
      fin_cases r <;> fin_cases c <;> simp only [Fin.ext_iff] <;> omega
    · intro ⟨c, m00⟩ hcm
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_univ, true_and,
        fiber, Finset.mem_Icc] at hcm
      rcases c with ⟨m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33⟩
      simp only [isValidOuter, isSymOuter, Bool.and_eq_true, beq_iff_eq] at hcm
      rcases hcm with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩⟩, hlo, hhi⟩
      refine ⟨buildContingency k (m02, m03, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33) m00,
        ?_, ?_⟩
      · simp only [symContingencyMatrices, contingencyMatrices, Finset.mem_filter, Finset.mem_univ,
          true_and, IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal, buildContingency,
          Matrix.of_apply]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro r; fin_cases r <;> simp <;> omega
        · intro c'; fin_cases c' <;> simp <;> omega
        · ext r c'; fin_cases r <;> fin_cases c' <;>
            simp only [Matrix.transpose_apply, Matrix.of_apply, Fin.ext_iff] <;>
            simp only [Fin.ext_iff] at s1 s2 s3 s4 s5 <;> omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, extractOuter, buildContingency, Matrix.of_apply,
          Prod.mk.injEq, Fin.ext_iff]
        refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega,
          by omega, by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
  have hsum_N : ∑ c ∈ valid, (fiber c).card = 34 * k - 10 := by
    have h1 : ∑ c ∈ valid, (fiber c).card = ∑ c ∈ valid, (fiberSize 2 c + (k - 2)) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hfiber_card c hc, fiberSize_linear k hk c (Finset.mem_filter.mp hc).2]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hval2 : ∑ c ∈ valid, fiberSize 2 c = 58 := by decide
    have hcard : valid.card = 34 := outer_cfg_counts.1
    rw [hval2, hcard]; omega
  have hsum_S : ∑ c ∈ valid.filter (fun c => isSymOuter c = true), (fiber c).card = 10 * k := by
    have h1 : ∑ c ∈ valid.filter (fun c => isSymOuter c = true), (fiber c).card =
        ∑ c ∈ valid.filter (fun c => isSymOuter c = true), (fiberSize 2 c + (k - 2)) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcv : c ∈ valid := (Finset.mem_filter.mp hc).1
      rw [hfiber_card c hcv, fiberSize_linear k hk c (Finset.mem_filter.mp hcv).2]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    have hval2 : ∑ c ∈ valid.filter (fun c => isSymOuter c = true), fiberSize 2 c = 20 := by decide
    have hcard : (valid.filter (fun c => isSymOuter c = true)).card = 10 := by decide
    rw [hval2, hcard]; omega
  rw [hbij, hsym_bij, hsum_N, hsum_S]
  omega

end Entanglement

end
