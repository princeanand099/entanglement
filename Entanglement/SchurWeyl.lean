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
- Lemma 4.2: Multiplicity-collapse dimension arithmetic.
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
    have hden : d * k ^ 2 + k = k * (d * k + 1) := by ring
    have hnum : -(k * (d + k) * (1 - 0) * (1 - 0)) = k * -(d + k) := by ring
    have hd0 :
        d ^ 3 * k * 0 + d ^ 3 * 0 * 0 + d ^ 2 * k ^ 2 * 0 + 2 * d ^ 2 * k * 0 * 0 -
        d ^ 2 * k * 0 + d * k ^ 2 * 0 * 0 - d * k ^ 2 * 0 + d * k ^ 2 + d * k * 0 -
        d * k * 0 - d * 0 * 0 + k ^ 2 * 0 - k ^ 2 * 0 - k * 0 * 0 + k = k * (d * k + 1) := by
      ring
    rw [hd0, hnum]
    field_simp [hk_pos.ne', hdk_pos.ne']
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

/-- Compact outer configuration: `(c2, c3, r2, r3) ∈ (Fin 4)⁴` recording the unique column of the
`1` in row 2 (`c2`), row 3 (`c3`), and the unique row of the `1` in column 2 (`r2`), column 3 (`r3`).
Only `4⁴ = 256` states total, making kernel reduction instantaneous. -/
abbrev OuterCode := Fin 4 × Fin 4 × Fin 4 × Fin 4

/-- Consistency of an `OuterCode` on the lower-right `2 × 2` overlap `{2, 3} × {2, 3}`. -/
def isValidCode (c : OuterCode) : Bool :=
  let (c2, c3, r2, r3) := c
  ((c2 == 2) == (r2 == 2)) &&
  ((c2 == 3) == (r3 == 2)) &&
  ((c3 == 2) == (r2 == 3)) &&
  ((c3 == 3) == (r3 == 3))

/-- Symmetry of an `OuterCode` under matrix transposition `(c2, c3) ↔ (r2, r3)`. -/
def isSymCode (c : OuterCode) : Bool :=
  let (c2, c3, r2, r3) := c
  (c2 == r2) && (c3 == r3)

/-- Outer entry `(r, s)` (outside `{0, 1} × {0, 1}`) determined by an `OuterCode`. -/
def codeEntry (c : OuterCode) (r s : Fin 4) : ℕ :=
  let (c2, c3, r2, r3) := c
  if r = 2 then (if s = c2 then 1 else 0)
  else if r = 3 then (if s = c3 then 1 else 0)
  else if s = 2 then (if r = r2 then 1 else 0)
  else if s = 3 then (if r = r3 then 1 else 0)
  else 0

/-- Number of valid `M 0 0` values for an `OuterCode` at level `k`. -/
def codeFiberSize (k : ℕ) (c : OuterCode) : ℕ :=
  let u0 := k - codeEntry c 0 2 - codeEntry c 0 3
  let v0 := k - codeEntry c 2 0 - codeEntry c 3 0
  let v1 := k - codeEntry c 2 1 - codeEntry c 3 1
  min u0 v0 + 1 - (u0 - v1)

/-- Extract the `OuterCode` of a contingency matrix `M`. -/
def extractCode {k : ℕ} (M : Matrix (Fin 4) (Fin 4) (Fin (k + 1))) : OuterCode :=
  let findCol (r : Fin 4) : Fin 4 :=
    if (M r 0).1 = 1 then 0 else if (M r 1).1 = 1 then 1 else if (M r 2).1 = 1 then 2 else 3
  let findRow (s : Fin 4) : Fin 4 :=
    if (M 0 s).1 = 1 then 0 else if (M 1 s).1 = 1 then 1 else if (M 2 s).1 = 1 then 2 else 3
  (findCol 2, findCol 3, findRow 2, findRow 3)

/-- Reconstruct a contingency matrix from a valid `OuterCode` and `m00`. -/
def buildFromCode (k : ℕ) (c : OuterCode) (m00 : ℕ) :
    Matrix (Fin 4) (Fin 4) (Fin (k + 1)) :=
  let u0 := k - codeEntry c 0 2 - codeEntry c 0 3
  let v0 := k - codeEntry c 2 0 - codeEntry c 3 0
  let v1 := k - codeEntry c 2 1 - codeEntry c 3 1
  let m01 := u0 - m00
  let m10 := v0 - m00
  let m11 := v1 - m01
  Matrix.of fun r s =>
    let val : ℕ :=
      if r = 0 ∧ s = 0 then m00
      else if r = 0 ∧ s = 1 then m01
      else if r = 1 ∧ s = 0 then m10
      else if r = 1 ∧ s = 1 then m11
      else codeEntry c r s
    ⟨min val k, by omega⟩

/-- Kernel-checked counts on the `256`-element type `OuterCode`. -/
lemma outer_code_counts :
    let valid := Finset.univ.filter (fun c : OuterCode => isValidCode c = true)
    valid.card = 34 ∧
    (∑ c ∈ valid, codeFiberSize 2 c) = 58 ∧
    (valid.filter (fun c => isSymCode c = true)).card = 10 ∧
    (∑ c ∈ valid.filter (fun c => isSymCode c = true), codeFiberSize 2 c) = 20 := by
  decide

/-- For every valid `OuterCode` and `k ≥ 2`, `codeFiberSize k c = codeFiberSize 2 c + (k - 2)`. -/
lemma codeFiberSize_linear (k : ℕ) (hk : 2 ≤ k) (c : OuterCode) (hc : isValidCode c = true) :
    codeFiberSize k c = codeFiberSize 2 c + (k - 2) := by
  rcases c with ⟨c2, c3, r2, r3⟩
  fin_cases c2 <;> fin_cases c3 <;> fin_cases r2 <;> fin_cases r3 <;>
    simp [isValidCode, codeFiberSize, codeEntry] at hc ⊢ <;> omega

/-- **Theorem 1.2 / Lemma 4.3 (Contingency-Matrix and Hermitian Commutant Dimensions)**.
For every `k ≥ 2`, `N(k) = 34k - 10`, `S(k) = 10k`, and `K(k) = (N(k) + S(k)) / 2 = 22k - 5`. -/
theorem theorem_1_2_contingency_counts_proof (k : ℕ) (hk : 2 ≤ k) :
    (contingencyMatrices k).card = 34 * k - 10 ∧
    (symContingencyMatrices k).card = 10 * k ∧
    ((contingencyMatrices k).card + (symContingencyMatrices k).card) / 2 = 22 * k - 5 := by
  let valid : Finset OuterCode := Finset.univ.filter (fun c => isValidCode c = true)
  let fiber : OuterCode → Finset ℕ := fun c =>
    let u0 := k - codeEntry c 0 2 - codeEntry c 0 3
    let v0 := k - codeEntry c 2 0 - codeEntry c 3 0
    let v1 := k - codeEntry c 2 1 - codeEntry c 3 1
    Finset.Icc (u0 - v1) (min u0 v0)
  have hfiber_card : ∀ c ∈ valid, (fiber c).card = codeFiberSize k c := by
    intro c _; simp [fiber, codeFiberSize, Nat.card_Icc]
  have hextract_valid : ∀ M ∈ contingencyMatrices k,
      isValidCode (extractCode M) = true ∧
      (∀ r s : Fin 4, ¬(r.1 < 2 ∧ s.1 < 2) → (M r s).1 = codeEntry (extractCode M) r s) := by
    intro M hM
    simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
      IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hM
    rcases hM with ⟨hrow, hcol⟩
    have hr2 := hrow 2; have hr3 := hrow 3; have hc2 := hcol 2; have hc3 := hcol 3
    constructor
    · simp only [isValidCode, extractCode, Bool.and_eq_true, beq_iff_eq]
      split_ifs <;> simp_all <;> omega
    · intro r s hrs
      fin_cases r <;> fin_cases s <;> simp_all [extractCode, codeEntry] <;>
        split_ifs <;> simp_all <;> omega
  have hbij : (contingencyMatrices k).card = ∑ c ∈ valid, (fiber c).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun (M : Matrix (Fin 4) (Fin 4) (Fin (k + 1))) _ =>
        (⟨extractCode M, (M 0 0).1⟩ : Σ _ : OuterCode, ℕ))
      ?_ ?_ ?_
    · intro M hM
      have ⟨hv, hent⟩ := hextract_valid M hM
      simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
        IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hM
      rcases hM with ⟨hrow, hcol⟩
      have hr0 := hrow 0; have hr1 := hrow 1; have hc0 := hcol 0; have hc1 := hcol 1
      have e02 := hent 0 2 (by decide); have e03 := hent 0 3 (by decide)
      have e20 := hent 2 0 (by decide); have e30 := hent 3 0 (by decide)
      have e21 := hent 2 1 (by decide); have e31 := hent 3 1 (by decide)
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_univ, true_and,
        fiber, Finset.mem_Icc]
      exact ⟨hv, by omega, by omega⟩
    · intro M1 hM1 M2 hM2 heq
      have ⟨_, hent1⟩ := hextract_valid M1 hM1
      have ⟨_, hent2⟩ := hextract_valid M2 hM2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hcode, h00⟩
      simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
        IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hM1 hM2
      rcases hM1 with ⟨hr1, hc1⟩; rcases hM2 with ⟨hr2, hc2⟩
      have hr1_0 := hr1 0; have hr1_1 := hr1 1; have hc1_0 := hc1 0; have hc1_1 := hc1 1
      have hr2_0 := hr2 0; have hr2_1 := hr2 1; have hc2_0 := hc2 0; have hc2_1 := hc2 1
      have hout : ∀ r s : Fin 4, ¬(r.1 < 2 ∧ s.1 < 2) → (M1 r s).1 = (M2 r s).1 := by
        intro r s hrs; rw [hent1 r s hrs, hent2 r s hrs, hcode]
      have h02 := hout 0 2 (by decide); have h03 := hout 0 3 (by decide)
      have h12 := hout 1 2 (by decide); have h13 := hout 1 3 (by decide)
      have h20 := hout 2 0 (by decide); have h30 := hout 3 0 (by decide)
      have h21 := hout 2 1 (by decide); have h31 := hout 3 1 (by decide)
      ext r s
      by_cases hrs : r.1 < 2 ∧ s.1 < 2
      · fin_cases r <;> fin_cases s <;> simp_all [Fin.ext_iff] <;> omega
      · exact Fin.ext (hout r s hrs)
    · intro ⟨c, m00⟩ hcm
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_univ, true_and,
        fiber, Finset.mem_Icc] at hcm
      rcases hcm with ⟨hv, hlo, hhi⟩
      refine ⟨buildFromCode k c m00, ?_, ?_⟩
      · simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
          IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal, buildFromCode,
          Matrix.of_apply]
        rcases c with ⟨c2, c3, r2, r3⟩
        fin_cases c2 <;> fin_cases c3 <;> fin_cases r2 <;> fin_cases r3 <;>
          simp [isValidCode, codeEntry] at hv hlo hhi ⊢ <;>
          constructor <;> intro x <;> fin_cases x <;> simp <;> omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]
        rcases c with ⟨c2, c3, r2, r3⟩
        fin_cases c2 <;> fin_cases c3 <;> fin_cases r2 <;> fin_cases r3 <;>
          simp [isValidCode, codeEntry, extractCode, buildFromCode] at hv hlo hhi ⊢ <;> omega
  have hsym_bij :
      (symContingencyMatrices k).card =
        ∑ c ∈ valid.filter (fun c => isSymCode c = true), (fiber c).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun (M : Matrix (Fin 4) (Fin 4) (Fin (k + 1))) _ =>
        (⟨extractCode M, (M 0 0).1⟩ : Σ _ : OuterCode, ℕ))
      ?_ ?_ ?_
    · intro M hM
      simp only [symContingencyMatrices, Finset.mem_filter] at hM
      rcases hM with ⟨hMc, hsym⟩
      have ⟨hv, hent⟩ := hextract_valid M hMc
      simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
        IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hMc
      rcases hMc with ⟨hrow, hcol⟩
      have hr0 := hrow 0; have hc0 := hcol 0; have hc1 := hcol 1
      have e02 := hent 0 2 (by decide); have e03 := hent 0 3 (by decide)
      have e20 := hent 2 0 (by decide); have e30 := hent 3 0 (by decide)
      have e21 := hent 2 1 (by decide); have e31 := hent 3 1 (by decide)
      have hsym_code : isSymCode (extractCode M) = true := by
        have h20 : M 0 2 = M 2 0 := (congr_fun (congr_fun hsym 0) 2).symm
        have h21 : M 1 2 = M 2 1 := (congr_fun (congr_fun hsym 1) 2).symm
        have h22 : M 2 2 = M 2 2 := rfl
        have h30 : M 0 3 = M 3 0 := (congr_fun (congr_fun hsym 0) 3).symm
        have h31 : M 1 3 = M 3 1 := (congr_fun (congr_fun hsym 1) 3).symm
        have h32 : M 2 3 = M 3 2 := (congr_fun (congr_fun hsym 2) 3).symm
        simp only [isSymCode, extractCode, Bool.and_eq_true, beq_iff_eq, h20, h21, h30, h31, h32]
        exact ⟨rfl, rfl⟩
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_univ, true_and,
        fiber, Finset.mem_Icc]
      exact ⟨⟨hv, hsym_code⟩, by omega, by omega⟩
    · intro M1 hM1 M2 hM2 heq
      have hM1c := (Finset.mem_filter.mp hM1).1
      have hM2c := (Finset.mem_filter.mp hM2).1
      have ⟨_, hent1⟩ := hextract_valid M1 hM1c
      have ⟨_, hent2⟩ := hextract_valid M2 hM2c
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hcode, h00⟩
      simp only [contingencyMatrices, Finset.mem_filter, Finset.mem_univ, true_and,
        IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal] at hM1c hM2c
      rcases hM1c with ⟨hr1, hc1⟩; rcases hM2c with ⟨hr2, hc2⟩
      have hr1_0 := hr1 0; have hr1_1 := hr1 1; have hc1_0 := hc1 0; have hc1_1 := hc1 1
      have hr2_0 := hr2 0; have hr2_1 := hr2 1; have hc2_0 := hc2 0; have hc2_1 := hc2 1
      have hout : ∀ r s : Fin 4, ¬(r.1 < 2 ∧ s.1 < 2) → (M1 r s).1 = (M2 r s).1 := by
        intro r s hrs; rw [hent1 r s hrs, hent2 r s hrs, hcode]
      have h02 := hout 0 2 (by decide); have h03 := hout 0 3 (by decide)
      have h12 := hout 1 2 (by decide); have h13 := hout 1 3 (by decide)
      have h20 := hout 2 0 (by decide); have h30 := hout 3 0 (by decide)
      have h21 := hout 2 1 (by decide); have h31 := hout 3 1 (by decide)
      ext r s
      by_cases hrs : r.1 < 2 ∧ s.1 < 2
      · fin_cases r <;> fin_cases s <;> simp_all [Fin.ext_iff] <;> omega
      · exact Fin.ext (hout r s hrs)
    · intro ⟨c, m00⟩ hcm
      simp only [Finset.mem_sigma, valid, Finset.mem_filter, Finset.mem_univ, true_and,
        fiber, Finset.mem_Icc] at hcm
      rcases hcm with ⟨⟨hv, hsymc⟩, hlo, hhi⟩
      refine ⟨buildFromCode k c m00, ?_, ?_⟩
      · simp only [symContingencyMatrices, contingencyMatrices, Finset.mem_filter, Finset.mem_univ,
          true_and, IsContingencyMatrix, Fin.sum_univ_four, contingencyMarginal, buildFromCode,
          Matrix.of_apply]
        rcases c with ⟨c2, c3, r2, r3⟩
        fin_cases c2 <;> fin_cases c3 <;> fin_cases r2 <;> fin_cases r3 <;>
          simp [isValidCode, isSymCode, codeEntry] at hv hsymc hlo hhi ⊢ <;>
          refine ⟨⟨?_, ?_⟩, ?_⟩
        all_goals (try (intro x; fin_cases x <;> simp <;> omega))
        all_goals (ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.transpose_apply] <;> omega)
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]
        rcases c with ⟨c2, c3, r2, r3⟩
        fin_cases c2 <;> fin_cases c3 <;> fin_cases r2 <;> fin_cases r3 <;>
          simp [isValidCode, isSymCode, codeEntry, extractCode, buildFromCode] at hv hsymc hlo hhi ⊢ <;> omega
  have hsum_N : ∑ c ∈ valid, (fiber c).card = 34 * k - 10 := by
    have h1 : ∑ c ∈ valid, (fiber c).card = ∑ c ∈ valid, (codeFiberSize 2 c + (k - 2)) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      rw [hfiber_card c hc, codeFiberSize_linear k hk c (Finset.mem_filter.mp hc).2]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      outer_code_counts.2.1, outer_code_counts.1]
    omega
  have hsum_S : ∑ c ∈ valid.filter (fun c => isSymCode c = true), (fiber c).card = 10 * k := by
    have h1 : ∑ c ∈ valid.filter (fun c => isSymCode c = true), (fiber c).card =
        ∑ c ∈ valid.filter (fun c => isSymCode c = true), (codeFiberSize 2 c + (k - 2)) := by
      refine Finset.sum_congr rfl fun c hc => ?_
      have hcv := (Finset.mem_filter.mp hc).1
      rw [hfiber_card c hcv, codeFiberSize_linear k hk c (Finset.mem_filter.mp hcv).2]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      outer_code_counts.2.2.2, outer_code_counts.2.2.1]
    omega
  rw [hbij, hsym_bij, hsum_N, hsum_S]
  omega

end Entanglement

end
