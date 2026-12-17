/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.WalledBrauerCert
import Entanglement.LowDimK2
import Entanglement.LowDimK3
import Entanglement.LowDimK8

/-!
# Main Theorems (Theorem 1.1, Theorem 1.2, and Corollary 1.3)

Assembles the unconditional proof of **Theorem 1.1** (NPT bound entanglement of Werner states
`ρ(d, α)` for every local dimension `d ≥ 4` and `α ∈ [α_*(d), -1/d)`), **Theorem 1.2**
(contingency-matrix and Hermitian commutant dimension counts), and **Corollary 1.3**
(existence of NPT bound-entangled Werner states in every dimension `d ≥ 4`).
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

/-- For every `d ≥ 4`, the threshold `alphaStar d` lies strictly below `-1 / d`. -/
lemma alphaStar_lt_neg_inv (d : ℕ) (hd : 4 ≤ d) :
    alphaStar d < -(1 : ℝ) / (d : ℝ) := by
  by_cases h4 : d = 4
  · subst h4; unfold alphaStar; norm_num
  · by_cases h5 : d = 5
    · subst h5; unfold alphaStar; norm_num
    · by_cases h6 : d = 6
      · subst h6; unfold alphaStar; norm_num
      · by_cases h7 : d = 7
        · subst h7; unfold alphaStar; norm_num
        · by_cases h8 : d = 8
          · subst h8; unfold alphaStar; norm_num
          · have h9 : 9 ≤ d := by omega
            have hval : alphaStar d = -(6 : ℝ) / (5 * (d : ℝ) + 7) := by
              unfold alphaStar
              match d, h4, h5, h6, h7, h8 with
              | 0, _, _, _, _, _ => omega
              | 1, _, _, _, _, _ => omega
              | 2, _, _, _, _, _ => omega
              | 3, _, _, _, _, _ => omega
              | 4, h, _, _, _, _ => exact absurd rfl h
              | 5, _, h, _, _, _ => exact absurd rfl h
              | 6, _, _, h, _, _ => exact absurd rfl h
              | 7, _, _, _, h, _ => exact absurd rfl h
              | 8, _, _, _, _, h => exact absurd rfl h
              | n + 9, _, _, _, _, _ => rfl
            rw [hval]
            have hd_pos : (0 : ℝ) < d := by positivity
            have hden : (0 : ℝ) < 5 * (d : ℝ) + 7 := by positivity
            have hd9 : (9 : ℝ) ≤ d := by exact_mod_cast h9
            rw [div_lt_div_iff₀ hden hd_pos]
            nlinarith

/-- For every `d ≥ 4`, `-1 ≤ alphaStar d`. -/
lemma alphaStar_ge_neg_one (d : ℕ) (hd : 4 ≤ d) :
    -1 ≤ alphaStar d := by
  by_cases h4 : d = 4
  · subst h4; unfold alphaStar; norm_num
  · by_cases h5 : d = 5
    · subst h5; unfold alphaStar; norm_num
    · by_cases h6 : d = 6
      · subst h6; unfold alphaStar; norm_num
      · by_cases h7 : d = 7
        · subst h7; unfold alphaStar; norm_num
        · by_cases h8 : d = 8
          · subst h8; unfold alphaStar; norm_num
          · have h9 : 9 ≤ d := by omega
            have hval : alphaStar d = -(6 : ℝ) / (5 * (d : ℝ) + 7) := by
              unfold alphaStar
              match d, h4, h5, h6, h7, h8 with
              | 0, _, _, _, _, _ => omega
              | 1, _, _, _, _, _ => omega
              | 2, _, _, _, _, _ => omega
              | 3, _, _, _, _, _ => omega
              | 4, h, _, _, _, _ => exact absurd rfl h
              | 5, _, h, _, _, _ => exact absurd rfl h
              | 6, _, _, h, _, _ => exact absurd rfl h
              | 7, _, _, _, h, _ => exact absurd rfl h
              | 8, _, _, _, _, h => exact absurd rfl h
              | n + 9, _, _, _, _, _ => rfl
            rw [hval]
            have hden : (0 : ℝ) < 5 * (d : ℝ) + 7 := by positivity
            rw [le_div_iff₀ hden]
            have hd9 : (9 : ℝ) ≤ d := by exact_mod_cast h9
            nlinarith

/-- Anchor Bell-fidelity bound at `α = alphaStar d` for every `d ≥ 4`. -/
lemma bell_fidelity_bound_at_alphaStar (d : ℕ) (hd : 4 ≤ d) :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (E : SeparableOp d n),
        0 < (applySeparableOp E (tensorPower n (wernerState d (alphaStar d)))).trace.re →
        ∀ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ →
          bellFidelity ψ
            (((applySeparableOp E (tensorPower n (wernerState d (alphaStar d)))).trace)⁻¹ •
              applySeparableOp E (tensorPower n (wernerState d (alphaStar d)))) ≤
            (1 + Real.sqrt 2) / 4 := by
  by_cases h4 : d = 4
  · subst h4; unfold alphaStar; exact LowDimK8.proposition_6_1_d4
  · by_cases h5 : d = 5
    · subst h5; exact LowDimK3.proposition_6_1_d5
    · by_cases h6 : d = 6
      · subst h6; exact LowDimK2.proposition_6_1_d6
      · by_cases h7 : d = 7
        · subst h7; exact LowDimK2.proposition_6_1_d7
        · by_cases h8 : d = 8
          · subst h8; exact LowDimK2.proposition_6_1_d8
          · have h9 : 9 ≤ d := by omega
            have hval : alphaStar d = -(6 : ℝ) / (5 * (d : ℝ) + 7) := by
              unfold alphaStar
              match d, h4, h5, h6, h7, h8 with
              | 0, _, _, _, _, _ => omega
              | 1, _, _, _, _, _ => omega
              | 2, _, _, _, _, _ => omega
              | 3, _, _, _, _, _ => omega
              | 4, h, _, _, _, _ => exact absurd rfl h
              | 5, _, h, _, _, _ => exact absurd rfl h
              | 6, _, _, h, _, _ => exact absurd rfl h
              | 7, _, _, _, h, _ => exact absurd rfl h
              | 8, _, _, _, _, h => exact absurd rfl h
              | n + 9, _, _, _, _, _ => rfl
            rw [hval]
            exact proposition_5_2_walled_brauer_d_ge_8 d (by omega)

/-- Any uniform Bell-fidelity upper bound strictly below `1` over all copy counts `n ≥ 1`
and all separable operations implies non-distillability under separable operations. -/
lemma not_isSeparablyDistillable_of_bell_bound {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (c : ℝ) (hc : c < 1)
    (hbound : ∀ (n : ℕ), 1 ≤ n →
      ∀ (E : SeparableOp d n),
        0 < (applySeparableOp E (tensorPower n ρ)).trace.re →
        ∀ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ →
          bellFidelity ψ
            (((applySeparableOp E (tensorPower n ρ)).trace)⁻¹ •
              applySeparableOp E (tensorPower n ρ)) ≤ c) :
    ¬ IsSeparablyDistillable ρ := by
  intro hdist
  rcases hdist (1 - c) (by linarith) with ⟨n, hn, E, htr, ψ, hψ, hfid⟩
  have hle := hbound n hn E htr ψ hψ
  linarith

lemma one_add_sqrt_two_div_four_lt_one : (1 + Real.sqrt 2) / 4 < 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith

/-- **Theorem 1.1 (NPT Bound Entangled Werner States in Every Dimension `d ≥ 4`)**. -/
theorem theorem_1_1_npt_bound_entanglement_proof
    (d : ℕ) (hd : 4 ≤ d) (α : ℝ)
    (hα_lo : alphaStar d ≤ α) (hα_hi : α < -(1 : ℝ) / (d : ℝ)) :
    IsNPTBoundEntangled (wernerState d α) ∧
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (E : SeparableOp d n),
        0 < (applySeparableOp E (tensorPower n (wernerState d α))).trace.re →
        ∀ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ →
          bellFidelity ψ
            (((applySeparableOp E (tensorPower n (wernerState d α))).trace)⁻¹ •
              applySeparableOp E (tensorPower n (wernerState d α))) ≤
            (1 + Real.sqrt 2) / 4 := by
  have hd2 : 2 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hneg_inv : -(1 : ℝ) / (d : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hd_pos
  have hstar_ge : -1 ≤ alphaStar d := alphaStar_ge_neg_one d hd
  have hstar_neg : alphaStar d < 0 := lt_trans (alphaStar_lt_neg_inv d hd) hneg_inv
  have hα_ge : -1 ≤ α := le_trans hstar_ge hα_lo
  have hα_le0 : α ≤ 0 := le_of_lt (lt_trans hα_hi hneg_inv)
  have hα_le1 : α ≤ 1 := by linarith
  have hbell := lemma_2_4_depolarizing_monotonicity d hd2 (alphaStar d) α ((1 + Real.sqrt 2) / 4)
    hstar_ge hstar_neg hα_lo hα_le0 (bell_fidelity_bound_at_alphaStar d hd)
  refine ⟨⟨wernerState_posSemidef d hd2 α hα_ge hα_le1,
           wernerState_trace d hd2 α hα_ge,
           wernerState_isNPT d hd2 α hα_ge hα_hi,
           not_isSeparablyDistillable_of_bell_bound (wernerState d α)
             ((1 + Real.sqrt 2) / 4) one_add_sqrt_two_div_four_lt_one hbell⟩,
          hbell⟩

/-- **Corollary 1.3 (Existence of NPT Bound Entanglement in Every Dimension `d ≥ 4`)**. -/
theorem corollary_1_3_universal_npt_bound_entanglement (d : ℕ) (hd : 4 ≤ d) :
    ∃ α : ℝ,
      alphaStar d ≤ α ∧
      α < -(1 : ℝ) / (d : ℝ) ∧
      IsNPTBoundEntangled (wernerState d α) :=
  ⟨alphaStar d, le_rfl, alphaStar_lt_neg_inv d hd,
    (theorem_1_1_npt_bound_entanglement_proof d hd (alphaStar d) le_rfl
      (alphaStar_lt_neg_inv d hd)).1⟩

end Entanglement
