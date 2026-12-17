/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Entanglement.MainTheorems

open Entanglement
open scoped ComplexOrder

theorem theorem_1_1_npt_bound_entanglement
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
            (1 + Real.sqrt 2) / 4 :=
  Entanglement.theorem_1_1_npt_bound_entanglement_proof d hd α hα_lo hα_hi

theorem theorem_1_2_contingency_counts (k : ℕ) (hk : 2 ≤ k) :
    (contingencyMatrices k).card = 34 * k - 10 ∧
    (symContingencyMatrices k).card = 10 * k ∧
    ((contingencyMatrices k).card + (symContingencyMatrices k).card) / 2 = 22 * k - 5 :=
  Entanglement.theorem_1_2_contingency_counts_proof k hk

theorem corollary_1_3_universal_npt_bound_entanglement (d : ℕ) (hd : 4 ≤ d) :
    ∃ α : ℝ,
      alphaStar d ≤ α ∧
      α < -(1 : ℝ) / (d : ℝ) ∧
      IsNPTBoundEntangled (wernerState d α) :=
  Entanglement.corollary_1_3_universal_npt_bound_entanglement d hd
