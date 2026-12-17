/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.MainTheorems

/-!
# Sanity Checks (Non-Vacuity & Small-Case Unit Tests)

Verifies non-vacuity of the hypotheses of Theorem 1.1 (`d = 4, 5, 6, 7, 8, 9`) and
concrete small-case evaluations of Theorem 1.2 (`k = 2, 3, 4`).
-/

open Entanglement
open scoped ComplexOrder

example : alphaStar 4 < -(1 : ℝ) / 4 := alphaStar_lt_neg_inv 4 (by omega)
example : alphaStar 5 < -(1 : ℝ) / 5 := alphaStar_lt_neg_inv 5 (by omega)
example : alphaStar 6 < -(1 : ℝ) / 6 := alphaStar_lt_neg_inv 6 (by omega)
example : alphaStar 7 < -(1 : ℝ) / 7 := alphaStar_lt_neg_inv 7 (by omega)
example : alphaStar 8 < -(1 : ℝ) / 8 := alphaStar_lt_neg_inv 8 (by omega)
example : alphaStar 9 < -(1 : ℝ) / 9 := alphaStar_lt_neg_inv 9 (by omega)

example : (wernerState 4 (alphaStar 4)).PosSemidef ∧
    (wernerState 4 (alphaStar 4)).trace = 1 ∧
    IsNPT (wernerState 4 (alphaStar 4)) := by
  have h := theorem_1_1_npt_bound_entanglement_proof 4 (by omega) (alphaStar 4) le_rfl
    (alphaStar_lt_neg_inv 4 (by omega))
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

example : (wernerState 5 (alphaStar 5)).PosSemidef ∧
    (wernerState 5 (alphaStar 5)).trace = 1 ∧
    IsNPT (wernerState 5 (alphaStar 5)) := by
  have h := theorem_1_1_npt_bound_entanglement_proof 5 (by omega) (alphaStar 5) le_rfl
    (alphaStar_lt_neg_inv 5 (by omega))
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩

example : (wernerState 6 (alphaStar 6)).PosSemidef ∧ IsNPT (wernerState 6 (alphaStar 6)) := by
  have h := theorem_1_1_npt_bound_entanglement_proof 6 (by omega) (alphaStar 6) le_rfl
    (alphaStar_lt_neg_inv 6 (by omega))
  exact ⟨h.1.1, h.1.2.2.1⟩

example : (wernerState 8 (alphaStar 8)).PosSemidef ∧ IsNPT (wernerState 8 (alphaStar 8)) := by
  have h := theorem_1_1_npt_bound_entanglement_proof 8 (by omega) (alphaStar 8) le_rfl
    (alphaStar_lt_neg_inv 8 (by omega))
  exact ⟨h.1.1, h.1.2.2.1⟩

example : (contingencyMatrices 2).card = 58 ∧ (symContingencyMatrices 2).card = 20 := by
  have h := theorem_1_2_contingency_counts_proof 2 (by omega)
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩

example : (contingencyMatrices 3).card = 92 ∧ (symContingencyMatrices 3).card = 30 := by
  have h := theorem_1_2_contingency_counts_proof 3 (by omega)
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩

example : (contingencyMatrices 4).card = 126 ∧ (symContingencyMatrices 4).card = 40 := by
  have h := theorem_1_2_contingency_counts_proof 4 (by omega)
  exact ⟨by simpa using h.1, by simpa using h.2.1⟩
