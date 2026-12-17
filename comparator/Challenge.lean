/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Challenge Statements (Locked Main Theorems)

This file locks the exact statements of the principal results of
*NPT Bound Entanglement via Symmetric-Power Choi Sandwiches*:
1. `theorem_1_1_npt_bound_entanglement` (Theorem 1.1, `d ≥ 4`)
2. `theorem_1_2_contingency_counts` (Theorem 1.2 / Lemma 4.3)
3. `corollary_1_3_universal_npt_bound_entanglement` (Corollary 1.3, non-empty existence for `d ≥ 4`)
-/

open scoped Matrix BigOperators ComplexOrder
open Entanglement

/-- **Theorem 1.1 (NPT Bound Entangled Werner States in Every Dimension `d ≥ 4`)**.
For every integer `d ≥ 4` and every `α ∈ [α_*(d), -1/d)`:
1. `ρ(d, α)` is NPT bound entangled (`PosSemidef`, unit trace, `IsNPT`, and
   `¬ IsSeparablyDistillable`);
2. For every `n ≥ 1`, every separable operation `E` with `0 < (Tr E(ρ(d, α)^{⊗ n})).re`,
   and every maximally entangled two-qubit Bell state `|ψ⟩`, the normalized output
   `τ = (Tr E(ρ(d, α)^{⊗ n}))⁻¹ • E(ρ(d, α)^{⊗ n})` satisfies
   `⟨ψ|τ|ψ⟩ ≤ (1 + √2) / 4`. -/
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
            (1 + Real.sqrt 2) / 4 := by
  sorry

/-- **Theorem 1.2 / Lemma 4.3 (Contingency-Matrix and Hermitian Commutant Dimensions)**.
For every integer `k ≥ 2`, the number of `4 × 4` nonnegative integer contingency matrices
with row and column marginals `(k, k, 1, 1)` is `N(k) = 34k - 10`, the number of symmetric
contingency matrices is `S(k) = 10k`, and the dimension of the real symmetric (Hermitian)
`U(d)`-commutant is `K(k) = (N(k) + S(k)) / 2 = 22k - 5`. -/
theorem theorem_1_2_contingency_counts (k : ℕ) (hk : 2 ≤ k) :
    (contingencyMatrices k).card = 34 * k - 10 ∧
    (symContingencyMatrices k).card = 10 * k ∧
    ((contingencyMatrices k).card + (symContingencyMatrices k).card) / 2 = 22 * k - 5 := by
  sorry

/-- **Corollary 1.3 (Existence of NPT Bound Entangled Werner States for Every `d ≥ 4`)**.
For every integer `d ≥ 4`, the parameter interval `[α_*(d), -1/d)` is nonempty and contains
an NPT bound entangled Werner state `ρ(d, α)`. -/
theorem corollary_1_3_universal_npt_bound_entanglement (d : ℕ) (hd : 4 ≤ d) :
    ∃ α : ℝ,
      alphaStar d ≤ α ∧
      α < -(1 : ℝ) / (d : ℝ) ∧
      IsNPTBoundEntangled (wernerState d α) := by
  sorry
