/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Challenge Definitions for NPT Bound Entanglement via Symmetric-Power Choi Sandwiches

This file defines all mathematical objects required to state the principal theorems
(Theorem 1.1 for `d ≥ 4` and Theorem 1.2) of *NPT Bound Entanglement via Symmetric-Power
Choi Sandwiches* using only Lean core and Mathlib.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

/-- Kronecker product of two complex matrices. -/
def kronMat {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) : Matrix (m₁ × m₂) (n₁ × n₂) ℂ :=
  Matrix.of fun (i₁, i₂) (j₁, j₂) => A i₁ j₁ * B i₂ j₂

/-- The swap operator on `ℂ^d ⊗ ℂ^d`, sending `|i, j⟩` to `|j, i⟩`. -/
def swapMatrix (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun (i, j) (i', j') => if i = j' ∧ j = i' then 1 else 0

/-- The `d × d` Werner state `ρ(d, α) = (I_{d²} + α SWAP) / (d² + α d)` (Definition 2.3). -/
def wernerState (d : ℕ) (α : ℝ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹) •
    ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • swapMatrix d)

/-- Partial transposition on the second tensor factor of `ℂ^d ⊗ ℂ^d`. -/
def partialTransposeB {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun (i, j) (i', j') => ρ (i, j') (i', j)

/-- A bipartite operator on `ℂ^d ⊗ ℂ^d` has negative partial transpose (NPT) if its
second-factor transpose is not positive semidefinite. -/
def IsNPT {d : ℕ} (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  ¬ (partialTransposeB ρ).PosSemidef

/-- The `n`-fold tensor power `ρ^{⊗ n}` on `(ℂ^d)^{⊗ n} ⊗ (ℂ^d)^{⊗ n}`,
grouped as Alice's `n`-copy register tensored with Bob's `n`-copy register. -/
def tensorPower {d : ℕ} (n : ℕ)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix ((Fin n → Fin d) × (Fin n → Fin d)) ((Fin n → Fin d) × (Fin n → Fin d)) ℂ :=
  Matrix.of fun (a, b) (a', b') => ∏ k : Fin n, ρ (a k, b k) (a' k, b' k)

/-- A separable quantum operation from `(ℂ^d ⊗ ℂ^d)^{⊗ n}` to `ℂ² ⊗ ℂ²` (Subsection 2.2). -/
structure SeparableOp (d n : ℕ) where
  /-- Number of local Kraus terms. -/
  m : ℕ
  /-- Alice's local Kraus operators `(ℂ^d)^{⊗ n} → ℂ²`. -/
  A : Fin m → Matrix (Fin 2) (Fin n → Fin d) ℂ
  /-- Bob's local Kraus operators `(ℂ^d)^{⊗ n} → ℂ²`. -/
  B : Fin m → Matrix (Fin 2) (Fin n → Fin d) ℂ
  /-- Trace-nonincreasing condition `∑_r (A_r† A_r) ⊗ (B_r† B_r) ⪯ I`. -/
  traceNonIncreasing :
    ((1 : Matrix ((Fin n → Fin d) × (Fin n → Fin d))
                 ((Fin n → Fin d) × (Fin n → Fin d)) ℂ) -
      ∑ r : Fin m, kronMat ((A r)ᴴ * A r) ((B r)ᴴ * B r)).PosSemidef

/-- Action of a separable quantum operation `E` on an `n`-copy bipartite operator `X`. -/
def applySeparableOp {d n : ℕ} (E : SeparableOp d n)
    (X : Matrix ((Fin n → Fin d) × (Fin n → Fin d)) ((Fin n → Fin d) × (Fin n → Fin d)) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ r : Fin E.m, kronMat (E.A r) (E.B r) * X * (kronMat (E.A r) (E.B r))ᴴ

/-- A maximally entangled two-qubit Bell state `|Φ⟩ = (U ⊗ I₂)|Φ⁺⟩` with `U ∈ U(2)`. -/
def IsMaxEntangledTwoQubit (ψ : Fin 2 × Fin 2 → ℂ) : Prop :=
  ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
    U ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
    ψ = fun (i, j) => ((Real.sqrt 2 : ℂ)⁻¹) * U i j

/-- Fidelity `⟨ψ|τ|ψ⟩` (real part) of a two-qubit state `τ` with a pure state `|ψ⟩`. -/
def bellFidelity (ψ : Fin 2 × Fin 2 → ℂ)
    (τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  (star ψ ⬝ᵥ τ.mulVec ψ).re

/-- A bipartite state `ρ` on `ℂ^d ⊗ ℂ^d` is *separably distillable* if for every `ε > 0`
there exist a copy count `n ≥ 1`, a separable operation `E` with positive output trace on
`ρ^{⊗ n}`, and a maximally entangled two-qubit state `|ψ⟩` whose normalized output Bell
fidelity exceeds `1 - ε`. Since `LOCC ⊆ SEP`, any LOCC-distillable state is separably
distillable. -/
def IsSeparablyDistillable {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (n : ℕ), 1 ≤ n ∧
      ∃ (E : SeparableOp d n),
        0 < (applySeparableOp E (tensorPower n ρ)).trace.re ∧
        ∃ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ ∧
          1 - ε <
            bellFidelity ψ
              (((applySeparableOp E (tensorPower n ρ)).trace)⁻¹ •
                applySeparableOp E (tensorPower n ρ))

/-- A bipartite operator `ρ` on `ℂ^d ⊗ ℂ^d` is *NPT bound entangled* if it is a density
matrix (`PosSemidef` with unit trace), has negative partial transpose (`IsNPT ρ`), and is
not separably distillable (`¬ IsSeparablyDistillable ρ`). -/
def IsNPTBoundEntangled {d : ℕ}
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧ IsNPT ρ ∧ ¬ IsSeparablyDistillable ρ

/-- The rational NPT bound-entanglement threshold `α_*(d) < -1/d` of Theorem 1.1 (`d ≥ 4`). -/
def alphaStar (d : ℕ) : ℝ :=
  match d with
  | 4 => -(14504 : ℝ) / 57661
  | 5 => -(99 : ℝ) / 491
  | 6 => -(78 : ℝ) / 433
  | 7 => -(621 : ℝ) / 3971
  | 8 => -(62 : ℝ) / 439
  | _ => -(6 : ℝ) / (5 * (d : ℝ) + 7)

/-- Target row and column marginals `(k, k, 1, 1)` for `4 × 4` contingency matrices. -/
def contingencyMarginal (k : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => k
  | ⟨1, _⟩ => k
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

/-- A `4 × 4` nonnegative integer matrix (entries in `Fin (k + 1)`) with row and column
marginals `(k, k, 1, 1)` (Theorem 1.2 & Lemma 4.3). -/
def IsContingencyMatrix (k : ℕ) (M : Matrix (Fin 4) (Fin 4) (Fin (k + 1))) : Prop :=
  (∀ r : Fin 4, ∑ c : Fin 4, (M r c : ℕ) = contingencyMarginal k r) ∧
  (∀ c : Fin 4, ∑ r : Fin 4, (M r c : ℕ) = contingencyMarginal k c)

instance (k : ℕ) (M : Matrix (Fin 4) (Fin 4) (Fin (k + 1))) :
    Decidable (IsContingencyMatrix k M) := by
  unfold IsContingencyMatrix
  infer_instance

/-- The finite set of all `4 × 4` nonnegative integer contingency matrices with
marginals `(k, k, 1, 1)`. -/
def contingencyMatrices (k : ℕ) : Finset (Matrix (Fin 4) (Fin 4) (Fin (k + 1))) :=
  Finset.univ.filter (IsContingencyMatrix k)

/-- The finite set of symmetric (`M = Mᵀ`) contingency matrices with marginals `(k, k, 1, 1)`. -/
def symContingencyMatrices (k : ℕ) : Finset (Matrix (Fin 4) (Fin 4) (Fin (k + 1))) :=
  (contingencyMatrices k).filter (fun M => Mᵀ = M)

end Entanglement

end
