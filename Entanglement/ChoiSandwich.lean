/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Entanglement.Basic
import Entanglement.MatrixInequalities
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Section 2.1 & Section 3: Choi–Jamiołkowski Representation and Generalized Choi-Sandwich Criterion

This module proves:
- Lemma 2.2: Choi–Jamiołkowski correspondence (`choiApply`, `partialTransposeIn`, `choiAdjoint`,
  complete positivity of `choiApply` from `J.PosSemidef`, and positivity of `choiAdjoint`).
- Lemma 3.1 (`lemma_3_1_block_positivity`): Tensor-power lifting of the four single-copy
  Choi-sandwich conditions to the `2 × 2` PSD block matrix `Ω_{v,w}`.
- Lemma 3.2 (`lemma_3_2_splitting`): Simultaneous-diagonalization splitting `|u_{D,n}⟩ = |v⟩ + |w⟩`.
- Lemma 3.3 (`lemma_3_3_amplification`): Rescaling and `t`-fold tensor-power amplification to the
  geometric-mean bound `‖z‖⁴ ≤ p00 * p01 * p10 * p11`.
- Proposition 3.4 (`proposition_3_4_choi_sandwich`): Generalized Choi-Sandwich Undistillability
  Criterion yielding the universal Bell-fidelity ceiling `(1 + √2) / 4`.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

/-! ### Section 2.1: Choi–Jamiołkowski Representation (Lemma 2.2) -/

/-- Action of a linear map `Φ : M_α(ℂ) → M_β(ℂ)` represented by its Choi matrix
`J : Matrix (α × β) (α × β) ℂ` (`J (a, i) (b, j) = Φ(|a⟩⟨b|) i j`). -/
def choiApply {α β : Type*} [Fintype α] (J : Matrix (α × β) (α × β) ℂ)
    (X : Matrix α α ℂ) : Matrix β β ℂ :=
  Matrix.of fun i j => ∑ a : α, ∑ b : α, J (a, i) (b, j) * X a b

/-- Partial transpose on the input register `α` of a Choi matrix `J : Matrix (α × β) (α × β) ℂ`. -/
def partialTransposeIn {α β : Type*} (J : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × β) (α × β) ℂ :=
  Matrix.of fun (a, i) (b, j) => J (b, i) (a, j)

/-- Hilbert–Schmidt adjoint of `choiApply J`: satisfies `Tr(Y * choiApply J X) = Tr(choiAdjoint J Y * X)`. -/
def choiAdjoint {α β : Type*} [Fintype β] (J : Matrix (α × β) (α × β) ℂ)
    (Y : Matrix β β ℂ) : Matrix α α ℂ :=
  Matrix.of fun b a => ∑ i : β, ∑ j : β, J (a, i) (b, j) * Y j i

/-- `n`-fold tensor power of a Choi matrix on `(Fin n → α) × (Fin n → β)`. -/
def choiTensorPower {α β : Type*} (n : ℕ) (J : Matrix (α × β) (α × β) ℂ) :
    Matrix ((Fin n → α) × (Fin n → β)) ((Fin n → α) × (Fin n → β)) ℂ :=
  Matrix.of fun (a, i) (b, j) => ∏ k : Fin n, J (a k, i k) (b k, j k)

/-- Rank-one operator `|x⟩⟨y|`. -/
def ketBra {ι : Type*} (x y : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun a b => x a * star (y b)

/-- Unnormalized maximally entangled vector `|u_D⟩ = ∑_i |i, i⟩` on `Fin D × Fin D`. -/
def maxEntVec (D : ℕ) : Fin D × Fin D → ℂ :=
  fun (i, j) => if i = j then 1 else 0

/-- `n`-fold tensor power `|u_{D,n}⟩` on `Fin n → Fin D × Fin D`. -/
def maxEntVecPow (D n : ℕ) : (Fin n → Fin D × Fin D) → ℂ :=
  fun a => ∏ k : Fin n, maxEntVec D (a k)

/-- Reindex a bipartite product Choi matrix `JL ⊗ JM` on `(α₁ × β₁) × (α₂ × β₂)` to
`((α₁ × α₂) × (β₁ × β₂))`. -/
def bipartiteChoi {α₁ β₁ α₂ β₂ : Type*}
    (JL : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (JM : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    Matrix ((α₁ × α₂) × (β₁ × β₂)) ((α₁ × α₂) × (β₁ × β₂)) ℂ :=
  Matrix.of fun ((a₁, a₂), (i₁, i₂)) ((b₁, b₂), (j₁, j₂)) =>
    JL (a₁, i₁) (b₁, j₁) * JM (a₂, i₂) (b₂, j₂)

/-- Reindexing equivalence between `(Fin n → α) × (Fin n → β)` and `Fin n → α × β`. -/
def choiPowEquiv (α β : Type*) (n : ℕ) :
    ((Fin n → α) × (Fin n → β)) ≃ (Fin n → α × β) where
  toFun p k := (p.1 k, p.2 k)
  invFun f := (fun k => (f k).1, fun k => (f k).2)
  left_inv _ := rfl
  right_inv _ := rfl

lemma bipartiteChoi_posSemidef {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    [DecidableEq α₁] [DecidableEq β₁] [DecidableEq α₂] [DecidableEq β₂]
    {JL : Matrix (α₁ × β₁) (α₁ × β₁) ℂ} {JM : Matrix (α₂ × β₂) (α₂ × β₂) ℂ}
    (hJL : JL.PosSemidef) (hJM : JM.PosSemidef) :
    (bipartiteChoi JL JM).PosSemidef := by
  let e : ((α₁ × α₂) × (β₁ × β₂)) ≃ ((α₁ × β₁) × (α₂ × β₂)) :=
    { toFun := fun ((a₁, a₂), (i₁, i₂)) => ((a₁, i₁), (a₂, i₂))
      invFun := fun ((a₁, i₁), (a₂, i₂)) => ((a₁, a₂), (i₁, i₂))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have heq : bipartiteChoi JL JM = (kronMat JL JM).submatrix e e := by
    ext ⟨⟨a₁, a₂⟩, ⟨i₁, i₂⟩⟩ ⟨⟨b₁, b₂⟩, ⟨j₁, j₂⟩⟩
    rfl
  rw [heq]
  exact (kronMat_posSemidef hJL hJM).submatrix e

lemma choiTensorPower_eq_submatrix {α β : Type*} (n : ℕ) (J : Matrix (α × β) (α × β) ℂ) :
    choiTensorPower n J =
      (matTensorPower n J).submatrix (choiPowEquiv α β n) (choiPowEquiv α β n) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [choiTensorPower, matTensorPower, choiPowEquiv]

lemma choiTensorPower_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (n : ℕ) {J : Matrix (α × β) (α × β) ℂ} (hJ : J.PosSemidef) :
    (choiTensorPower n J).PosSemidef := by
  rw [choiTensorPower_eq_submatrix]
  exact (matTensorPower_posSemidef n hJ).submatrix (choiPowEquiv α β n)

lemma choiTensorPower_sandwich {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {J Q : Matrix (α × β) (α × β) ℂ}
    (hplus : (J + Q).PosSemidef) (hminus : (J - Q).PosSemidef) (n : ℕ) :
    (choiTensorPower n J - choiTensorPower n Q).PosSemidef := by
  have hsub : choiTensorPower n J - choiTensorPower n Q =
      (matTensorPower n J - matTensorPower n Q).submatrix
        (choiPowEquiv α β n) (choiPowEquiv α β n) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    simp [choiTensorPower, matTensorPower, choiPowEquiv]
  rw [hsub]
  exact (lemma_2_6_tensorPower_sandwich hplus hminus n).1.submatrix (choiPowEquiv α β n)

lemma partialTransposeIn_choiTensorPower {α β : Type*} (n : ℕ)
    (Q : Matrix (α × β) (α × β) ℂ) :
    partialTransposeIn (choiTensorPower n Q) = choiTensorPower n (partialTransposeIn Q) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp [partialTransposeIn, choiTensorPower]

lemma choiApply_partialTransposeIn {α β : Type*} [Fintype α]
    (J : Matrix (α × β) (α × β) ℂ) (X : Matrix α α ℂ) :
    choiApply (partialTransposeIn J) X = choiApply J Xᵀ := by
  ext i j
  simp only [choiApply, partialTransposeIn, Matrix.of_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

lemma choiApply_sub {α β : Type*} [Fintype α]
    (J Q : Matrix (α × β) (α × β) ℂ) (X : Matrix α α ℂ) :
    choiApply (J - Q) X = choiApply J X - choiApply Q X := by
  ext i j
  simp only [choiApply, Matrix.sub_apply, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]

lemma choiApply_add_input {α β : Type*} [Fintype α]
    (J : Matrix (α × β) (α × β) ℂ) (X Y : Matrix α α ℂ) :
    choiApply J (X + Y) = choiApply J X + choiApply J Y := by
  ext i j
  simp only [choiApply, Matrix.add_apply, Matrix.of_apply, mul_add, Finset.sum_add_distrib]

lemma choiApply_sub_input {α β : Type*} [Fintype α]
    (J : Matrix (α × β) (α × β) ℂ) (X Y : Matrix α α ℂ) :
    choiApply J (X - Y) = choiApply J X - choiApply J Y := by
  ext i j
  simp only [choiApply, Matrix.sub_apply, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]

/-- Transpose of a PSD complex matrix is PSD. -/
lemma posSemidef_transpose {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hM : M.PosSemidef) : Mᵀ.PosSemidef := by
  have hH : Mᵀ.IsHermitian := by
    ext i j
    have h := congr_fun (congr_fun hM.1.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congr_arg star h
  refine posSemidef_of_dotProduct_mulVec hH fun x => ?_
  have hx := hM.dotProduct_mulVec_nonneg (star x)
  have heq : star x ⬝ᵥ Mᵀ.mulVec x = star (star x) ⬝ᵥ M.mulVec (star x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [heq]; exact hx

/-- **Lemma 2.2(ii) (Complete Positivity from PSD Choi Matrix)**. -/
lemma choiApply_block_posSemidef {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    {J : Matrix (α × β) (α × β) ℂ} (hJ : J.PosSemidef)
    {M : Matrix (γ × α) (γ × α) ℂ} (hM : M.PosSemidef) :
    (Matrix.of fun (g, i) (h, j) =>
      choiApply J (Matrix.of fun a b => M (g, a) (h, b)) i j).PosSemidef := by
  obtain ⟨R, hR⟩ := exists_conjTranspose_mul_self hJ
  obtain ⟨S, hS⟩ := exists_conjTranspose_mul_self hM
  let T : Matrix ((α × β) × (γ × α)) (γ × β) ℂ :=
    Matrix.of fun (x, y) (h, j) => ∑ b : α, R x (b, j) * S y (h, b)
  have heq : (Matrix.of fun (g, i) (h, j) =>
      choiApply J (Matrix.of fun a b => M (g, a) (h, b)) i j) = Tᴴ * T := by
    ext ⟨g, i⟩ ⟨h, j⟩
    simp only [choiApply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, T,
      Fintype.sum_prod_type]
    have hRij : ∀ a b : α, J (a, i) (b, j) = ∑ x : α × β, star (R x (a, i)) * R x (b, j) := by
      intro a b
      have := congr_fun (congr_fun hR (a, i)) (b, j)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    have hSab : ∀ a b : α, M (g, a) (h, b) = ∑ y : γ × α, star (S y (g, a)) * S y (h, b) := by
      intro a b
      have := congr_fun (congr_fun hS (g, a)) (h, b)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [hRij, hSab]
    calc
      ∑ a : α, ∑ b : α,
          (∑ x : α × β, star (R x (a, i)) * R x (b, j)) *
          (∑ y : γ × α, star (S y (g, a)) * S y (h, b))
          = ∑ a : α, ∑ b : α, ∑ x : α × β, ∑ y : γ × α,
              (star (R x (a, i)) * star (S y (g, a))) * (R x (b, j) * S y (h, b)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : α × β, ∑ y : γ × α,
            (∑ a : α, star (R x (a, i)) * star (S y (g, a))) *
            (∑ b : α, R x (b, j) * S y (h, b)) := by
            rw [Finset.sum_comm]
            have h1 : ∀ b : α,
                ∑ a : α, ∑ x : α × β, ∑ y : γ × α,
                  (star (R x (a, i)) * star (S y (g, a))) * (R x (b, j) * S y (h, b)) =
                ∑ x : α × β, ∑ y : γ × α, ∑ a : α,
                  (star (R x (a, i)) * star (S y (g, a))) * (R x (b, j) * S y (h, b)) := by
              intro b
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = ∑ x : α × β, ∑ y : γ × α,
            star (∑ a : α, R x (a, i) * S y (g, a)) * (∑ b : α, R x (b, j) * S y (h, b)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            congr 1
            rw [star_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [star_mul, mul_comm]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self T

/-- Positivity of `choiApply J` on a single PSD matrix. -/
lemma choiApply_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {J : Matrix (α × β) (α × β) ℂ} (hJ : J.PosSemidef)
    {X : Matrix α α ℂ} (hX : X.PosSemidef) :
    (choiApply J X).PosSemidef := by
  let M : Matrix (Unit × α) (Unit × α) ℂ := Matrix.of fun (_, a) (_, b) => X a b
  have hM : M.PosSemidef := by
    have : M = X.submatrix Prod.snd Prod.snd := by ext ⟨_, a⟩ ⟨_, b⟩; rfl
    rw [this]; exact hX.submatrix Prod.snd
  have hB := choiApply_block_posSemidef hJ hM
  have heq : choiApply J X =
      (Matrix.of fun (g, i) (h, j) =>
        choiApply J (Matrix.of fun a b => M (g, a) (h, b)) i j).submatrix
          (fun i => ((), i)) (fun j => ((), j)) := by
    ext i j; simp [M, choiApply]
  rw [heq]
  exact hB.submatrix (fun i => ((), i))

/-- Positivity of `choiAdjoint J Y` when `J.PosSemidef` and `Y.PosSemidef`. -/
lemma choiAdjoint_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {J : Matrix (α × β) (α × β) ℂ} (hJ : J.PosSemidef)
    {Y : Matrix β β ℂ} (hY : Y.PosSemidef) :
    (choiAdjoint J Y).PosSemidef := by
  obtain ⟨R, hR⟩ := exists_conjTranspose_mul_self hJ
  obtain ⟨S, hS⟩ := exists_conjTranspose_mul_self hY
  let T : Matrix ((α × β) × β) α ℂ :=
    Matrix.of fun (x, y) a => ∑ i : β, star (R x (a, i)) * S y i
  have heq : choiAdjoint J Y = Tᴴ * T := by
    ext b a
    simp only [choiAdjoint, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, T,
      Fintype.sum_prod_type]
    have hRij : ∀ i j : β, J (a, i) (b, j) = ∑ x : α × β, star (R x (a, i)) * R x (b, j) := by
      intro i j
      have := congr_fun (congr_fun hR (a, i)) (b, j)
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    have hSji : ∀ i j : β, Y j i = ∑ y : β, star (S y j) * S y i := by
      intro i j
      have := congr_fun (congr_fun hS j) i
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    simp_rw [hRij, hSji]
    calc
      ∑ i : β, ∑ j : β,
          (∑ x : α × β, star (R x (a, i)) * R x (b, j)) *
          (∑ y : β, star (S y j) * S y i)
          = ∑ x : α × β, ∑ y : β,
              (∑ j : β, R x (b, j) * star (S y j)) *
              (∑ i : β, star (R x (a, i)) * S y i) := by
            have hinner : ∀ i j : β,
                (∑ x : α × β, star (R x (a, i)) * R x (b, j)) *
                (∑ y : β, star (S y j) * S y i) =
                ∑ x : α × β, ∑ y : β,
                  (R x (b, j) * star (S y j)) * (star (R x (a, i)) * S y i) := by
              intro i j
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun y _ => by ring
            simp_rw [hinner]
            have h1 : ∀ i : β,
                ∑ j : β, ∑ x : α × β, ∑ y : β,
                  (R x (b, j) * star (S y j)) * (star (R x (a, i)) * S y i) =
                ∑ x : α × β, ∑ y : β, ∑ j : β,
                  (R x (b, j) * star (S y j)) * (star (R x (a, i)) * S y i) := by
              intro i
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = ∑ x : α × β, ∑ y : β,
            star (∑ j : β, star (R x (b, j)) * S y j) * (∑ i : β, star (R x (a, i)) * S y i) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            congr 1
            rw [star_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [star_mul, star_star, mul_comm]
  rw [heq]
  exact Matrix.posSemidef_conjTranspose_mul_self T

lemma trace_mul_choiApply {α β : Type*} [Fintype α] [Fintype β]
    (J : Matrix (α × β) (α × β) ℂ) (Y : Matrix β β ℂ) (X : Matrix α α ℂ) :
    (Y * choiApply J X).trace = (choiAdjoint J Y * X).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, choiApply, choiAdjoint,
    Matrix.of_apply]
  calc
    ∑ j : β, ∑ i : β, Y j i * ∑ a : α, ∑ b : α, J (a, i) (b, j) * X a b
        = ∑ j : β, ∑ i : β, ∑ a : α, ∑ b : α, (J (a, i) (b, j) * Y j i) * X a b := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ b : α, ∑ a : α, (∑ i : β, ∑ j : β, J (a, i) (b, j) * Y j i) * X a b := by
          rw [Finset.sum_comm]
          have h1 : ∀ i : β,
              ∑ j : β, ∑ a : α, ∑ b : α, (J (a, i) (b, j) * Y j i) * X a b =
              ∑ b : α, ∑ a : α, ∑ j : β, (J (a, i) (b, j) * Y j i) * X a b := by
            intro i
            rw [Finset.sum_comm]
            have h2 : ∀ a : α,
                ∑ j : β, ∑ b : α, (J (a, i) (b, j) * Y j i) * X a b =
                ∑ b : α, ∑ j : β, (J (a, i) (b, j) * Y j i) * X a b := fun a => Finset.sum_comm
            simp_rw [h2]
            exact Finset.sum_comm
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]

/-- Helper: `fromBlocks (C |x⟩⟨x|) (C |x⟩⟨y|) (C |y⟩⟨x|) (C |y⟩⟨y|) ⪰ 0` for any PSD Choi matrix `C`. -/
lemma choiApply_ketBra_block_posSemidef {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {J : Matrix (α × β) (α × β) ℂ} (hJ : J.PosSemidef)
    (x y : α → ℂ) :
    (Matrix.fromBlocks
      (choiApply J (ketBra x x)) (choiApply J (ketBra x y))
      (choiApply J (ketBra y x)) (choiApply J (ketBra y y))).PosSemidef := by
  let zvec : Fin 2 × α → ℂ := fun (g, a) => if g = 0 then x a else y a
  let M : Matrix (Fin 2 × α) (Fin 2 × α) ℂ := ketBra zvec zvec
  have hM : M.PosSemidef := by
    let col : Matrix Unit (Fin 2 × α) ℂ := Matrix.of fun _ p => star (zvec p)
    have heq : M = colᴴ * col := by
      ext p q; simp [M, ketBra, col, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self col
  have hB := choiApply_block_posSemidef hJ hM
  let eSum : (β ⊕ β) ≃ (Fin 2 × β) :=
    { toFun := fun s => match s with | Sum.inl i => (0, i) | Sum.inr i => (1, i)
      invFun := fun (g, i) => if g = 0 then Sum.inl i else Sum.inr i
      left_inv := fun s => by cases s <;> simp
      right_inv := fun ⟨g, i⟩ => by fin_cases g <;> simp }
  have heq :
      (Matrix.of fun (g, i) (h, j) =>
        choiApply J (Matrix.of fun a b => M (g, a) (h, b)) i j).submatrix eSum eSum =
      Matrix.fromBlocks
        (choiApply J (ketBra x x)) (choiApply J (ketBra x y))
        (choiApply J (ketBra y x)) (choiApply J (ketBra y y)) := by
    ext (i | i) (j | j) <;>
      simp [Matrix.submatrix_apply, eSum, M, ketBra, zvec, choiApply]
  rw [← heq]
  exact hB.submatrix eSum

/-! ### Section 3.1: Lemma 3.1 (Block Positivity) -/

/-- **Lemma 3.1 (Tensor-Power Lifting to `2 × 2` Block Positivity)**. -/
lemma lemma_3_1_block_positivity {D d : ℕ}
    (J Q : Matrix ((Fin D × Fin D) × (Fin d × Fin d)) ((Fin D × Fin D) × (Fin d × Fin d)) ℂ)
    (hplus : (J + Q).PosSemidef)
    (hminus : (J - Q).PosSemidef)
    (hpt : (partialTransposeIn Q).PosSemidef)
    (haff : ∀ (a : Fin D × Fin D) (i j : Fin d × Fin d),
      ∑ b : Fin D × Fin D, (J (a, i) (b, j) - Q (a, i) (b, j)) * maxEntVec D b = 0)
    (n : ℕ) (v w : (Fin n → Fin D × Fin D) → ℂ)
    (hvw : v + w = maxEntVecPow D n) :
    (Matrix.fromBlocks
      (choiApply (choiTensorPower n J) (ketBra w w))
      (choiApply (choiTensorPower n J) (ketBra v w))
      (choiApply (choiTensorPower n J) (ketBra w v))
      (choiApply (choiTensorPower n J) (ketBra v v))).PosSemidef := by
  have hJherm : J.IsHermitian := by
    have h2J : (J + Q + (J - Q)).IsHermitian := hplus.1.add hminus.1
    have heq : J = ((1 / 2 : ℝ) : ℂ) • (J + Q + (J - Q)) := by
      ext a b; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    rw [heq]
    ext a b
    have h := congr_fun (congr_fun h2J.eq a) b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal] at h ⊢
    rw [← Complex.star_def, h]; ring
  have hQherm : Q.IsHermitian := by
    have h2Q : (J + Q - (J - Q)).IsHermitian := hplus.1.sub hminus.1
    have heq : Q = ((1 / 2 : ℝ) : ℂ) • (J + Q - (J - Q)) := by
      ext a b; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    rw [heq]
    ext a b
    have h := congr_fun (congr_fun h2Q.eq a) b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal] at h ⊢
    rw [← Complex.star_def, h]; ring
  have haff_R : ∀ (a : Fin D × Fin D) (i j : Fin d × Fin d),
      ∑ b : Fin D × Fin D, J (a, i) (b, j) * maxEntVec D b =
      ∑ b : Fin D × Fin D, Q (a, i) (b, j) * maxEntVec D b := by
    intro a i j
    have h0 := haff a i j
    simp only [sub_mul, Finset.sum_sub_distrib] at h0
    exact sub_eq_zero.mp h0
  have hstar_uD : ∀ b : Fin D × Fin D, star (maxEntVec D b) = maxEntVec D b := by
    rintro ⟨b1, b2⟩; simp [maxEntVec]; split_ifs <;> simp
  have haff_L : ∀ (b : Fin D × Fin D) (i j : Fin d × Fin d),
      ∑ a : Fin D × Fin D, J (a, i) (b, j) * maxEntVec D a =
      ∑ a : Fin D × Fin D, Q (a, i) (b, j) * maxEntVec D a := by
    intro b i j
    have hR := congr_arg star (haff_R b j i)
    simp only [star_sum, star_mul, hstar_uD] at hR
    have hJij : ∀ a : Fin D × Fin D, star (J (b, j) (a, i)) = J (a, i) (b, j) := fun a => by
      have := congr_fun (congr_fun hJherm.eq (a, i)) (b, j)
      simpa [Matrix.conjTranspose_apply] using this
    have hQij : ∀ a : Fin D × Fin D, star (Q (b, j) (a, i)) = Q (a, i) (b, j) := fun a => by
      have := congr_fun (congr_fun hQherm.eq (a, i)) (b, j)
      simpa [Matrix.conjTranspose_apply] using this
    simp_rw [hJij, hQij, mul_comm (maxEntVec D _)] at hR
    exact hR
  have hagree_R : ∀ z : (Fin n → Fin D × Fin D) → ℂ,
      choiApply (choiTensorPower n Q) (ketBra z (maxEntVecPow D n)) =
      choiApply (choiTensorPower n J) (ketBra z (maxEntVecPow D n)) := by
    intro z
    ext i j
    simp only [choiApply, choiTensorPower, ketBra, Matrix.of_apply, maxEntVecPow, star_prod,
      hstar_uD]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hfac : ∀ (M : Matrix ((Fin D × Fin D) × (Fin d × Fin d))
                              ((Fin D × Fin D) × (Fin d × Fin d)) ℂ),
        ∑ b : Fin n → Fin D × Fin D,
          (∏ k : Fin n, M (a k, i k) (b k, j k)) * (z a * ∏ k : Fin n, maxEntVec D (b k)) =
        z a * ∏ k : Fin n, ∑ bk : Fin D × Fin D, M (a k, i k) (bk, j k) * maxEntVec D bk := by
      intro M
      calc
        ∑ b : Fin n → Fin D × Fin D,
            (∏ k : Fin n, M (a k, i k) (b k, j k)) * (z a * ∏ k : Fin n, maxEntVec D (b k))
            = z a * ∑ b : Fin n → Fin D × Fin D,
                ∏ k : Fin n, M (a k, i k) (b k, j k) * maxEntVec D (b k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.prod_mul_distrib]; ring
        _ = z a * ∏ k : Fin n, ∑ bk : Fin D × Fin D, M (a k, i k) (bk, j k) * maxEntVec D bk := by
              rw [Fintype.prod_sum]
    rw [hfac Q, hfac J]
    congr 1
    refine Finset.prod_congr rfl fun k _ => (haff_R (a k) (i k) (j k)).symm
  have hagree_L : ∀ z : (Fin n → Fin D × Fin D) → ℂ,
      choiApply (choiTensorPower n Q) (ketBra (maxEntVecPow D n) z) =
      choiApply (choiTensorPower n J) (ketBra (maxEntVecPow D n) z) := by
    intro z
    ext i j
    simp only [choiApply, choiTensorPower, ketBra, Matrix.of_apply, maxEntVecPow]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hfac : ∀ (M : Matrix ((Fin D × Fin D) × (Fin d × Fin d))
                              ((Fin D × Fin D) × (Fin d × Fin d)) ℂ),
        ∑ a : Fin n → Fin D × Fin D,
          (∏ k : Fin n, M (a k, i k) (b k, j k)) *
            ((∏ k : Fin n, maxEntVec D (a k)) * star (z b)) =
        star (z b) * ∏ k : Fin n, ∑ ak : Fin D × Fin D, M (ak, i k) (b k, j k) * maxEntVec D ak := by
      intro M
      calc
        ∑ a : Fin n → Fin D × Fin D,
            (∏ k : Fin n, M (a k, i k) (b k, j k)) *
              ((∏ k : Fin n, maxEntVec D (a k)) * star (z b))
            = star (z b) * ∑ a : Fin n → Fin D × Fin D,
                ∏ k : Fin n, M (a k, i k) (b k, j k) * maxEntVec D (a k) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.prod_mul_distrib]; ring
        _ = star (z b) * ∏ k : Fin n, ∑ ak : Fin D × Fin D, M (ak, i k) (b k, j k) * maxEntVec D ak := by
              rw [Fintype.prod_sum]
    rw [hfac Q, hfac J]
    congr 1
    refine Finset.prod_congr rfl fun k _ => (haff_L (b k) (i k) (j k)).symm
  let u := maxEntVecPow D n
  let xvec : Fin 2 × (Fin n → Fin D × Fin D) → ℂ := fun (g, a) => if g = 0 then u a else v a
  let Mv : Matrix (Fin 2 × (Fin n → Fin D × Fin D)) (Fin 2 × (Fin n → Fin D × Fin D)) ℂ :=
    ketBra xvec xvec
  have hMv_psd : Mv.PosSemidef := by
    let col : Matrix Unit (Fin 2 × (Fin n → Fin D × Fin D)) ℂ := Matrix.of fun _ p => star (xvec p)
    have heq : Mv = colᴴ * col := by
      ext p q
      simp [Mv, ketBra, col, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self col
  have hMvT_psd : Mvᵀ.PosSemidef := posSemidef_transpose hMv_psd
  have hQpt_n : (partialTransposeIn (choiTensorPower n Q)).PosSemidef := by
    rw [partialTransposeIn_choiTensorPower]
    exact choiTensorPower_posSemidef n hpt
  have hblock_Q := choiApply_block_posSemidef hQpt_n hMvT_psd
  have hdiff_v : (choiApply (choiTensorPower n J - choiTensorPower n Q) (ketBra v v)).PosSemidef := by
    refine choiApply_posSemidef (choiTensorPower_sandwich hplus hminus n) ?_
    let colv : Matrix Unit (Fin n → Fin D × Fin D) ℂ := Matrix.of fun _ a => star (v a)
    have heq : ketBra v v = colvᴴ * colv := by
      ext a b; simp [ketBra, colv, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self colv
  let eSum : ((Fin n → Fin d × Fin d) ⊕ (Fin n → Fin d × Fin d)) ≃
      (Fin 2 × (Fin n → Fin d × Fin d)) :=
    { toFun := fun s => match s with | Sum.inl i => (0, i) | Sum.inr i => (1, i)
      invFun := fun (g, i) => if g = 0 then Sum.inl i else Sum.inr i
      left_inv := fun s => by cases s <;> simp
      right_inv := fun ⟨g, i⟩ => by fin_cases g <;> simp }
  have hQ_fromBlocks :
      (Matrix.fromBlocks
        (choiApply (choiTensorPower n J) (ketBra u u))
        (choiApply (choiTensorPower n J) (ketBra v u))
        (choiApply (choiTensorPower n J) (ketBra u v))
        (choiApply (choiTensorPower n Q) (ketBra v v))).PosSemidef := by
    have hsub : (Matrix.of fun (g, i) (h, j) =>
        choiApply (partialTransposeIn (choiTensorPower n Q))
          (Matrix.of fun a b => Mvᵀ (g, a) (h, b)) i j).submatrix eSum eSum =
      Matrix.fromBlocks
        (choiApply (choiTensorPower n J) (ketBra u u))
        (choiApply (choiTensorPower n J) (ketBra v u))
        (choiApply (choiTensorPower n J) (ketBra u v))
        (choiApply (choiTensorPower n Q) (ketBra v v)) := by
      ext (i | i) (j | j)
      · simp only [Matrix.submatrix_apply, eSum, Equiv.coe_fn_mk, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₁]
        rw [choiApply_partialTransposeIn]
        have hM : (Matrix.of fun a b => Mvᵀ (0, a) (0, b))ᵀ = ketBra u u := by
          ext a b; simp [Mv, ketBra, xvec]
        rw [hM, hagree_R u]
      · simp only [Matrix.submatrix_apply, eSum, Equiv.coe_fn_mk, Matrix.of_apply,
          Matrix.fromBlocks_apply₁₂]
        rw [choiApply_partialTransposeIn]
        have hM : (Matrix.of fun a b => Mvᵀ (0, a) (1, b))ᵀ = ketBra v u := by
          ext a b; simp [Mv, ketBra, xvec]
        rw [hM, hagree_R v]
      · simp only [Matrix.submatrix_apply, eSum, Equiv.coe_fn_mk, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₁]
        rw [choiApply_partialTransposeIn]
        have hM : (Matrix.of fun a b => Mvᵀ (1, a) (0, b))ᵀ = ketBra u v := by
          ext a b; simp [Mv, ketBra, xvec]
        rw [hM, hagree_L v]
      · simp only [Matrix.submatrix_apply, eSum, Equiv.coe_fn_mk, Matrix.of_apply,
          Matrix.fromBlocks_apply₂₂]
        rw [choiApply_partialTransposeIn]
        have hM : (Matrix.of fun a b => Mvᵀ (1, a) (1, b))ᵀ = ketBra v v := by
          ext a b; simp [Mv, ketBra, xvec]
        rw [hM]
    rw [← hsub]
    exact hblock_Q.submatrix eSum
  have hadd_block :
      (Matrix.fromBlocks (0 : Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ) 0 0
        (choiApply (choiTensorPower n J - choiTensorPower n Q) (ketBra v v))).PosSemidef := by
    let P2 : Matrix (Fin n → Fin d × Fin d)
        ((Fin n → Fin d × Fin d) ⊕ (Fin n → Fin d × Fin d)) ℂ :=
      Matrix.of fun i x => match x with | Sum.inl _ => 0 | Sum.inr j => if i = j then 1 else 0
    have heq : P2ᴴ * choiApply (choiTensorPower n J - choiTensorPower n Q) (ketBra v v) * P2 =
        Matrix.fromBlocks 0 0 0
          (choiApply (choiTensorPower n J - choiTensorPower n Q) (ketBra v v)) := by
      ext (i | i) (j | j) <;> simp [P2, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [← heq]
    simpa [Matrix.mul_assoc] using hdiff_v.conjTranspose_mul_mul_same P2
  have hzu :
      (Matrix.fromBlocks
        (choiApply (choiTensorPower n J) (ketBra u u))
        (choiApply (choiTensorPower n J) (ketBra v u))
        (choiApply (choiTensorPower n J) (ketBra u v))
        (choiApply (choiTensorPower n J) (ketBra v v))).PosSemidef := by
    have hsum := hQ_fromBlocks.add hadd_block
    have heq :
        Matrix.fromBlocks
          (choiApply (choiTensorPower n J) (ketBra u u))
          (choiApply (choiTensorPower n J) (ketBra v u))
          (choiApply (choiTensorPower n J) (ketBra u v))
          (choiApply (choiTensorPower n Q) (ketBra v v)) +
        Matrix.fromBlocks 0 0 0
          (choiApply (choiTensorPower n J - choiTensorPower n Q) (ketBra v v)) =
        Matrix.fromBlocks
          (choiApply (choiTensorPower n J) (ketBra u u))
          (choiApply (choiTensorPower n J) (ketBra v u))
          (choiApply (choiTensorPower n J) (ketBra u v))
          (choiApply (choiTensorPower n J) (ketBra v v)) := by
      ext (i | i) (j | j) <;>
        simp [Matrix.add_apply, choiApply_sub]
    rwa [heq] at hsum
  let K : Matrix ((Fin n → Fin d × Fin d) ⊕ (Fin n → Fin d × Fin d))
                 ((Fin n → Fin d × Fin d) ⊕ (Fin n → Fin d × Fin d)) ℂ :=
    Matrix.fromBlocks 1 0 (-1) 1
  have hconj : (Kᴴ *
      Matrix.fromBlocks
        (choiApply (choiTensorPower n J) (ketBra u u))
        (choiApply (choiTensorPower n J) (ketBra v u))
        (choiApply (choiTensorPower n J) (ketBra u v))
        (choiApply (choiTensorPower n J) (ketBra v v)) * K).PosSemidef := by
    simpa [Matrix.mul_assoc] using hzu.conjTranspose_mul_mul_same K
  have hw_eq : w = u - v := by
    ext a; have := congr_fun hvw a; simp only [Pi.add_apply, Pi.sub_apply] at this ⊢; linear_combination this
  have hww : ketBra w w = ketBra u u - ketBra v u - ketBra u v + ketBra v v := by
    ext a b; simp only [ketBra, Matrix.of_apply, Matrix.sub_apply, Matrix.add_apply, hw_eq,
      Pi.sub_apply, star_sub]; ring
  have hvw_kb : ketBra v w = ketBra v u - ketBra v v := by
    ext a b; simp only [ketBra, Matrix.of_apply, Matrix.sub_apply, hw_eq, Pi.sub_apply, star_sub]; ring
  have hwv_kb : ketBra w v = ketBra u v - ketBra v v := by
    ext a b; simp only [ketBra, Matrix.of_apply, Matrix.sub_apply, hw_eq, Pi.sub_apply]; ring
  have hKeq : Kᴴ *
      Matrix.fromBlocks
        (choiApply (choiTensorPower n J) (ketBra u u))
        (choiApply (choiTensorPower n J) (ketBra v u))
        (choiApply (choiTensorPower n J) (ketBra u v))
        (choiApply (choiTensorPower n J) (ketBra v v)) * K =
      Matrix.fromBlocks
        (choiApply (choiTensorPower n J) (ketBra w w))
        (choiApply (choiTensorPower n J) (ketBra v w))
        (choiApply (choiTensorPower n J) (ketBra w v))
        (choiApply (choiTensorPower n J) (ketBra v v)) := by
    simp only [K, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_one,
      Matrix.conjTranspose_zero, Matrix.conjTranspose_neg, Matrix.fromBlocks_multiply,
      hww, hvw_kb, hwv_kb, choiApply_add_input, choiApply_sub_input]
    ext (i | i) (j | j) <;> simp [Matrix.add_apply, Matrix.sub_apply] <;> ring
  rwa [hKeq] at hconj

/-! ### Section 3.1: Lemma 3.2 (Splitting Construction) -/

/-- Matrix-level spectral splitting lemma for a pair of PSD matrices `E0, E1`. -/
lemma psd_pair_spectral_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E0 E1 : Matrix ι ι ℂ) (hE0 : E0.PosSemidef) (hE1 : E1.PosSemidef) :
    ∃ (N Ninv P : Matrix ι ι ℂ),
      N.IsHermitian ∧ Ninv.IsHermitian ∧ P.IsHermitian ∧
      N * Ninv = 1 ∧ Ninv * N = 1 ∧ P * P = P ∧
      (P * (N * E0 * N - N * E1 * N) * P).PosSemidef ∧
      ((1 - P) * (N * E1 * N - N * E0 * N) * (1 - P)).PosSemidef ∧
      (1 - P) * (N * E0 * N) * P = 0 ∧
      (1 - P) * (N * E1 * N) * P = 0 := by
  have hH : (E0 + E1).PosSemidef := hE0.add hE1
  have hHh : (E0 + E1).IsHermitian := hH.1
  let U : Matrix ι ι ℂ := (hHh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHh.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHh.eigenvectorUnitary.2
  let ev : ι → ℝ := hHh.eigenvalues
  have hev_nonneg : ∀ k : ι, 0 ≤ ev k := fun k => hH.eigenvalues_nonneg k
  have hHspec : E0 + E1 = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    have hs := hHh.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using hs
  let dN : ι → ℝ := fun k => if ev k = 0 then 1 else (Real.sqrt (ev k))⁻¹
  let dNinv : ι → ℝ := fun k => if ev k = 0 then 1 else Real.sqrt (ev k)
  let dPi : ι → ℝ := fun k => if ev k = 0 then 0 else 1
  let N : Matrix ι ι ℂ := U * Matrix.diagonal (fun k => (dN k : ℂ)) * Uᴴ
  let Ninv : Matrix ι ι ℂ := U * Matrix.diagonal (fun k => (dNinv k : ℂ)) * Uᴴ
  let Pi : Matrix ι ι ℂ := U * Matrix.diagonal (fun k => (dPi k : ℂ)) * Uᴴ
  have hdiag_herm : ∀ f : ι → ℝ, (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ).IsHermitian := by
    intro f
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp [Complex.star_def, Complex.conj_ofReal]
    · simp [h]
  have hN_herm : N.IsHermitian := hdiag_herm dN
  have hNinv_herm : Ninv.IsHermitian := hdiag_herm dNinv
  have hPi_herm : Pi.IsHermitian := hdiag_herm dPi
  have hdiag_mul : ∀ f g : ι → ℝ,
      (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ) *
      (U * Matrix.diagonal (fun k => (g k : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun k => ((f k * g k : ℝ) : ℂ)) * Uᴴ := by
    intro f g
    calc
      (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun k => (g k : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun k => (f k : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun k => (g k : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (f k : ℂ)) *
              Matrix.diagonal (fun k => (g k : ℂ))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => ((f k * g k : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext k; push_cast; rfl
  have hNNinv : N * Ninv = 1 := by
    rw [hdiag_mul]
    have h1 : (fun k => ((dN k * dNinv k : ℝ) : ℂ)) = fun _ => 1 := by
      ext k; simp only [dN, dNinv]
      by_cases h : ev k = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hpos : 0 < Real.sqrt (ev k) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hev_nonneg k) (Ne.symm h))
        exact_mod_cast inv_mul_cancel₀ hpos.ne'
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUh]
  have hNinvN : Ninv * N = 1 := by
    rw [hdiag_mul]
    have h1 : (fun k => ((dNinv k * dN k : ℝ) : ℂ)) = fun _ => 1 := by
      ext k; simp only [dN, dNinv]
      by_cases h : ev k = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hpos : 0 < Real.sqrt (ev k) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hev_nonneg k) (Ne.symm h))
        exact_mod_cast mul_inv_cancel₀ hpos.ne'
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUh]
  have hNHN : N * (E0 + E1) * N = Pi := by
    rw [hHspec]
    calc
      N * (U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ) * N
          = (U * Matrix.diagonal (fun k => ((dN k * ev k : ℝ) : ℂ)) * Uᴴ) * N := by
            rw [hdiag_mul]
      _ = U * Matrix.diagonal (fun k => (((dN k * ev k) * dN k : ℝ) : ℂ)) * Uᴴ := by
            rw [hdiag_mul]
      _ = Pi := by
            congr 2; ext k; simp only [dN, dPi]
            by_cases h : ev k = 0
            · simp [h]
            · simp only [h, ↓reduceIte]
              have hpos : 0 < ev k := lt_of_le_of_ne (hev_nonneg k) (Ne.symm h)
              have hsq : Real.sqrt (ev k) * Real.sqrt (ev k) = ev k := Real.mul_self_sqrt hpos.le
              have hsne : Real.sqrt (ev k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              have : (Real.sqrt (ev k))⁻¹ * ev k * (Real.sqrt (ev k))⁻¹ = 1 := by
                rw [← hsq]; field_simp [hsne]
              exact_mod_cast this
  let E0' : Matrix ι ι ℂ := N * E0 * N
  let E1' : Matrix ι ι ℂ := N * E1 * N
  have hE0'_psd : E0'.PosSemidef := by
    have : E0' = Nᴴ * E0 * N := by rw [hN_herm.eq]
    rw [this]; simpa [Matrix.mul_assoc] using hE0.conjTranspose_mul_mul_same N
  have hE1'_psd : E1'.PosSemidef := by
    have : E1' = Nᴴ * E1 * N := by rw [hN_herm.eq]
    rw [this]; simpa [Matrix.mul_assoc] using hE1.conjTranspose_mul_mul_same N
  have hsum_Pi : E0' + E1' = Pi := by
    simp only [E0', E1']
    rw [← mul_add, ← add_mul, hNHN]
  have hker_zero : ∀ M : Matrix ι ι ℂ, M.PosSemidef → (Pi - M).PosSemidef → (1 - Pi) * M = 0 := by
    intro M hM hPiM
    have hPi1 : (1 - Pi) * Pi = 0 := by
      have hPi_sq : Pi * Pi = Pi := by
        rw [hdiag_mul]; congr 2; ext k; simp only [dPi]; split_ifs <;> simp
      rw [sub_mul, one_mul, hPi_sq, sub_self]
    have h1Pih : (1 - Pi)ᴴ = 1 - Pi := by simp [Matrix.conjTranspose_sub, hPi_herm.eq]
    have hconj0 : (1 - Pi) * M * (1 - Pi) = 0 := by
      have h1 : ((1 - Pi)ᴴ * M * (1 - Pi)).PosSemidef := by
        simpa [Matrix.mul_assoc] using hM.conjTranspose_mul_mul_same (1 - Pi)
      have h2 : ((1 - Pi)ᴴ * (Pi - M) * (1 - Pi)).PosSemidef := by
        simpa [Matrix.mul_assoc] using hPiM.conjTranspose_mul_mul_same (1 - Pi)
      rw [h1Pih] at h1 h2
      have hsum0 : (1 - Pi) * M * (1 - Pi) + (1 - Pi) * (Pi - M) * (1 - Pi) = 0 := by
        calc
          (1 - Pi) * M * (1 - Pi) + (1 - Pi) * (Pi - M) * (1 - Pi)
              = (1 - Pi) * (M + (Pi - M)) * (1 - Pi) := by simp only [mul_add, add_mul]
          _ = (1 - Pi) * Pi * (1 - Pi) := by simp
          _ = 0 := by rw [hPi1, Matrix.zero_mul]
      obtain ⟨R, hR⟩ := exists_conjTranspose_mul_self h1
      have hR0 : R = 0 := by
        ext i j
        have htr : ((1 - Pi) * M * (1 - Pi)).trace.re = 0 := by
          have ha : 0 ≤ ((1 - Pi) * M * (1 - Pi)).trace.re := (Complex.le_def.mp h1.trace_nonneg).1
          have hb : 0 ≤ ((1 - Pi) * (Pi - M) * (1 - Pi)).trace.re := (Complex.le_def.mp h2.trace_nonneg).1
          have hab : ((1 - Pi) * M * (1 - Pi)).trace.re +
              ((1 - Pi) * (Pi - M) * (1 - Pi)).trace.re = 0 := by
            rw [← Complex.add_re, ← Matrix.trace_add, hsum0]; simp
          linarith
        rw [hR] at htr
        have hsum_sq : (Rᴴ * R).trace.re = ∑ a : ι, ∑ b : ι, Complex.normSq (R b a) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hsum_sq] at htr
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp htr j (Finset.mem_univ j)
        have h1' := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          Complex.normSq_nonneg _).mp h0 i (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp h1'
      rw [hR, hR0, Matrix.mul_zero]
    obtain ⟨S, hS⟩ := exists_conjTranspose_mul_self hM
    have hSPi0 : S * (1 - Pi) = 0 := by
      have hprod0 : (S * (1 - Pi))ᴴ * (S * (1 - Pi)) = 0 := by
        rw [Matrix.conjTranspose_mul, h1Pih, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ S, ← hS,
          ← Matrix.mul_assoc, hconj0]
      ext i j
      have htr : ((S * (1 - Pi))ᴴ * (S * (1 - Pi))).trace.re = 0 := by rw [hprod0]; simp
      have hsum_sq : ((S * (1 - Pi))ᴴ * (S * (1 - Pi))).trace.re =
          ∑ a : ι, ∑ b : ι, Complex.normSq ((S * (1 - Pi)) b a) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hsum_sq] at htr
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp htr j (Finset.mem_univ j)
      have h1' := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        Complex.normSq_nonneg _).mp h0 i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp h1'
    have hPiSh0 : (1 - Pi) * Sᴴ = 0 := by
      have := congr_arg Matrix.conjTranspose hSPi0
      simpa [Matrix.conjTranspose_mul, h1Pih] using this
    rw [hS, ← Matrix.mul_assoc, hPiSh0, Matrix.zero_mul]
  have hkerE0 : (1 - Pi) * E0' = 0 := hker_zero E0' hE0'_psd (by rw [← hsum_Pi]; simpa using hE1'_psd)
  have hkerE1 : (1 - Pi) * E1' = 0 := hker_zero E1' hE1'_psd (by rw [← hsum_Pi]; simpa using hE0'_psd)
  let D : Matrix ι ι ℂ := E0' - E1'
  have hDh : D.IsHermitian := hE0'_psd.1.sub hE1'_psd.1
  let V : Matrix ι ι ℂ := (hDh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hVVh : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hDh.eigenvectorUnitary.2
  have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hDh.eigenvectorUnitary.2
  let μ : ι → ℝ := hDh.eigenvalues
  have hDspec : D = V * Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ := by
    have hs := hDh.spectral_theorem
    simpa [V, μ, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal]
      using hs
  let dP : ι → ℝ := fun k => if 0 ≤ μ k then 1 else 0
  let P : Matrix ι ι ℂ := V * Matrix.diagonal (fun k => (dP k : ℂ)) * Vᴴ
  have hVdiag_herm : ∀ f : ι → ℝ, (V * Matrix.diagonal (fun k => (f k : ℂ)) * Vᴴ).IsHermitian := by
    intro f
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [Complex.star_def, Complex.conj_ofReal]
    · simp [h]
  have hVdiag_mul : ∀ f g : ι → ℝ,
      (V * Matrix.diagonal (fun k => (f k : ℂ)) * Vᴴ) *
      (V * Matrix.diagonal (fun k => (g k : ℂ)) * Vᴴ) =
      V * Matrix.diagonal (fun k => ((f k * g k : ℝ) : ℂ)) * Vᴴ := by
    intro f g
    calc
      (V * Matrix.diagonal (fun k => (f k : ℂ)) * Vᴴ) *
          (V * Matrix.diagonal (fun k => (g k : ℂ)) * Vᴴ)
          = V * Matrix.diagonal (fun k => (f k : ℂ)) * (Vᴴ * V) *
              Matrix.diagonal (fun k => (g k : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun k => (f k : ℂ)) *
              Matrix.diagonal (fun k => (g k : ℂ))) * Vᴴ := by
            rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun k => ((f k * g k : ℝ) : ℂ)) * Vᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext k; push_cast; rfl
  have hP_herm : P.IsHermitian := hVdiag_herm dP
  have hP_sq : P * P = P := by
    rw [hVdiag_mul]; congr 2; ext k; simp only [dP]; split_ifs <;> simp
  have h1P_eq : 1 - P = V * Matrix.diagonal (fun k => (((1 - dP k) : ℝ) : ℂ)) * Vᴴ := by
    have h1V : (1 : Matrix ι ι ℂ) = V * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * Vᴴ := by
      simp [hVVh]
    rw [h1V]
    simp only [← Matrix.mul_sub, ← Matrix.sub_mul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [Complex.ofReal_sub]
    · simp [h]
  have hPDP : (P * D * P).PosSemidef := by
    rw [hDspec, hVdiag_mul, hVdiag_mul]
    let dS : ι → ℝ := fun k => Real.sqrt (dP k * μ k * dP k)
    let R : Matrix ι ι ℂ := Matrix.diagonal (fun k => (dS k : ℂ)) * Vᴴ
    have heq : V * Matrix.diagonal (fun k => (((dP k * μ k) * dP k : ℝ) : ℂ)) * Vᴴ = Rᴴ * R := by
      simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext k
      have hnn : 0 ≤ dP k * μ k * dP k := by
        simp only [dP]; split_ifs with h <;> nlinarith
      simp only [dS, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hnn]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self R
  have h1PD1P : ((1 - P) * (E1' - E0') * (1 - P)).PosSemidef := by
    have hnegD : E1' - E0' = V * Matrix.diagonal (fun k => ((-μ k : ℝ) : ℂ)) * Vᴴ := by
      have : E1' - E0' = -D := by simp [D]
      rw [this, hDspec]
      ext i j
      simp [Matrix.mul_apply, Finset.sum_neg_distrib]
    rw [h1P_eq, hnegD, hVdiag_mul, hVdiag_mul]
    let dS : ι → ℝ := fun k => Real.sqrt ((1 - dP k) * (-μ k) * (1 - dP k))
    let R : Matrix ι ι ℂ := Matrix.diagonal (fun k => (dS k : ℂ)) * Vᴴ
    have heq : V * Matrix.diagonal (fun k => ((((1 - dP k) * (-μ k)) * (1 - dP k) : ℝ) : ℂ)) * Vᴴ =
        Rᴴ * R := by
      simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      congr 2; ext k
      have hnn : 0 ≤ (1 - dP k) * (-μ k) * (1 - dP k) := by
        simp only [dP]; split_ifs with h <;> nlinarith
      simp only [dS, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        Real.mul_self_sqrt hnn]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self R
  have h1PDP : (1 - P) * D * P = 0 := by
    rw [h1P_eq, hDspec, hVdiag_mul, hVdiag_mul]
    have h0 : (fun k => ((((1 - dP k) * μ k) * dP k : ℝ) : ℂ)) = 0 := by
      ext k; simp only [dP, Pi.zero_apply]; split_ifs <;> simp
    rw [h0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  have h1Pi_D : (1 - Pi) * D = 0 := by
    simp only [D, mul_sub, hkerE0, hkerE1, sub_self]
  have h1Pi_1P : (1 - Pi) * (1 - P) = 0 := by
    let dInv : ι → ℝ := fun k => if 0 ≤ μ k then 0 else (μ k)⁻¹
    let K : Matrix ι ι ℂ := V * Matrix.diagonal (fun k => (dInv k : ℂ)) * Vᴴ
    have hDK : D * K = 1 - P := by
      rw [hDspec, hVdiag_mul, h1P_eq]
      congr 2; ext k; simp only [dInv, dP]
      by_cases h : 0 ≤ μ k
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hne : μ k ≠ 0 := by linarith
        exact_mod_cast mul_inv_cancel₀ hne
    rw [← hDK, ← Matrix.mul_assoc, h1Pi_D, Matrix.zero_mul]
  have hPi_1P : Pi * (1 - P) = 1 - P := by
    have := h1Pi_1P
    rw [sub_mul, one_mul] at this
    exact (sub_eq_zero.mp this).symm
  have h1P_Pi : (1 - P) * Pi = 1 - P := by
    have := congr_arg Matrix.conjTranspose hPi_1P
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hP_herm.eq, hPi_herm.eq] at this
    exact this
  have h1P_Pi_P : (1 - P) * Pi * P = 0 := by
    rw [h1P_Pi, sub_mul, one_mul, hP_sq, sub_self]
  have h1P_E0_P : (1 - P) * E0' * P = 0 := by
    have hE0_eq : E0' = ((1 / 2 : ℝ) : ℂ) • (Pi + D) := by
      rw [← hsum_Pi]; ext a b; simp [D, Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hE0_eq, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, h1P_Pi_P, h1PDP, add_zero, smul_zero]
  have h1P_E1_P : (1 - P) * E1' * P = 0 := by
    have hE1_eq : E1' = ((1 / 2 : ℝ) : ℂ) • (Pi - D) := by
      rw [← hsum_Pi]; ext a b; simp [D, Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hE1_eq, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, h1P_Pi_P, h1PDP, sub_zero, smul_zero]
  exact ⟨N, Ninv, P, hN_herm, hNinv_herm, hP_herm, hNNinv, hNinvN, hP_sq,
    hPDP, h1PD1P, h1P_E0_P, h1P_E1_P⟩

/-- **Lemma 3.2 (Splitting Construction)**. -/
lemma lemma_3_2_splitting {D d : ℕ}
    (JL JM : Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ)
    (hJL : JL.PosSemidef) (hJM : JM.PosSemidef) (n : ℕ)
    (X0 X1 Y0 Y1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hX0 : X0.PosSemidef) (hX1 : X1.PosSemidef)
    (hY0 : Y0.PosSemidef) (hY1 : Y1.PosSemidef) :
    let J := bipartiteChoi JL JM
    let eOut : ((Fin n → Fin d) × (Fin n → Fin d)) ≃ (Fin n → Fin d × Fin d) :=
      choiPowEquiv (Fin d) (Fin d) n
    let Dmat (X Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
        Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ :=
      (kronMat X Y).submatrix eOut.symm eOut.symm
    ∃ (v w : (Fin n → Fin D × Fin D) → ℂ),
      v + w = maxEntVecPow D n ∧
      (∀ (X Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
        (X = X0 ∨ X = X1) → (Y = Y0 ∨ Y = Y1) →
        0 ≤ (Dmat X Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re ∧
        0 ≤ (Dmat X Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re ∧
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re +
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re =
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra (maxEntVecPow D n) (maxEntVecPow D n))).trace.re) ∧
      (∀ (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ), (Y = Y0 ∨ Y = Y1) →
        (Dmat X1 Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re ≤
        (Dmat X0 Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re ∧
        (Dmat X0 Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re ≤
        (Dmat X1 Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re) := by
  intro J eOut Dmat
  let eIn : ((Fin n → Fin D) × (Fin n → Fin D)) ≃ (Fin n → Fin D × Fin D) :=
    choiPowEquiv (Fin D) (Fin D) n
  let E0 := choiAdjoint (choiTensorPower n JL) X0
  let E1 := choiAdjoint (choiTensorPower n JL) X1
  let F0 := choiAdjoint (choiTensorPower n JM) Y0
  let F1 := choiAdjoint (choiTensorPower n JM) Y1
  have hE0 : E0.PosSemidef := choiAdjoint_posSemidef (choiTensorPower_posSemidef n hJL) hX0
  have hE1 : E1.PosSemidef := choiAdjoint_posSemidef (choiTensorPower_posSemidef n hJL) hX1
  have hF0 : F0.PosSemidef := choiAdjoint_posSemidef (choiTensorPower_posSemidef n hJM) hY0
  have hF1 : F1.PosSemidef := choiAdjoint_posSemidef (choiTensorPower_posSemidef n hJM) hY1
  have hadj_fact : ∀ (X Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
      (x y : (Fin n → Fin D × Fin D) → ℂ),
      (Dmat X Y * choiApply (choiTensorPower n J) (ketBra x y)).trace =
        star (y ∘ eIn) ⬝ᵥ
          (kronMat (choiAdjoint (choiTensorPower n JL) X)
                   (choiAdjoint (choiTensorPower n JM) Y)).mulVec (x ∘ eIn) := by
    intro X Y x y
    rw [trace_mul_choiApply]
    have hchoi_kron :
        choiAdjoint (choiTensorPower n J) (Dmat X Y) =
        (kronMat (choiAdjoint (choiTensorPower n JL) X)
                 (choiAdjoint (choiTensorPower n JM) Y)).submatrix eIn.symm eIn.symm := by
      ext b a
      simp only [choiAdjoint, choiTensorPower, J, bipartiteChoi, Dmat, kronMat,
        Matrix.submatrix_apply, Matrix.of_apply, eIn, eOut, choiPowEquiv, Equiv.coe_fn_symm_mk]
      rw [← Fintype.sum_equiv eOut.symm _ (fun i : (Fin n → Fin d) × (Fin n → Fin d) =>
        ∑ j : Fin n → Fin d × Fin d,
          (∏ k : Fin n, JL ((a k).1, i.1 k) ((b k).1, (j k).1) *
                        JM ((a k).2, i.2 k) ((b k).2, (j k).2)) *
          (X (fun k => (j k).1) i.1 * Y (fun k => (j k).2) i.2)) (fun _ => rfl)]
      have hinner : ∀ i : (Fin n → Fin d) × (Fin n → Fin d),
          ∑ j : Fin n → Fin d × Fin d,
            (∏ k : Fin n, JL ((a k).1, i.1 k) ((b k).1, (j k).1) *
                          JM ((a k).2, i.2 k) ((b k).2, (j k).2)) *
            (X (fun k => (j k).1) i.1 * Y (fun k => (j k).2) i.2) =
          ∑ j : (Fin n → Fin d) × (Fin n → Fin d),
            ((∏ k : Fin n, JL ((a k).1, i.1 k) ((b k).1, j.1 k)) * X j.1 i.1) *
            ((∏ k : Fin n, JM ((a k).2, i.2 k) ((b k).2, j.2 k)) * Y j.2 i.2) := by
        intro i
        refine Fintype.sum_equiv eOut.symm _ _ fun j => ?_
        simp only [eOut, choiPowEquiv, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]
        ring
      simp_rw [hinner]
      simp only [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext i2
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i2 _ => ?_
      rw [Finset.mul_sum]
    rw [hchoi_kron]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply, ketBra,
      Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply]
    refine Fintype.sum_equiv eIn.symm _ _ fun b => ?_
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_equiv eIn.symm _ (fun a =>
      (kronMat (choiAdjoint (choiTensorPower n JL) X)
        (choiAdjoint (choiTensorPower n JM) Y)) (eIn.symm b) a * (x (eIn a) * star (y b)))
      (fun a => by simp only [Equiv.apply_symm_apply])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  obtain ⟨N, Ninv, P, hNh, hNinvh, hPh, hNNinv, hNinvN, hPsq, hPDP, h1PD1P, h1PE0P, h1PE1P⟩ :=
    psd_pair_spectral_split E0 E1 hE0 hE1
  let A_v : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ := N * P * Ninv
  let A_w : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ := N * (1 - P) * Ninv
  let u := maxEntVecPow D n
  let v : (Fin n → Fin D × Fin D) → ℂ :=
    fun a => ((kronMat A_v (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn)) (eIn.symm a)
  let w : (Fin n → Fin D × Fin D) → ℂ :=
    fun a => ((kronMat A_w (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn)) (eIn.symm a)
  have hvw : v + w = u := by
    ext a
    simp only [Pi.add_apply, v, w]
    have hsumA : A_v + A_w = 1 := by
      simp only [A_v, A_w, ← add_mul, ← mul_add, add_sub_cancel, Matrix.mul_one, hNNinv]
    have hsumK : kronMat A_v (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ) +
        kronMat A_w (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ) = 1 := by
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      have h1 := congr_fun (congr_fun hsumA i1) j1
      simp only [Matrix.add_apply, kronMat, Matrix.of_apply] at h1 ⊢
      rw [← add_mul, h1]
      by_cases hi : i1 = j1 <;> by_cases hj : i2 = j2 <;>
        simp [Matrix.one_apply, hi, hj]
    rw [← Pi.add_apply, ← Matrix.add_mulVec, hsumK, Matrix.one_mulVec]
    simp [Function.comp_apply]
  have hcomp_v : v ∘ eIn = (kronMat A_v (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn) := by
    ext p; simp [v]
  have hcomp_w : w ∘ eIn = (kronMat A_w (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn) := by
    ext p; simp [w]
  have hquad_op : ∀ (A B M F : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ),
      star ((kronMat B (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn)) ⬝ᵥ
        (kronMat M F).mulVec ((kronMat A (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn)) =
      star (u ∘ eIn) ⬝ᵥ (kronMat (Bᴴ * M * A) F).mulVec (u ∘ eIn) := by
    intro A B M F
    have hK : ∀ (K L : Matrix ((Fin n → Fin D) × (Fin n → Fin D))
                              ((Fin n → Fin D) × (Fin n → Fin D)) ℂ)
        (z : (Fin n → Fin D) × (Fin n → Fin D) → ℂ),
        star (K.mulVec z) ⬝ᵥ L.mulVec z = star z ⬝ᵥ (Kᴴ * L).mulVec z := by
      intro K L z
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply,
        Matrix.conjTranspose_apply, star_sum, star_mul]
      calc
        ∑ x, (∑ y, star (z y) * star (K x y)) * ∑ w, L x w * z w
            = ∑ x, ∑ y, ∑ w, star (z y) * ((star (K x y) * L x w) * z w) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun w _ => by ring
        _ = ∑ y, star (z y) * ∑ w, (∑ x, star (K x y) * L x w) * z w := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun y _ => ?_
              rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
    rw [Matrix.mulVec_mulVec, hK, kronMat_conjTranspose, Matrix.conjTranspose_one,
      kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]
  have hAv_h : A_vᴴ = Ninv * P * N := by
    simp only [A_v, Matrix.conjTranspose_mul, hNh.eq, hNinvh.eq, hPh.eq, Matrix.mul_assoc]
  have hAw_h : A_wᴴ = Ninv * (1 - P) * N := by
    simp only [A_w, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hNh.eq, hNinvh.eq, hPh.eq, Matrix.mul_assoc]
  have hcross_zero : ∀ M : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ,
      (M = E0 ∨ M = E1) → A_wᴴ * M * A_v = 0 ∧ A_vᴴ * M * A_w = 0 := by
    intro M hM
    have h1 : A_wᴴ * M * A_v = 0 := by
      rw [hAw_h]
      simp only [A_v]
      have hcore : (1 - P) * (N * M * N) * P = 0 := by
        rcases hM with rfl | rfl
        · exact h1PE0P
        · exact h1PE1P
      calc
        Ninv * (1 - P) * N * M * (N * P * Ninv)
            = Ninv * ((1 - P) * (N * M * N) * P) * Ninv := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hcore, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : A_vᴴ * M * A_w = 0 := by
      have hMh : M.IsHermitian := by rcases hM with rfl | rfl <;> [exact hE0.1; exact hE1.1]
      have := congr_arg Matrix.conjTranspose h1
      simpa [Matrix.conjTranspose_mul, hMh.eq, Matrix.mul_assoc] using this
    exact ⟨h1, h2⟩
  refine ⟨v, w, hvw, ?_, ?_⟩
  · intro X Y hX hY
    have hEX_psd : (choiAdjoint (choiTensorPower n JL) X).PosSemidef := by
      rcases hX with rfl | rfl <;> assumption
    have hFY_psd : (choiAdjoint (choiTensorPower n JM) Y).PosSemidef := by
      rcases hY with rfl | rfl <;> assumption
    have hEX_mem : choiAdjoint (choiTensorPower n JL) X = E0 ∨
        choiAdjoint (choiTensorPower n JL) X = E1 := by
      rcases hX with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [hadj_fact, hcomp_v, hquad_op]
      have hpsd : (kronMat (A_vᴴ * choiAdjoint (choiTensorPower n JL) X * A_v)
          (choiAdjoint (choiTensorPower n JM) Y)).PosSemidef :=
        kronMat_posSemidef (by simpa [Matrix.mul_assoc] using hEX_psd.conjTranspose_mul_mul_same A_v) hFY_psd
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg (u ∘ eIn))).1
    · rw [hadj_fact, hcomp_w, hquad_op]
      have hpsd : (kronMat (A_wᴴ * choiAdjoint (choiTensorPower n JL) X * A_w)
          (choiAdjoint (choiTensorPower n JM) Y)).PosSemidef :=
        kronMat_posSemidef (by simpa [Matrix.mul_assoc] using hEX_psd.conjTranspose_mul_mul_same A_w) hFY_psd
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg (u ∘ eIn))).1
    · have hkb : ketBra u u = ketBra v v + ketBra w w + ketBra v w + ketBra w v := by
        ext a b
        have ha : u a = v a + w a := (congr_fun hvw a).symm
        have hb : u b = v b + w b := (congr_fun hvw b).symm
        simp only [ketBra, Matrix.of_apply, Matrix.add_apply, ha, hb, star_add]
        ring
      have hvw0 : (Dmat X Y * choiApply (choiTensorPower n J) (ketBra v w)).trace = 0 := by
        rw [hadj_fact, hcomp_v, hcomp_w, hquad_op, (hcross_zero _ hEX_mem).1]
        simp [kronMat]
      have hwv0 : (Dmat X Y * choiApply (choiTensorPower n J) (ketBra w v)).trace = 0 := by
        rw [hadj_fact, hcomp_v, hcomp_w, hquad_op, (hcross_zero _ hEX_mem).2]
        simp [kronMat]
      change (Dmat X Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re +
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re =
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra u u)).trace.re
      rw [hkb, choiApply_add_input, choiApply_add_input, choiApply_add_input,
        mul_add, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        hvw0, hwv0]
      simp
  · intro Y hY
    have hFY_psd : (choiAdjoint (choiTensorPower n JM) Y).PosSemidef := by
      rcases hY with rfl | rfl <;> assumption
    constructor
    · rw [← sub_nonneg, ← Complex.sub_re]
      rw [hadj_fact, hadj_fact, hcomp_v, hquad_op, hquad_op]
      have hsub_eq :
          star (u ∘ eIn) ⬝ᵥ (kronMat (A_vᴴ * E0 * A_v) (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) -
          star (u ∘ eIn) ⬝ᵥ (kronMat (A_vᴴ * E1 * A_v) (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) =
          star (u ∘ eIn) ⬝ᵥ
            (kronMat (Ninvᴴ * (P * (N * E0 * N - N * E1 * N) * P) * Ninv)
              (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) := by
        have hM : A_vᴴ * E0 * A_v - A_vᴴ * E1 * A_v =
            Ninvᴴ * (P * (N * E0 * N - N * E1 * N) * P) * Ninv := by
          rw [hAv_h, hNinvh.eq]
          simp only [A_v, mul_sub, sub_mul, Matrix.mul_assoc]
        rw [← hM]
        simp only [dotProduct, Matrix.mulVec, kronMat, Matrix.of_apply, Matrix.sub_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine congr_arg (star (u (eIn i)) * ·) (Finset.sum_congr rfl fun j _ => by ring)
      rw [hsub_eq]
      have hpsd : (kronMat (Ninvᴴ * (P * (N * E0 * N - N * E1 * N) * P) * Ninv)
          (choiAdjoint (choiTensorPower n JM) Y)).PosSemidef :=
        kronMat_posSemidef (by simpa [Matrix.mul_assoc] using hPDP.conjTranspose_mul_mul_same Ninv) hFY_psd
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg (u ∘ eIn))).1
    · rw [← sub_nonneg, ← Complex.sub_re]
      rw [hadj_fact, hadj_fact, hcomp_w, hquad_op, hquad_op]
      have hsub_eq :
          star (u ∘ eIn) ⬝ᵥ (kronMat (A_wᴴ * E1 * A_w) (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) -
          star (u ∘ eIn) ⬝ᵥ (kronMat (A_wᴴ * E0 * A_w) (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) =
          star (u ∘ eIn) ⬝ᵥ
            (kronMat (Ninvᴴ * ((1 - P) * (N * E1 * N - N * E0 * N) * (1 - P)) * Ninv)
              (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) := by
        have hM : A_wᴴ * E1 * A_w - A_wᴴ * E0 * A_w =
            Ninvᴴ * ((1 - P) * (N * E1 * N - N * E0 * N) * (1 - P)) * Ninv := by
          rw [hAw_h, hNinvh.eq]
          simp only [A_w, mul_sub, sub_mul, Matrix.mul_assoc]
        rw [← hM]
        simp only [dotProduct, Matrix.mulVec, kronMat, Matrix.of_apply, Matrix.sub_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine congr_arg (star (u (eIn i)) * ·) (Finset.sum_congr rfl fun j _ => by ring)
      rw [hsub_eq]
      have hpsd : (kronMat (Ninvᴴ * ((1 - P) * (N * E1 * N - N * E0 * N) * (1 - P)) * Ninv)
          (choiAdjoint (choiTensorPower n JM) Y)).PosSemidef :=
        kronMat_posSemidef (by simpa [Matrix.mul_assoc] using h1PD1P.conjTranspose_mul_mul_same Ninv) hFY_psd
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg (u ∘ eIn))).1

/-! ### Section 3.2: Lemma 3.3 (Rescaling & Tensor-Power Amplification) and Proposition 3.4 -/

/-- For a `1 × 1` complex matrix `M : Matrix Unit Unit ℂ`, `‖M () ()‖ ≤ traceNorm M`. -/
lemma norm_le_traceNorm_unit (M : Matrix Unit Unit ℂ) :
    ‖M () ()‖ ≤ traceNorm M := by
  by_cases h0 : M () () = 0
  · rw [h0, norm_zero]; exact traceNorm_nonneg M
  · have hpos : (0 : ℝ) < ‖M () ()‖ := norm_pos_iff.mpr h0
    have hne : ((‖M () ()‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    let U : Matrix Unit Unit ℂ := Matrix.of fun _ _ => M () () / ((‖M () ()‖ : ℝ) : ℂ)
    have hU : U ∈ Matrix.unitaryGroup Unit ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext ⟨⟩ ⟨⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Fintype.sum_unique, U, Matrix.of_apply, star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [div_mul_div_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hsq : ((‖M () ()‖ ^ 2 : ℝ) : ℂ) = ((‖M () ()‖ : ℝ) : ℂ) * ((‖M () ()‖ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsq, div_self (mul_ne_zero hne hne)]
    have hre : (Uᴴ * M).trace.re = ‖M () ()‖ := by
      have hval : (Uᴴ * M).trace = ((‖M () ()‖ : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_unique, U, Matrix.of_apply, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsq : ((‖M () ()‖ ^ 2 : ℝ) : ℂ) = ((‖M () ()‖ : ℝ) : ℂ) * ((‖M () ()‖ : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsq, mul_div_cancel_right₀ _ hne]
      rw [hval, Complex.ofReal_re]
    rw [← hre]
    exact le_csSup (traceNorm_set_bddAbove M) ⟨U, hU, rfl⟩

/-- Elementary amplification lemma: if `0 ≤ x`, `0 ≤ g`, and `x ^ t ≤ 4 * g ^ t` for every `t ≥ 1`,
then `x ≤ g`. -/
lemma pow_le_four_mul_pow_imp_le {x g : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g)
    (h : ∀ t : ℕ, 1 ≤ t → x ^ t ≤ 4 * g ^ t) : x ≤ g := by
  by_contra hgt
  push Not at hgt
  by_cases hg0 : g = 0
  · have h1 := h 1 (le_refl 1)
    rw [hg0] at h1 hgt
    simp at h1; linarith
  · have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
    set ε : ℝ := x / g - 1
    have hε : 0 < ε := by
      simp only [ε, sub_pos]
      exact (one_lt_div hg_pos).mpr hgt
    obtain ⟨t, ht⟩ := exists_nat_gt (4 / ε)
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      have : (0 : ℝ) < 4 / ε := div_pos (by norm_num) hε
      simp at ht; linarith
    have hbern : 1 + (t : ℝ) * ε ≤ (1 + ε) ^ t := one_add_mul_le_pow (by linarith) t
    have h4lt : 4 < (1 + ε) ^ t := by
      have hmul : 4 < (t : ℝ) * ε := (div_lt_iff₀ hε).mp ht
      linarith
    have h1ε : 1 + ε = x / g := by simp [ε]
    rw [h1ε, div_pow, lt_div_iff₀ (pow_pos hg_pos t)] at h4lt
    linarith [h t ht1]

/-- Rank-one row matrix `S(u, v) : Matrix Unit (Fin n → Fin d × Fin d) ℂ`. -/
def rankOneRow {d n : ℕ} (u v : (Fin n → Fin d) → ℂ) :
    Matrix Unit (Fin n → Fin d × Fin d) ℂ :=
  Matrix.of fun _ p => u (fun k => (p k).1) * v (fun k => (p k).2)

/-- **Lemma 3.3 (Rescaling & Tensor-Power Amplification, Rank-One Factorized Form)**. -/
lemma lemma_3_3_amplification {D d : ℕ}
    (JL JM : Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ)
    (hJL : JL.PosSemidef) (hJM : JM.PosSemidef)
    (Q : Matrix ((Fin D × Fin D) × (Fin d × Fin d)) ((Fin D × Fin D) × (Fin d × Fin d)) ℂ)
    (hplus : (bipartiteChoi JL JM + Q).PosSemidef)
    (hminus : (bipartiteChoi JL JM - Q).PosSemidef)
    (hpt : (partialTransposeIn Q).PosSemidef)
    (haff : ∀ (a : Fin D × Fin D) (i j : Fin d × Fin d),
      ∑ b : Fin D × Fin D, (bipartiteChoi JL JM (a, i) (b, j) - Q (a, i) (b, j)) * maxEntVec D b = 0)
    (n : ℕ) (u0 u1 v0 v1 : (Fin n → Fin d) → ℂ) :
    let J := bipartiteChoi JL JM
    let Rn := choiApply (choiTensorPower n J) (ketBra (maxEntVecPow D n) (maxEntVecPow D n))
    let p00 := ((rankOneRow u0 v0)ᴴ * rankOneRow u0 v0 * Rn).trace.re
    let p01 := ((rankOneRow u0 v1)ᴴ * rankOneRow u0 v1 * Rn).trace.re
    let p10 := ((rankOneRow u1 v0)ᴴ * rankOneRow u1 v0 * Rn).trace.re
    let p11 := ((rankOneRow u1 v1)ᴴ * rankOneRow u1 v1 * Rn).trace.re
    let z := (rankOneRow u0 v0 * Rn * (rankOneRow u1 v1)ᴴ) () ()
    0 ≤ p00 ∧ 0 ≤ p01 ∧ 0 ≤ p10 ∧ 0 ≤ p11 ∧ ‖z‖ ^ 4 ≤ p00 * p01 * p10 * p11 := by
  let J := bipartiteChoi JL JM
  have hJ_psd : J.PosSemidef := bipartiteChoi_posSemidef hJL hJM
  have hbase_all : ∀ (m : ℕ) (a0 a1 b0 b1 : (Fin m → Fin d) → ℂ),
      let Rm := choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))
      let q00 := ((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re
      let q01 := ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re
      let q10 := ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re
      let q11 := ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re
      let zm := (rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) () ()
      0 ≤ q00 ∧ 0 ≤ q01 ∧ 0 ≤ q10 ∧ 0 ≤ q11 ∧
      ‖zm‖ ≤ Real.sqrt (q00 * q11) ∧
      ‖zm‖ ≤ Real.sqrt (q00 * q01) + Real.sqrt (q10 * q11) + 2 * Real.sqrt (q01 * q10) := by
    intro m a0 a1 b0 b1
    dsimp only
    let Rm := choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))
    let eOut := choiPowEquiv (Fin d) (Fin d) m
    let X0 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
      (Matrix.of fun (_ : Unit) i => a0 i)ᴴ * Matrix.of fun (_ : Unit) i => a0 i
    let X1 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
      (Matrix.of fun (_ : Unit) i => a1 i)ᴴ * Matrix.of fun (_ : Unit) i => a1 i
    let Y0 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
      (Matrix.of fun (_ : Unit) j => b0 j)ᴴ * Matrix.of fun (_ : Unit) j => b0 j
    let Y1 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
      (Matrix.of fun (_ : Unit) j => b1 j)ᴴ * Matrix.of fun (_ : Unit) j => b1 j
    have hX0 : X0.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hX1 : X1.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hY0 : Y0.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hY1 : Y1.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hS_eq : ∀ (a b : (Fin m → Fin d) → ℂ),
        (rankOneRow a b)ᴴ * rankOneRow a b =
        (kronMat ((Matrix.of fun (_ : Unit) i => a i)ᴴ * Matrix.of fun (_ : Unit) i => a i)
                 ((Matrix.of fun (_ : Unit) j => b j)ᴴ * Matrix.of fun (_ : Unit) j => b j)).submatrix
          eOut.symm eOut.symm := by
      intro a b
      ext p q
      simp only [rankOneRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_unique, Matrix.submatrix_apply, kronMat, eOut, choiPowEquiv,
        Equiv.coe_fn_symm_mk, star_mul]
      ring
    obtain ⟨v, w, hvw, hsplit_sum, hsplit_ord⟩ :=
      lemma_3_2_splitting JL JM hJL hJM m X0 X1 Y0 Y1 hX0 hX1 hY0 hY1
    have h00_s := hsplit_sum X0 Y0 (Or.inl rfl) (Or.inl rfl)
    have h01_s := hsplit_sum X0 Y1 (Or.inl rfl) (Or.inr rfl)
    have h10_s := hsplit_sum X1 Y0 (Or.inr rfl) (Or.inl rfl)
    have h11_s := hsplit_sum X1 Y1 (Or.inr rfl) (Or.inr rfl)
    have hord0 := hsplit_ord Y0 (Or.inl rfl)
    have hord1 := hsplit_ord Y1 (Or.inr rfl)
    simp only [← hS_eq] at h00_s h01_s h10_s h11_s hord0 hord1
    have hq00 : 0 ≤ ((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re := by linarith
    have hq01 : 0 ≤ ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re := by linarith
    have hq10 : 0 ≤ ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re := by linarith
    have hq11 : 0 ≤ ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re := by linarith
    have htriv : ‖(rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) () ()‖ ≤
        Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re *
                   ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re) := by
      have hB := choiApply_ketBra_block_posSemidef (choiTensorPower_posSemidef m hJ_psd)
        (maxEntVecPow D m) (maxEntVecPow D m)
      exact (norm_le_traceNorm_unit _).trans
        (lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1) hB)
    have hbase : ‖(rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) () ()‖ ≤
        Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re *
                   ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re) +
        Real.sqrt (((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re *
                   ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re) +
        2 * Real.sqrt (((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re *
                       ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re) := by
      let Rvv := choiApply (choiTensorPower m J) (ketBra v v)
      let Rww := choiApply (choiTensorPower m J) (ketBra w w)
      let Rvw := choiApply (choiTensorPower m J) (ketBra v w)
      let Rwv := choiApply (choiTensorPower m J) (ketBra w v)
      have hRm_eq : Rm = Rvv + Rww + Rwv + Rvw := by
        have hkb : ketBra (maxEntVecPow D m) (maxEntVecPow D m) =
            ketBra v v + ketBra w w + ketBra w v + ketBra v w := by
          ext x y
          have hx : maxEntVecPow D m x = v x + w x := (congr_fun hvw x).symm
          have hy : maxEntVecPow D m y = v y + w y := (congr_fun hvw y).symm
          simp only [ketBra, Matrix.of_apply, Matrix.add_apply, hx, hy, star_add]; ring
        simp only [Rm, Rvv, Rww, Rvw, Rwv, hkb, choiApply_add_input]
      have htri : traceNorm (rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) ≤
          traceNorm (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ) +
          traceNorm (rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ) +
          traceNorm (rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ) +
          traceNorm (rankOneRow a0 b0 * Rvw * (rankOneRow a1 b1)ᴴ) := by
        rw [hRm_eq]
        simp only [mul_add, add_mul]
        calc
          traceNorm (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ +
              rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ +
              rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ +
              rankOneRow a0 b0 * Rvw * (rankOneRow a1 b1)ᴴ)
              ≤ traceNorm (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ +
                  rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ +
                  rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ) +
                traceNorm (rankOneRow a0 b0 * Rvw * (rankOneRow a1 b1)ᴴ) := traceNorm_add_le _ _
          _ ≤ traceNorm (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ +
                  rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ) +
                traceNorm (rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ) +
                traceNorm (rankOneRow a0 b0 * Rvw * (rankOneRow a1 b1)ᴴ) := by
              linarith [traceNorm_add_le
                (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ + rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ)
                (rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ)]
          _ ≤ _ := by
              linarith [traceNorm_add_le
                (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ)
                (rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ)]
      have ht1 := lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1)
        (choiApply_ketBra_block_posSemidef (choiTensorPower_posSemidef m hJ_psd) v v)
      have ht2 := lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1)
        (choiApply_ketBra_block_posSemidef (choiTensorPower_posSemidef m hJ_psd) w w)
      have ht3 := lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1)
        (choiApply_ketBra_block_posSemidef (choiTensorPower_posSemidef m hJ_psd) w v)
      have ht4 := lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1)
        (lemma_3_1_block_positivity J Q hplus hminus hpt haff m v w hvw)
      have hle1 : Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rvv).trace.re *
          ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rvv).trace.re) ≤
          Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re *
          ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re) :=
        Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h11_s.1 hq00)
      have hle2 : Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rww).trace.re *
          ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rww).trace.re) ≤
          Real.sqrt (((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re *
          ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re) :=
        Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h11_s.2.1 hq10)
      have hle3 : Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rww).trace.re *
          ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rvv).trace.re) ≤
          Real.sqrt (((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re *
          ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re) := by
        rw [mul_comm (((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re)]
        exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h11_s.1 hq10)
      have hnorm := norm_le_traceNorm_unit (rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ)
      linarith
    exact ⟨hq00, hq01, hq10, hq11, htriv, hbase⟩
  have hrescale : ∀ (m : ℕ) (a0 a1 b0 b1 : (Fin m → Fin d) → ℂ) (s : ℝ), 0 < s →
      let Rm := choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))
      let q00 := ((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re
      let q01 := ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re
      let q10 := ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re
      let q11 := ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re
      let zm := (rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) () ()
      ‖zm‖ ≤ s ^ 2 * Real.sqrt (q00 * q01) + (s ^ 2)⁻¹ * Real.sqrt (q10 * q11) +
        2 * Real.sqrt (q01 * q10) := by
    intro m a0 a1 b0 b1 s hs
    have hne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hbase := (hbase_all m (fun i => (s : ℂ) * a0 i) (fun i => (s : ℂ)⁻¹ * a1 i) b0 b1).2.2.2.2.2
    have hrow_smul : ∀ (c : ℂ) (a b : (Fin m → Fin d) → ℂ),
        rankOneRow (fun i => c * a i) b = c • rankOneRow a b := by
      intro c a b; ext ⟨⟩ p; simp [rankOneRow, mul_assoc]
    have htr_smul : ∀ (c : ℝ) (a b : (Fin m → Fin d) → ℂ)
        (Rm : Matrix (Fin m → Fin d × Fin d) (Fin m → Fin d × Fin d) ℂ),
        ((rankOneRow (fun i => (c : ℂ) * a i) b)ᴴ * rankOneRow (fun i => (c : ℂ) * a i) b * Rm).trace.re =
        c ^ 2 * ((rankOneRow a b)ᴴ * rankOneRow a b * Rm).trace.re := by
      intro c a b Rm
      rw [hrow_smul]
      have hstar : star (c : ℂ) = (c : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have heq : ((c : ℂ) • rankOneRow a b)ᴴ * ((c : ℂ) • rankOneRow a b) * Rm =
          ((c ^ 2 : ℝ) : ℂ) • ((rankOneRow a b)ᴴ * rankOneRow a b * Rm) := by
        simp only [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; push_cast; ring
      rw [heq, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have hz_eq : (rankOneRow (fun i => (s : ℂ) * a0 i) b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m)) *
        (rankOneRow (fun i => (s : ℂ)⁻¹ * a1 i) b1)ᴴ) () () =
        (rankOneRow a0 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m)) *
        (rankOneRow a1 b1)ᴴ) () () := by
      rw [hrow_smul, hrow_smul]
      have hstar : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      simp only [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        mul_inv_cancel₀ hne, one_smul]
    dsimp only at hbase ⊢
    rw [hz_eq] at hbase
    have htr_inv : ∀ (a b : (Fin m → Fin d) → ℂ)
        (Rm : Matrix (Fin m → Fin d × Fin d) (Fin m → Fin d × Fin d) ℂ),
        ((rankOneRow (fun i => (s : ℂ)⁻¹ * a i) b)ᴴ * rankOneRow (fun i => (s : ℂ)⁻¹ * a i) b * Rm).trace.re =
        (s⁻¹) ^ 2 * ((rankOneRow a b)ᴴ * rankOneRow a b * Rm).trace.re := by
      intro a b Rm
      have h := htr_smul s⁻¹ a b Rm
      simpa [Complex.ofReal_inv] using h
    rw [htr_smul s a0 b0, htr_smul s a0 b1, htr_inv a1 b0, htr_inv a1 b1] at hbase
    have hs2_pos : 0 ≤ s ^ 2 := sq_nonneg s
    have hs2inv_pos : 0 ≤ (s⁻¹) ^ 2 := sq_nonneg s⁻¹
    have h1 : Real.sqrt (s ^ 2 * ((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re *
        (s ^ 2 * ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re)) =
        s ^ 2 * Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re *
        ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re) := by
      rw [show s ^ 2 * _ * (s ^ 2 * _) = (s ^ 2) ^ 2 * (_ * _) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs2_pos]
    have h2 : Real.sqrt ((s⁻¹) ^ 2 * ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re *
        ((s⁻¹) ^ 2 * ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re)) =
        (s ^ 2)⁻¹ * Real.sqrt (((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re *
        ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re) := by
      rw [show (s⁻¹) ^ 2 * _ * ((s⁻¹) ^ 2 * _) = ((s⁻¹) ^ 2) ^ 2 * (_ * _) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs2inv_pos, inv_pow]
    have h3 : Real.sqrt (s ^ 2 * ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re *
        ((s⁻¹) ^ 2 * ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re)) =
        Real.sqrt (((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re *
        ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re) := by
      congr 1; field_simp [hs.ne']
    rw [h1, h2, h3] at hbase
    exact hbase
  have hbase_n := hbase_all n u0 u1 v0 v1
  dsimp only at hbase_n ⊢
  rcases hbase_n with ⟨hp00, hp01, hp10, hp11, htriv_n, hbase_n'⟩
  refine ⟨hp00, hp01, hp10, hp11, ?_⟩
  let Rn := choiApply (choiTensorPower n J) (ketBra (maxEntVecPow D n) (maxEntVecPow D n))
  set p00 := ((rankOneRow u0 v0)ᴴ * rankOneRow u0 v0 * Rn).trace.re
  set p01 := ((rankOneRow u0 v1)ᴴ * rankOneRow u0 v1 * Rn).trace.re
  set p10 := ((rankOneRow u1 v0)ᴴ * rankOneRow u1 v0 * Rn).trace.re
  set p11 := ((rankOneRow u1 v1)ᴴ * rankOneRow u1 v1 * Rn).trace.re
  set z := (rankOneRow u0 v0 * Rn * (rankOneRow u1 v1)ᴴ) () ()
  by_cases hzero : p00 * p01 * p10 * p11 = 0
  · have hz0 : ‖z‖ = 0 := by
      rcases mul_eq_zero.mp hzero with h3 | hp11_0
      · rcases mul_eq_zero.mp h3 with h2 | hp10_0
        · rcases mul_eq_zero.mp h2 with hp00_0 | hp01_0
          · rw [hp00_0, zero_mul, Real.sqrt_zero] at htriv_n
            exact le_antisymm htriv_n (norm_nonneg z)
          · by_contra hne
            have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
            have h1 := hrescale n u0 u1 v0 v1 (Real.sqrt (Real.sqrt (p10 * p11) / ‖z‖ + 1))
              (Real.sqrt_pos.mpr (by positivity))
            dsimp only at h1
            rw [hp01_0, mul_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add, add_zero] at h1
            have hsq : Real.sqrt (Real.sqrt (p10 * p11) / ‖z‖ + 1) ^ 2 =
                Real.sqrt (p10 * p11) / ‖z‖ + 1 := Real.sq_sqrt (by positivity)
            rw [hsq] at h1
            have hden_pos : 0 < Real.sqrt (p10 * p11) / ‖z‖ + 1 := by positivity
            have hmul := mul_le_mul_of_nonneg_left h1 hden_pos.le
            rw [mul_inv_cancel_left₀ hden_pos.ne'] at hmul
            have : (Real.sqrt (p10 * p11) / ‖z‖ + 1) * ‖z‖ = Real.sqrt (p10 * p11) + ‖z‖ := by
              field_simp [hz_pos.ne']
            linarith
        · by_contra hne
          have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
          have h1 := hrescale n u0 u1 v0 v1 (Real.sqrt (Real.sqrt (p00 * p01) / ‖z‖ + 1))⁻¹
            (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
          dsimp only at h1
          rw [hp10_0, zero_mul, mul_zero, Real.sqrt_zero, mul_zero, add_zero, add_zero] at h1
          have hsq : (Real.sqrt (Real.sqrt (p00 * p01) / ‖z‖ + 1)⁻¹) ^ 2 =
              (Real.sqrt (p00 * p01) / ‖z‖ + 1)⁻¹ := by
            rw [inv_pow, Real.sq_sqrt (by positivity)]
          rw [hsq] at h1
          have hden_pos : 0 < Real.sqrt (p00 * p01) / ‖z‖ + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_left h1 hden_pos.le
          rw [mul_inv_cancel_left₀ hden_pos.ne'] at hmul
          have : (Real.sqrt (p00 * p01) / ‖z‖ + 1) * ‖z‖ = Real.sqrt (p00 * p01) + ‖z‖ := by
            field_simp [hz_pos.ne']
          linarith
      · rw [hp11_0, mul_zero, Real.sqrt_zero] at htriv_n
        exact le_antisymm htriv_n (norm_nonneg z)
    rw [hz0, hzero]; norm_num
  have hp00_pos : 0 < p00 := lt_of_le_of_ne hp00 (fun h => hzero (by rw [← h]; ring))
  have hp01_pos : 0 < p01 := lt_of_le_of_ne hp01 (fun h => hzero (by rw [← h]; ring))
  have hp10_pos : 0 < p10 := lt_of_le_of_ne hp10 (fun h => hzero (by rw [← h]; ring))
  have hp11_pos : 0 < p11 := lt_of_le_of_ne hp11 (fun h => hzero (by rw [← h]; ring))
  set g : ℝ := Real.sqrt (Real.sqrt (p00 * p01 * p10 * p11))
  set h : ℝ := Real.sqrt (p01 * p10)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hg4 : g ^ 4 = p00 * p01 * p10 * p11 := by
    have hg2 : g ^ 2 = Real.sqrt (p00 * p01 * p10 * p11) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      g ^ 4 = (g ^ 2) ^ 2 := by ring
      _ = Real.sqrt (p00 * p01 * p10 * p11) ^ 2 := by rw [hg2]
      _ = p00 * p01 * p10 * p11 := Real.sq_sqrt (by positivity)
  suffices hzg : ‖z‖ ≤ g by
    calc
      ‖z‖ ^ 4 ≤ g ^ 4 := pow_le_pow_left₀ (norm_nonneg z) hzg 4
      _ = p00 * p01 * p10 * p11 := hg4
  by_cases hhg : g < h
  · have hsq : Real.sqrt (p00 * p11) * h = g ^ 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : p00 * p11 * (p01 * p10) = p00 * p01 * p10 * p11 := by ring
      rw [this, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hle : Real.sqrt (p00 * p11) ≤ g := by
      have : Real.sqrt (p00 * p11) * h ≤ g * h := by nlinarith
      exact le_of_mul_le_mul_right this hh_pos
    exact htriv_n.trans hle
  · push Not at hhg
    refine pow_le_four_mul_pow_imp_le (norm_nonneg z) hg_pos.le fun t ht => ?_
    let eT : Fin t × Fin n ≃ Fin (t * n) := finProdFinEquiv
    let powVec (u : (Fin n → Fin d) → ℂ) : (Fin (t * n) → Fin d) → ℂ :=
      fun a => ∏ r : Fin t, u (fun k => a (eT (r, k)))
    have hfact_bilin : ∀ (a0' a1' b0' b1' : (Fin n → Fin d) → ℂ),
        (rankOneRow (powVec a0') (powVec b0') *
          choiApply (choiTensorPower (t * n) J) (ketBra (maxEntVecPow D (t * n)) (maxEntVecPow D (t * n))) *
          (rankOneRow (powVec a1') (powVec b1'))ᴴ) () () =
        ((rankOneRow a0' b0' * Rn * (rankOneRow a1' b1')ᴴ) () ()) ^ t := by
      intro a0' a1' b0' b1'
      let eOutT : (Fin (t * n) → Fin d × Fin d) ≃ (Fin t → Fin n → Fin d × Fin d) :=
        { toFun := fun f r k => f (eT (r, k))
          invFun := fun g m => g (eT.symm m).1 (eT.symm m).2
          left_inv := fun f => by ext m; simp
          right_inv := fun g => by ext r k; simp }
      let eInT : (Fin (t * n) → Fin D × Fin D) ≃ (Fin t → Fin n → Fin D × Fin D) :=
        { toFun := fun f r k => f (eT (r, k))
          invFun := fun g m => g (eT.symm m).1 (eT.symm m).2
          left_inv := fun f => by ext m; simp
          right_inv := fun g => by ext r k; simp }
      have hRm_prod : ∀ p q : Fin (t * n) → Fin d × Fin d,
          choiApply (choiTensorPower (t * n) J)
            (ketBra (maxEntVecPow D (t * n)) (maxEntVecPow D (t * n))) p q =
          ∏ r : Fin t, Rn (eOutT p r) (eOutT q r) := by
        intro p q
        simp only [choiApply, choiTensorPower, ketBra, Matrix.of_apply, maxEntVecPow, Rn]
        rw [Fintype.sum_equiv eInT _ (fun a : Fin t → Fin n → Fin D × Fin D =>
          ∑ b : Fin (t * n) → Fin D × Fin D,
            (∏ r : Fin t, ∏ k : Fin n, J (a r k, eOutT p r k) (b (eT (r, k)), eOutT q r k)) *
            ((∏ r : Fin t, ∏ k : Fin n, maxEntVec D (a r k)) *
              star (∏ r : Fin t, ∏ k : Fin n, maxEntVec D (b (eT (r, k)))))) (fun a => by
                refine Finset.sum_congr rfl fun b _ => ?_
                have h1 : ∀ f : Fin (t * n) → ℂ, ∏ m : Fin (t * n), f m = ∏ r : Fin t, ∏ k : Fin n, f (eT (r, k)) := by
                  intro f; rw [← Fintype.prod_equiv eT _ (fun x => f (eT x)) (fun _ => rfl), Fintype.prod_prod_type]
                rw [h1, h1, h1]; rfl)]
        have hinner : ∀ a : Fin t → Fin n → Fin D × Fin D,
            ∑ b : Fin (t * n) → Fin D × Fin D,
              (∏ r : Fin t, ∏ k : Fin n, J (a r k, eOutT p r k) (b (eT (r, k)), eOutT q r k)) *
              ((∏ r : Fin t, ∏ k : Fin n, maxEntVec D (a r k)) *
                star (∏ r : Fin t, ∏ k : Fin n, maxEntVec D (b (eT (r, k))))) =
            ∏ r : Fin t, ∑ br : Fin n → Fin D × Fin D,
              (∏ k : Fin n, J (a r k, eOutT p r k) (br k, eOutT q r k)) *
              ((∏ k : Fin n, maxEntVec D (a r k)) * star (∏ k : Fin n, maxEntVec D (br k))) := by
          intro a
          rw [Fintype.sum_equiv eInT _ (fun b : Fin t → Fin n → Fin D × Fin D =>
            ∏ r : Fin t,
              (∏ k : Fin n, J (a r k, eOutT p r k) (b r k, eOutT q r k)) *
              ((∏ k : Fin n, maxEntVec D (a r k)) * star (∏ k : Fin n, maxEntVec D (b r k)))) (fun b => by
                simp only [star_prod, ← Finset.prod_mul_distrib, eInT, Equiv.coe_fn_mk])]
          exact (Fintype.prod_sum _).symm
        simp_rw [hinner]
        exact (Fintype.prod_sum _).symm
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneRow, Matrix.of_apply, powVec]
      simp_rw [hRm_prod]
      have hsum_p : ∀ q : Fin (t * n) → Fin d × Fin d,
          ∑ p : Fin (t * n) → Fin d × Fin d,
            ((∏ r : Fin t, a0' (fun k => (eOutT p r k).1)) * (∏ r : Fin t, b0' (fun k => (eOutT p r k).2))) *
            ∏ r : Fin t, Rn (eOutT p r) (eOutT q r) =
          ∏ r : Fin t, ∑ pr : Fin n → Fin d × Fin d,
            (a0' (fun k => (pr k).1) * b0' (fun k => (pr k).2)) * Rn pr (eOutT q r) := by
        intro q
        rw [Fintype.sum_equiv eOutT _ (fun p : Fin t → Fin n → Fin d × Fin d =>
          ∏ r : Fin t, (a0' (fun k => (p r k).1) * b0' (fun k => (p r k).2)) * Rn (p r) (eOutT q r)) (fun p => by
            simp only [← Finset.prod_mul_distrib, eOutT, Equiv.coe_fn_mk])]
        exact (Fintype.prod_sum _).symm
      simp_rw [hsum_p]
      rw [Fintype.sum_equiv eOutT _ (fun q : Fin t → Fin n → Fin d × Fin d =>
        ∏ r : Fin t,
          (∑ pr : Fin n → Fin d × Fin d, (a0' (fun k => (pr k).1) * b0' (fun k => (pr k).2)) * Rn pr (q r)) *
          star (a1' (fun k => (q r k).1) * b1' (fun k => (q r k).2))) (fun q => by
            simp only [star_mul, star_prod, ← Finset.prod_mul_distrib, eOutT, Equiv.coe_fn_mk]
            refine Finset.prod_congr rfl fun r _ => by ring)]
      rw [← Fintype.prod_sum, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have htr_pow : ∀ (a' b' : (Fin n → Fin d) → ℂ),
        ((rankOneRow (powVec a') (powVec b'))ᴴ * rankOneRow (powVec a') (powVec b') *
          choiApply (choiTensorPower (t * n) J) (ketBra (maxEntVecPow D (t * n)) (maxEntVecPow D (t * n)))).trace.re =
        (((rankOneRow a' b')ᴴ * rankOneRow a' b' * Rn).trace.re) ^ t := by
      intro a' b'
      have hcyc : ∀ (m : ℕ) (S : Matrix Unit (Fin m → Fin d × Fin d) ℂ)
          (R : Matrix (Fin m → Fin d × Fin d) (Fin m → Fin d × Fin d) ℂ),
          (Sᴴ * S * R).trace = (S * R * Sᴴ) () () := by
        intro m S R
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
        simp [Matrix.trace, Matrix.diag_apply]
      have hR_real : (((rankOneRow a' b')ᴴ * rankOneRow a' b' * Rn).trace).im = 0 := by
        have hpsd : (rankOneRow a' b' * Rn * (rankOneRow a' b')ᴴ).PosSemidef := by
          have hRn_psd : Rn.PosSemidef := by
            refine choiApply_posSemidef (choiTensorPower_posSemidef n hJ_psd) ?_
            let col : Matrix Unit (Fin n → Fin D × Fin D) ℂ :=
              Matrix.of fun _ a => star (maxEntVecPow D n a)
            have heq : ketBra (maxEntVecPow D n) (maxEntVecPow D n) = colᴴ * col := by
              ext a b; simp [ketBra, col, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self col
          simpa [Matrix.mul_assoc] using hRn_psd.mul_mul_conjTranspose_same (rankOneRow a' b')
        rw [hcyc]
        have h0 := hpsd.dotProduct_mulVec_nonneg (fun _ => 1)
        have hev : star (fun _ : Unit => (1 : ℂ)) ⬝ᵥ
            (rankOneRow a' b' * Rn * (rankOneRow a' b')ᴴ).mulVec (fun _ => 1) =
            (rankOneRow a' b' * Rn * (rankOneRow a' b')ᴴ) () () := by
          simp [dotProduct, Matrix.mulVec]
        rw [hev] at h0
        exact (Complex.le_def.mp h0).2.symm
      rw [hcyc, hfact_bilin, ← hcyc]
      have hreal : ((((rankOneRow a' b')ᴴ * rankOneRow a' b' * Rn).trace.re : ℝ) : ℂ) =
          ((rankOneRow a' b')ᴴ * rankOneRow a' b' * Rn).trace :=
        Complex.ext rfl (by simp [hR_real])
      rw [← hreal, ← Complex.ofReal_pow, Complex.ofReal_re]
    set s_val : ℝ := Real.sqrt (Real.sqrt ((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t)))
    have hs_pos : 0 < s_val := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
    have hr := hrescale (t * n) (powVec u0) (powVec u1) (powVec v0) (powVec v1) s_val hs_pos
    dsimp only at hr
    rw [hfact_bilin, norm_pow, htr_pow, htr_pow, htr_pow, htr_pow] at hr
    have hs2 : s_val ^ 2 = Real.sqrt ((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t)) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hgt_eq : g ^ t = Real.sqrt (Real.sqrt (p00 ^ t * p01 ^ t * p10 ^ t * p11 ^ t)) := by
      have hnn : 0 ≤ p00 * p01 * p10 * p11 := by positivity
      calc
        g ^ t = Real.sqrt (Real.sqrt (p00 * p01 * p10 * p11) ^ t) := (Real.sqrt_pow (Real.sqrt_nonneg _) t).symm
        _ = Real.sqrt (Real.sqrt ((p00 * p01 * p10 * p11) ^ t)) := by rw [Real.sqrt_pow hnn t]
        _ = Real.sqrt (Real.sqrt (p00 ^ t * p01 ^ t * p10 ^ t * p11 ^ t)) := by
              congr 2; ring
    have hterm1 : s_val ^ 2 * Real.sqrt (p00 ^ t * p01 ^ t) = g ^ t := by
      rw [hs2, ← Real.sqrt_mul (by positivity), hgt_eq]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      have : (p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t) * (p00 ^ t * p01 ^ t) ^ 2 =
          p00 ^ t * p01 ^ t * p10 ^ t * p11 ^ t := by
        have hne : p00 ^ t * p01 ^ t ≠ 0 := by positivity
        field_simp [hne]; ring
      rw [← Real.sqrt_sq (by positivity : 0 ≤ p00 ^ t * p01 ^ t),
        ← Real.sqrt_mul (by positivity), this]
    have hterm2 : (s_val ^ 2)⁻¹ * Real.sqrt (p10 ^ t * p11 ^ t) = g ^ t := by
      rw [hs2, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), hgt_eq]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ p10 ^ t * p11 ^ t),
        ← Real.sqrt_mul (by positivity)]
      congr 2
      have hne : p10 ^ t * p11 ^ t ≠ 0 := by positivity
      have hne2 : p00 ^ t * p01 ^ t ≠ 0 := by positivity
      field_simp [hne, hne2]; ring
    have hterm3 : Real.sqrt (p01 ^ t * p10 ^ t) = h ^ t := by
      rw [← mul_pow, Real.sqrt_pow (by positivity)]
    rw [hterm1, hterm2, hterm3] at hr
    have hht : h ^ t ≤ g ^ t := pow_le_pow_left₀ hh_pos.le hhg t
    linarith

/-- **Proposition 3.4 (Generalized Choi-Sandwich Undistillability Criterion)**. -/
theorem proposition_3_4_choi_sandwich {D d : ℕ}
    (JL JM : Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ)
    (hJL : JL.PosSemidef) (hJM : JM.PosSemidef)
    (Q : Matrix ((Fin D × Fin D) × (Fin d × Fin d)) ((Fin D × Fin D) × (Fin d × Fin d)) ℂ)
    (hplus : (bipartiteChoi JL JM + Q).PosSemidef)
    (hminus : (bipartiteChoi JL JM - Q).PosSemidef)
    (hpt : (partialTransposeIn Q).PosSemidef)
    (haff : ∀ (a : Fin D × Fin D) (i j : Fin d × Fin d),
      ∑ b : Fin D × Fin D, (bipartiteChoi JL JM (a, i) (b, j) - Q (a, i) (b, j)) * maxEntVec D b = 0)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (c : ℝ) (hc_pos : 0 < c)
    (hρ : choiApply (bipartiteChoi JL JM) (ketBra (maxEntVec D) (maxEntVec D)) = (c : ℂ) • ρ) :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (E : SeparableOp d n),
        0 < (applySeparableOp E (tensorPower n ρ)).trace.re →
        ∀ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ →
          bellFidelity ψ
            (((applySeparableOp E (tensorPower n ρ)).trace)⁻¹ •
              applySeparableOp E (tensorPower n ρ)) ≤
            (1 + Real.sqrt 2) / 4 := by
  intro n hn E htr ψ hψ
  rcases hψ with ⟨U, hU, rfl⟩
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let A' : Fin E.m → Matrix (Fin 2) (Fin n → Fin d) ℂ := fun r => Uᴴ * E.A r
  let B' : Fin E.m → Matrix (Fin 2) (Fin n → Fin d) ℂ := E.B
  let τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ r : Fin E.m, kronMat (A' r) (B' r) * tensorPower n ρ * (kronMat (A' r) (B' r))ᴴ
  let U1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := kronMat U (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hU1_eq : applySeparableOp E (tensorPower n ρ) = U1 * τ * U1ᴴ := by
    simp only [applySeparableOp, τ, U1, A', B', Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [kronMat_conjTranspose, Matrix.conjTranspose_one]
    simp only [kronMat_mul, Matrix.mul_assoc, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.one_mul, Matrix.mul_one]
    have h1 : U * (Uᴴ * E.A r) = E.A r := by rw [← Matrix.mul_assoc, hUUh, Matrix.one_mul]
    have h2 : (E.A r)ᴴ * U * Uᴴ = (E.A r)ᴴ := by rw [Matrix.mul_assoc, hUUh, Matrix.mul_one]
    rw [h1, h2]
  have hU1_unit : U1ᴴ * U1 = 1 := by
    simp only [U1, kronMat_conjTranspose, Matrix.conjTranspose_one, kronMat_mul, hUhU,
      Matrix.one_mul, kronMat_one]
  have hτ_tr : τ.trace = (applySeparableOp E (tensorPower n ρ)).trace := by
    rw [hU1_eq, Matrix.trace_mul_cycle, hU1_unit, Matrix.one_mul]
  have hτ_tr_pos : 0 < τ.trace.re := by rwa [hτ_tr]
  let J := bipartiteChoi JL JM
  let Rn := choiApply (choiTensorPower n J) (ketBra (maxEntVecPow D n) (maxEntVecPow D n))
  let eOut := choiPowEquiv (Fin d) (Fin d) n
  have hRn_eq : ∀ p q : Fin n → Fin d × Fin d,
      Rn p q = ((c ^ n : ℝ) : ℂ) * tensorPower n ρ (eOut.symm p) (eOut.symm q) := by
    intro p q
    simp only [Rn, choiApply, choiTensorPower, ketBra, Matrix.of_apply, maxEntVecPow,
      tensorPower, eOut, choiPowEquiv, Equiv.coe_fn_symm_mk]
    have h1 : ∀ a : Fin n → Fin D × Fin D,
        ∑ b : Fin n → Fin D × Fin D,
          (∏ k : Fin n, J (a k, p k) (b k, q k)) *
          ((∏ k : Fin n, maxEntVec D (a k)) * star (∏ k : Fin n, maxEntVec D (b k))) =
        ∏ k : Fin n, ∑ bk : Fin D × Fin D,
          J (a k, p k) (bk, q k) * (maxEntVec D (a k) * star (maxEntVec D bk)) := by
      intro a
      simp_rw [star_prod, ← Finset.prod_mul_distrib]
      exact (Fintype.prod_sum _).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum]
    have hsingle : ∀ k : Fin n,
        ∑ ak : Fin D × Fin D, ∑ bk : Fin D × Fin D,
          J (ak, p k) (bk, q k) * (maxEntVec D ak * star (maxEntVec D bk)) =
        (c : ℂ) * ρ (p k) (q k) := by
      intro k
      have hk := congr_fun (congr_fun hρ (p k)) (q k)
      simpa [J, choiApply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using hk
    simp_rw [hsingle, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  let τr (r : Fin E.m) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    kronMat (A' r) (B' r) * tensorPower n ρ * (kronMat (A' r) (B' r))ᴴ
  have hcn_pos : 0 < c ^ n := pow_pos hc_pos n
  have hterm_bound : ∀ r : Fin E.m,
      0 ≤ (τr r (0, 0) (0, 0)).re ∧
      0 ≤ (τr r (0, 1) (0, 1)).re ∧
      0 ≤ (τr r (1, 0) (1, 0)).re ∧
      0 ≤ (τr r (1, 1) (1, 1)).re ∧
      (τr r (0, 0) (0, 0)).im = 0 ∧
      (τr r (0, 1) (0, 1)).im = 0 ∧
      (τr r (1, 0) (1, 0)).im = 0 ∧
      (τr r (1, 1) (1, 1)).im = 0 ∧
      ‖τr r (0, 0) (1, 1)‖ ≤
        (1 / 2) * Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
                             ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re)) := by
    intro r
    let u0 : (Fin n → Fin d) → ℂ := fun a => A' r 0 a
    let u1 : (Fin n → Fin d) → ℂ := fun a => A' r 1 a
    let v0 : (Fin n → Fin d) → ℂ := fun b => B' r 0 b
    let v1 : (Fin n → Fin d) → ℂ := fun b => B' r 1 b
    have hamp := lemma_3_3_amplification JL JM hJL hJM Q hplus hminus hpt haff n u0 u1 v0 v1
    dsimp only at hamp
    have hτ_entry : ∀ i1 i2 j1 j2 : Fin 2,
        (rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b) * Rn *
          (rankOneRow (fun a => A' r j1 a) (fun b => B' r j2 b))ᴴ) () () =
        ((c ^ n : ℝ) : ℂ) * τr r (i1, i2) (j1, j2) := by
      intro i1 i2 j1 j2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneRow, Matrix.of_apply,
        τr, kronMat]
      simp_rw [hRn_eq]
      rw [Fintype.sum_equiv eOut.symm _ (fun q : (Fin n → Fin d) × (Fin n → Fin d) =>
        (∑ p : (Fin n → Fin d) × (Fin n → Fin d),
          (A' r i1 p.1 * B' r i2 p.2) * (((c ^ n : ℝ) : ℂ) * tensorPower n ρ p q)) *
        star (A' r j1 q.1 * B' r j2 q.2)) (fun q => by
          congr 1
          exact Fintype.sum_equiv eOut.symm _ _ fun p => rfl)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun p _ => by ring
    have hdiag_eq : ∀ i1 i2 : Fin 2,
        ((rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b))ᴴ *
          rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b) * Rn).trace =
        ((c ^ n : ℝ) : ℂ) * τr r (i1, i2) (i1, i2) := by
      intro i1 i2
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
      simpa [Matrix.trace, Matrix.diag_apply] using hτ_entry i1 i2 i1 i2
    have hdiag_im : ∀ i1 i2 : Fin 2, (τr r (i1, i2) (i1, i2)).im = 0 := by
      intro i1 i2
      have hRn_psd : Rn.PosSemidef := by
        refine choiApply_posSemidef (choiTensorPower_posSemidef n (bipartiteChoi_posSemidef hJL hJM)) ?_
        let col : Matrix Unit (Fin n → Fin D × Fin D) ℂ := Matrix.of fun _ a => star (maxEntVecPow D n a)
        have heq : ketBra (maxEntVecPow D n) (maxEntVecPow D n) = colᴴ * col := by
          ext a b; simp [ketBra, col, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self col
      have h1 : (rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b) * Rn *
          (rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b))ᴴ).PosSemidef := by
        simpa [Matrix.mul_assoc] using hRn_psd.mul_mul_conjTranspose_same _
      have h0 := h1.dotProduct_mulVec_nonneg (fun _ => 1)
      have hev : star (fun _ : Unit => (1 : ℂ)) ⬝ᵥ
          (rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b) * Rn *
            (rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b))ᴴ).mulVec (fun _ => 1) =
          ((c ^ n : ℝ) : ℂ) * τr r (i1, i2) (i1, i2) := by
        simpa [dotProduct, Matrix.mulVec] using hτ_entry i1 i2 i1 i2
      rw [hev] at h0
      have him := (Complex.le_def.mp h0).2.symm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at him
      exact (mul_eq_zero.mp him).resolve_left hcn_pos.ne'
    have hre_scale : ∀ i1 i2 : Fin 2,
        (((rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b))ᴴ *
          rankOneRow (fun a => A' r i1 a) (fun b => B' r i2 b) * Rn).trace).re =
        c ^ n * (τr r (i1, i2) (i1, i2)).re := by
      intro i1 i2
      rw [hdiag_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
    rcases hamp with ⟨h00, h01, h10, h11, h4⟩
    rw [hre_scale 0 0] at h00 h4
    rw [hre_scale 0 1] at h01 h4
    rw [hre_scale 1 0] at h10 h4
    rw [hre_scale 1 1] at h11 h4
    rw [hτ_entry 0 0 1 1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcn_pos.le] at h4
    have hp00 : 0 ≤ (τr r (0, 0) (0, 0)).re := nonneg_of_mul_nonneg_right h00 hcn_pos
    have hp01 : 0 ≤ (τr r (0, 1) (0, 1)).re := nonneg_of_mul_nonneg_right h01 hcn_pos
    have hp10 : 0 ≤ (τr r (1, 0) (1, 0)).re := nonneg_of_mul_nonneg_right h10 hcn_pos
    have hp11 : 0 ≤ (τr r (1, 1) (1, 1)).re := nonneg_of_mul_nonneg_right h11 hcn_pos
    have h4' : ‖τr r (0, 0) (1, 1)‖ ^ 4 ≤
        (τr r (0, 0) (0, 0)).re * (τr r (0, 1) (0, 1)).re *
        (τr r (1, 0) (1, 0)).re * (τr r (1, 1) (1, 1)).re := by
      have hfac : (c ^ n * ‖τr r (0, 0) (1, 1)‖) ^ 4 = (c ^ n) ^ 4 * ‖τr r (0, 0) (1, 1)‖ ^ 4 := by ring
      have hfac2 : (c ^ n * (τr r (0, 0) (0, 0)).re) * (c ^ n * (τr r (0, 1) (0, 1)).re) *
          (c ^ n * (τr r (1, 0) (1, 0)).re) * (c ^ n * (τr r (1, 1) (1, 1)).re) =
          (c ^ n) ^ 4 * ((τr r (0, 0) (0, 0)).re * (τr r (0, 1) (0, 1)).re *
            (τr r (1, 0) (1, 0)).re * (τr r (1, 1) (1, 1)).re) := by ring
      rw [hfac, hfac2] at h4
      exact le_of_mul_le_mul_left h4 (pow_pos hcn_pos 4)
    have hamgm :
        (τr r (0, 0) (0, 0)).re * (τr r (0, 1) (0, 1)).re *
        (τr r (1, 0) (1, 0)).re * (τr r (1, 1) (1, 1)).re ≤
        ((1 / 2) * Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
                              ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re))) ^ 4 := by
      have hsq : (Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
          ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re))) ^ 2 =
          ((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
          ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re) :=
        Real.sq_sqrt (by positivity)
      have hpow4 : ((1 / 2) * Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
          ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re))) ^ 4 =
          (1 / 16) * (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) ^ 2 *
                      ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re) ^ 2) := by
        calc
          ((1 / 2) * Real.sqrt _) ^ 4 = (1 / 16) * ((Real.sqrt _) ^ 2) ^ 2 := by ring
          _ = _ := by rw [hsq]; ring
      rw [hpow4]
      have ha : 4 * ((τr r (0, 0) (0, 0)).re * (τr r (1, 1) (1, 1)).re) ≤
          ((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) ^ 2 := by
        nlinarith [sq_nonneg ((τr r (0, 0) (0, 0)).re - (τr r (1, 1) (1, 1)).re)]
      have hb : 4 * ((τr r (0, 1) (0, 1)).re * (τr r (1, 0) (1, 0)).re) ≤
          ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re) ^ 2 := by
        nlinarith [sq_nonneg ((τr r (0, 1) (0, 1)).re - (τr r (1, 0) (1, 0)).re)]
      have hmul := mul_le_mul ha hb (by positivity) (sq_nonneg _)
      linarith
    have hle_norm : ‖τr r (0, 0) (1, 1)‖ ≤
        (1 / 2) * Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
                             ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re)) := by
      have h4tot := h4'.trans hamgm
      by_contra hgt
      push Not at hgt
      have hpow_lt : ((1 / 2) * Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
          ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re))) ^ 4 < ‖τr r (0, 0) (1, 1)‖ ^ 4 :=
        pow_lt_pow_left₀ hgt (by positivity) (by norm_num)
      linarith
    exact ⟨hp00, hp01, hp10, hp11, hdiag_im 0 0, hdiag_im 0 1, hdiag_im 1 0, hdiag_im 1 1, hle_norm⟩
  set S : ℝ := ∑ r : Fin E.m, ((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re)
  set Q_tot : ℝ := ∑ r : Fin E.m, ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re)
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun r _ => add_nonneg (hterm_bound r).1 (hterm_bound r).2.2.2.1
  have hQ_nn : 0 ≤ Q_tot := Finset.sum_nonneg fun r _ => add_nonneg (hterm_bound r).2.1 (hterm_bound r).2.2.1
  have htr_sum : τ.trace.re = S + Q_tot := by
    have htr_re : τ.trace.re = ∑ r : Fin E.m, (τr r).trace.re := by
      simp only [τ, τr, Matrix.trace_sum, Complex.re_sum]
    rw [htr_re, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_re]
    ring
  have htr_im : τ.trace.im = 0 := by
    simp only [τ, τr, Matrix.trace_sum, Complex.im_sum]
    apply Finset.sum_eq_zero; intro r _
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Complex.add_im]
    rw [(hterm_bound r).2.2.2.2.1, (hterm_bound r).2.2.2.2.2.1,
        (hterm_bound r).2.2.2.2.2.2.1, (hterm_bound r).2.2.2.2.2.2.2.1]
    ring
  have htr_real : (τ.trace.re : ℂ) = τ.trace := Complex.ext rfl (by simp [htr_im])
  have hCS : ∑ r : Fin E.m,
      Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
                 ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re)) ≤
      Real.sqrt (S * Q_tot) := by
    have hsq : (∑ r : Fin E.m,
        Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
                   ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re))) ^ 2 ≤ S * Q_tot := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin E.m))
        (fun r => Real.sqrt ((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re))
        (fun r => Real.sqrt ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re))
      have hlhs : ∑ r : Fin E.m,
          Real.sqrt ((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
          Real.sqrt ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re) =
          ∑ r : Fin E.m, Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
            ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        exact (Real.sqrt_mul (add_nonneg (hterm_bound r).1 (hterm_bound r).2.2.2.1) _).symm
      have hrhs1 : ∑ r : Fin E.m,
          (Real.sqrt ((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re)) ^ 2 = S := by
        refine Finset.sum_congr rfl fun r _ =>
          Real.sq_sqrt (add_nonneg (hterm_bound r).1 (hterm_bound r).2.2.2.1)
      have hrhs2 : ∑ r : Fin E.m,
          (Real.sqrt ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re)) ^ 2 = Q_tot := by
        refine Finset.sum_congr rfl fun r _ =>
          Real.sq_sqrt (add_nonneg (hterm_bound r).2.1 (hterm_bound r).2.2.1)
      rw [hlhs, hrhs1, hrhs2] at h1
      exact h1
    exact Real.le_sqrt_of_sq_le hsq
  have hoff : (τ (0, 0) (1, 1)).re ≤ (1 / 2) * Real.sqrt (S * Q_tot) := by
    calc
      (τ (0, 0) (1, 1)).re ≤ ‖τ (0, 0) (1, 1)‖ := Complex.re_le_norm _
      _ = ‖∑ r : Fin E.m, τr r (0, 0) (1, 1)‖ := by simp [τ, τr, Matrix.sum_apply]
      _ ≤ ∑ r : Fin E.m, ‖τr r (0, 0) (1, 1)‖ := norm_sum_le _ _
      _ ≤ ∑ r : Fin E.m, (1 / 2) *
            Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
                       ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re)) :=
          Finset.sum_le_sum fun r _ => (hterm_bound r).2.2.2.2.2.2.2.2
      _ = (1 / 2) * ∑ r : Fin E.m,
            Real.sqrt (((τr r (0, 0) (0, 0)).re + (τr r (1, 1) (1, 1)).re) *
                       ((τr r (0, 1) (0, 1)).re + (τr r (1, 0) (1, 0)).re)) := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / 2) * Real.sqrt (S * Q_tot) := by linarith
  have hfid_eq :
      bellFidelity (fun (i, j) => ((Real.sqrt 2 : ℂ)⁻¹) * U i j)
        (((applySeparableOp E (tensorPower n ρ)).trace)⁻¹ •
          applySeparableOp E (tensorPower n ρ)) =
      (S + (τ (0, 0) (1, 1)).re + (τ (1, 1) (0, 0)).re) / (2 * τ.trace.re) := by
    let φ : Fin 2 × Fin 2 → ℂ := fun (i, j) => if i = j then ((Real.sqrt 2 : ℂ)⁻¹) else 0
    have hψ_eq : (fun (i, j) => ((Real.sqrt 2 : ℂ)⁻¹) * U i j) = U1.mulVec φ := by
      ext ⟨i, j⟩
      simp only [Matrix.mulVec, dotProduct, U1, kronMat, Matrix.of_apply, φ, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ haj
        apply Finset.sum_eq_zero; intro b _
        by_cases hab : a = b
        · subst hab; simp [Ne.symm haj]
        · simp [hab]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdot_inv :
        star (U1.mulVec φ) ⬝ᵥ (U1 * τ * U1ᴴ).mulVec (U1.mulVec φ) =
        star φ ⬝ᵥ τ.mulVec φ := by
      have hK : ∀ (K L : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (z : Fin 2 × Fin 2 → ℂ),
          star (K.mulVec z) ⬝ᵥ L.mulVec z = star z ⬝ᵥ (Kᴴ * L).mulVec z := by
        intro K L z
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, star_sum, star_mul]
        calc
          ∑ x, (∑ y, star (z y) * star (K x y)) * ∑ w, L x w * z w
              = ∑ x, ∑ y, ∑ w, star (z y) * ((star (K x y) * L x w) * z w) := by
                refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ => by ring
          _ = ∑ y, star (z y) * ∑ w, (∑ x, star (K x y) * L x w) * z w := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun w _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
      rw [Matrix.mulVec_mulVec, hK, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1_unit,
        Matrix.one_mul, Matrix.mul_assoc, hU1_unit, Matrix.mul_one]
    have hφ_eval : (star φ ⬝ᵥ τ.mulVec φ).re =
        (S + (τ (0, 0) (1, 1)).re + (τ (1, 1) (0, 0)).re) / 2 := by
      have hstar_s2 : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← inv_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have hsum : star φ ⬝ᵥ τ.mulVec φ =
          (2 : ℂ)⁻¹ * (τ (0, 0) (0, 0) + τ (1, 1) (1, 1) + τ (0, 0) (1, 1) + τ (1, 1) (0, 0)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, φ, Fintype.sum_prod_type,
          Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, Fin.one_ne_zero, zero_mul, mul_zero,
          add_zero, zero_add, star_zero, hstar_s2]
        calc
          ((Real.sqrt 2 : ℂ)⁻¹) * (τ (0, 0) (0, 0) * ((Real.sqrt 2 : ℂ)⁻¹) +
            τ (0, 0) (1, 1) * ((Real.sqrt 2 : ℂ)⁻¹)) +
          ((Real.sqrt 2 : ℂ)⁻¹) * (τ (1, 1) (0, 0) * ((Real.sqrt 2 : ℂ)⁻¹) +
            τ (1, 1) (1, 1) * ((Real.sqrt 2 : ℂ)⁻¹))
              = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
                  (τ (0, 0) (0, 0) + τ (1, 1) (1, 1) + τ (0, 0) (1, 1) + τ (1, 1) (0, 0)) := by ring
          _ = _ := by rw [hinv2]
      rw [hsum]
      have hS_eq : (τ (0, 0) (0, 0)).re + (τ (1, 1) (1, 1)).re = S := by
        simp only [S, τ, τr, Matrix.sum_apply, Complex.re_sum, Finset.sum_add_distrib]
      have h2inv : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [h2inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      simp only [Complex.add_re, zero_mul, sub_zero]
      linarith
    simp only [bellFidelity, hψ_eq, hU1_eq, ← hτ_tr, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hdot_inv, ← htr_real]
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hφ_eval]
    ring
  have hτ_herm_re : (τ (1, 1) (0, 0)).re = (τ (0, 0) (1, 1)).re := by
    have hρ_herm : ρ.IsHermitian := by
      have hR1_psd : (choiApply (bipartiteChoi JL JM) (ketBra (maxEntVec D) (maxEntVec D))).PosSemidef := by
        refine choiApply_posSemidef (bipartiteChoi_posSemidef hJL hJM) ?_
        let col : Matrix Unit (Fin D × Fin D) ℂ := Matrix.of fun _ a => star (maxEntVec D a)
        have heq : ketBra (maxEntVec D) (maxEntVec D) = colᴴ * col := by
          ext a b; simp [ketBra, col, Matrix.mul_apply, Matrix.conjTranspose_apply]
        rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self col
      rw [hρ] at hR1_psd
      have h1 := hR1_psd.1
      ext i j
      have hij := congr_fun (congr_fun h1.eq i) j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
        Complex.star_def, Complex.conj_ofReal] at hij
      have hcne : (c : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
      have : (c : ℂ) * star (ρ j i) = (c : ℂ) * ρ i j := by
        rw [mul_comm (c : ℂ) (star (ρ j i))]; exact hij
      exact mul_left_cancel₀ hcne this
    have hτ_herm : τ.IsHermitian := by
      have htp_herm : (tensorPower n ρ).IsHermitian := by
        ext ⟨a, b⟩ ⟨a', b'⟩
        simp only [tensorPower, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
        refine Finset.prod_congr rfl fun k _ => ?_
        have hk := congr_fun (congr_fun hρ_herm.eq (a k, b k)) (a' k, b' k)
        simpa [Matrix.conjTranspose_apply] using hk
      simp only [τ, Matrix.IsHermitian, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, htp_herm.eq,
        Matrix.mul_assoc]
    have h1 := congr_fun (congr_fun hτ_herm.eq (0, 0)) (1, 1)
    simp only [Matrix.conjTranspose_apply] at h1
    have h2 := congr_arg Complex.re h1
    simpa [Complex.star_def, Complex.conj_re] using h2
  rw [hfid_eq, hτ_herm_re]
  set s : ℝ := S / τ.trace.re
  have hs0 : 0 ≤ s := div_nonneg hS_nn hτ_tr_pos.le
  have hs1 : s ≤ 1 := by
    rw [div_le_one hτ_tr_pos, htr_sum]; linarith
  have h1ms : 1 - s = Q_tot / τ.trace.re := by
    rw [eq_div_iff hτ_tr_pos.ne', sub_mul, one_mul, div_mul_cancel₀ _ hτ_tr_pos.ne', htr_sum]; ring
  have hstep1 : (S + (τ (0, 0) (1, 1)).re + (τ (0, 0) (1, 1)).re) / (2 * τ.trace.re) ≤
      (s + Real.sqrt (s * (1 - s))) / 2 := by
    have hsqrt_eq : Real.sqrt (S * Q_tot) / τ.trace.re = Real.sqrt (s * (1 - s)) := by
      rw [h1ms, div_mul_div_comm, Real.sqrt_div (by positivity), Real.sqrt_mul_self hτ_tr_pos.le]
    have hdiv : (S + 2 * ((1 / 2) * Real.sqrt (S * Q_tot))) / (2 * τ.trace.re) =
        (s + Real.sqrt (s * (1 - s))) / 2 := by
      rw [← hsqrt_eq]; field_simp [hτ_tr_pos.ne']; ring
    rw [← hdiv]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith
  have hstep2 : (s + Real.sqrt (s * (1 - s))) / 2 ≤ (1 + Real.sqrt 2) / 4 := by
    have h2_ge : 1 ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hrhs_nn : 0 ≤ Real.sqrt 2 + (1 - 2 * s) := by linarith
    have hsq : 4 * (s * (1 - s)) ≤ (Real.sqrt 2 + (1 - 2 * s)) ^ 2 := by
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hid : (Real.sqrt 2 + (1 - 2 * s)) ^ 2 - 4 * (s * (1 - s)) =
          (4 * s - 2 - Real.sqrt 2) ^ 2 / 2 := by
        nlinarith [hsq2]
      have hnn : 0 ≤ (4 * s - 2 - Real.sqrt 2) ^ 2 / 2 := by positivity
      linarith
    have hsqrt_le : 2 * Real.sqrt (s * (1 - s)) ≤ Real.sqrt 2 + (1 - 2 * s) := by
      have h1 : Real.sqrt (4 * (s * (1 - s))) ≤ Real.sqrt ((Real.sqrt 2 + (1 - 2 * s)) ^ 2) :=
        Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq hrhs_nn, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h1
      exact h1
    linarith
  exact hstep1.trans hstep2

end Entanglement

end
