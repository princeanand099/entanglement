/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Entanglement.Basic
import Entanglement.MatrixInequalities

/-!
# Section 2.1 & Section 3.1: Choi–Jamiołkowski Representation and Block Positivity (Lemma 3.1)

This module proves:
- Lemma 2.2: Choi–Jamiołkowski correspondence (`choiApply`, `partialTransposeIn`, `choiAdjoint`,
  complete positivity of `choiApply` from `J.PosSemidef`, and positivity of `choiAdjoint`).
- Lemma 3.1 (`lemma_3_1_block_positivity`): Tensor-power lifting of the four single-copy
  Choi-sandwich conditions to the `2 × 2` PSD block matrix `Ω_{v,w}`.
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

lemma matTensorPower_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ℕ) {J : Matrix ι ι ℂ} (hJ : J.PosSemidef) :
    (matTensorPower n J).PosSemidef := by
  by_cases hn : n = 0
  · subst hn
    have h1 : matTensorPower 0 J = (1 : Matrix (Fin 0 → ι) (Fin 0 → ι) ℂ) := by
      ext a b; have : a = b := Subsingleton.elim a b; subst this; simp [matTensorPower]
    rw [h1]; exact Matrix.PosSemidef.one
  · have h := lemma_2_6_tensorPower_sandwich J 0 (by simpa) (by simpa) n (Nat.pos_of_ne_zero hn)
    have h0 : matTensorPower n (0 : Matrix ι ι ℂ) = 0 := by
      ext a b
      simp only [matTensorPower, Matrix.of_apply, Matrix.zero_apply, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, zero_pow hn]
    simpa [h0] using h.1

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
  by_cases hn : n = 0
  · subst hn
    have h0 : choiTensorPower 0 J - choiTensorPower 0 Q = 0 := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [choiTensorPower]
    rw [h0]; exact Matrix.PosSemidef.zero
  · have hsub : choiTensorPower n J - choiTensorPower n Q =
        (matTensorPower n J - matTensorPower n Q).submatrix
          (choiPowEquiv α β n) (choiPowEquiv α β n) := by
      ext ⟨a, i⟩ ⟨b, j⟩
      simp [choiTensorPower, matTensorPower, choiPowEquiv]
    rw [hsub]
    exact (lemma_2_6_tensorPower_sandwich J Q hplus hminus n (Nat.pos_of_ne_zero hn)).1.submatrix
      (choiPowEquiv α β n)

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
    have h := congr_fun (congr_fun hM.1.eq i) j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using (congr_arg star h).symm
  refine posSemidef_of_dotProduct_mulVec hH fun x => ?_
  have hx := hM.dotProduct_mulVec_nonneg (star x)
  have heq : star x ⬝ᵥ Mᵀ.mulVec x = star (star x) ⬝ᵥ M.mulVec (star x) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Pi.star_apply, star_star]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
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
    simp only [choiApply, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, T]
    rw [Fintype.sum_prod_type]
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
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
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
    simp only [choiAdjoint, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, T]
    rw [Fintype.sum_prod_type]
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
            rw [Finset.sum_comm, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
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
    rw [Complex.star_def, h]; ring
  have hQherm : Q.IsHermitian := by
    have h2Q : (J + Q - (J - Q)).IsHermitian := hplus.1.sub hminus.1
    have heq : Q = ((1 / 2 : ℝ) : ℂ) • (J + Q - (J - Q)) := by
      ext a b; simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply]; ring
    rw [heq]
    ext a b
    have h := congr_fun (congr_fun h2Q.eq a) b
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul,
      Complex.star_def, Complex.conj_ofReal] at h ⊢
    rw [Complex.star_def, h]; ring
  have haff_R : ∀ (a : Fin D × Fin D) (i j : Fin d × Fin d),
      ∑ b : Fin D × Fin D, J (a, i) (b, j) * maxEntVec D b =
      ∑ b : Fin D × Fin D, Q (a, i) (b, j) * maxEntVec D b := by
    intro a i j
    have h0 := haff a i j
    simp only [sub_mul, Finset.sum_sub_distrib] at h0
    exact sub_eq_zero.mp h0
  have hstar_uD : ∀ b : Fin D × Fin D, star (maxEntVec D b) = maxEntVec D b := by
    rintro ⟨b1, b2⟩; simp [maxEntVec]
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

end Entanglement

end
