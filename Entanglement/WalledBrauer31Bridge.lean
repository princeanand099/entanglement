/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.WalledBrauer31

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

private lemma forall_fin_four {P : Fin 4 → Prop} :
    (∀ m : Fin 4, P m) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ m; fin_cases m <;> assumption

/-! ### 5. Bridging `B_{3,1}(d)` to `bipartiteChoi`, `partialTransposeIn`, and `proposition_3_4_choi_sandwich` -/

/-- Reindexing equivalence between `(Fin d × Fin d) × (Fin d × Fin d)` and `Fin 4 → Fin d`. -/
def e4Equiv (d : ℕ) : (Fin d × Fin d) × (Fin d × Fin d) ≃ (Fin 4 → Fin d) where
  toFun p := ![p.1.1, p.1.2, p.2.1, p.2.2]
  invFun f := ((f 0, f 1), (f 2, f 3))
  left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
  right_inv f := by funext k; fin_cases k <;> rfl

/-- Left channel Choi matrix `J_L = 5 I_{d²} - 3 F_d`. -/
def wbJL (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (5 : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - (3 : ℂ) • swapMatrix d

/-- Right channel Choi matrix `J_M = I_{d²} + 2 |Φ⁺_d⟩⟨Φ⁺_d|`. -/
def wbJM (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (2 : ℂ) • ketBra (maxEntVec d) (maxEntVec d)

lemma wbJL_posSemidef (d : ℕ) : (wbJL d).PosSemidef := by
  have h1 : (1 - swapMatrix d)ᴴ * (1 - swapMatrix d) = (2 : ℂ) • (1 - swapMatrix d) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (swapMatrix_isHermitian d).eq,
      sub_mul, mul_sub, mul_sub, one_mul, mul_one, swapMatrix_sq]
    ext i j; simp; ring
  have h2 : (1 + swapMatrix d)ᴴ * (1 + swapMatrix d) = (2 : ℂ) • (1 + swapMatrix d) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, (swapMatrix_isHermitian d).eq,
      add_mul, mul_add, mul_add, one_mul, mul_one, swapMatrix_sq]
    ext i j; simp; ring
  have heq : wbJL d =
      (2 : ℂ) • ((1 - swapMatrix d)ᴴ * (1 - swapMatrix d)) +
      ((1 / 2 : ℝ) : ℂ) • ((1 + swapMatrix d)ᴴ * (1 + swapMatrix d)) := by
    rw [h1, h2]
    ext i j; simp [wbJL]; ring
  rw [heq]
  have h2c : (0 : ℂ) ≤ (2 : ℂ) := by rw [Complex.le_def]; norm_num
  have hhc : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := by rw [Complex.le_def]; norm_num
  exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul h2c).add
    ((Matrix.posSemidef_conjTranspose_mul_self _).smul hhc)

lemma wbJM_posSemidef (d : ℕ) : (wbJM d).PosSemidef := by
  have hkb : (ketBra (maxEntVec d) (maxEntVec d)).PosSemidef := by
    let col : Matrix Unit (Fin d × Fin d) ℂ := Matrix.of fun _ j => star (maxEntVec d j)
    have heq : ketBra (maxEntVec d) (maxEntVec d) = colᴴ * col := by
      ext i j; simp [ketBra, col, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self col
  have h2c : (0 : ℂ) ≤ (2 : ℂ) := by rw [Complex.le_def]; norm_num
  exact Matrix.PosSemidef.one.add (hkb.smul h2c)

/-- Base coefficients of `bipartiteChoi (wbJL d) (wbJM d)` in `B_{3,1}(d)`. -/
def jBaseCoeff : Fin 24 → ℤ
  | 0 => 5
  | 5 => 10
  | 14 => -3
  | 16 => -6
  | _ => 0

/-- `bipartiteChoi (wbJL d) (wbJM d)` equals `5 B₀ + 10 B₅ - 3 B₁₄ - 6 B₁₆` under `e4Equiv d`. -/
lemma bipartiteChoi_wbJL_wbJM_eq (d : ℕ) :
    bipartiteChoi (wbJL d) (wbJM d) =
      (∑ k : Fin 24, ((jBaseCoeff k : ℤ) : ℂ) • wbOp (d := d) dual31 (perm24 k)).submatrix
        (e4Equiv d) (e4Equiv d) := by
  ext ⟨⟨a0, a1⟩, ⟨i0, i1⟩⟩ ⟨⟨b0, b1⟩, ⟨j0, j1⟩⟩
  simp only [bipartiteChoi, wbJL, wbJM, swapMatrix, ketBra, maxEntVec, Matrix.submatrix,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, Prod.mk.injEq, smul_eq_mul, e4Equiv, Equiv.coe_fn_mk]
  have hsum24 :
      ∑ k : Fin 24, ((jBaseCoeff k : ℤ) : ℂ) *
        wbOp (d := d) dual31 (perm24 k) ![a0, a1, i0, i1] ![b0, b1, j0, j1] =
      (5 : ℂ) * wbOp (d := d) dual31 (perm24 0) ![a0, a1, i0, i1] ![b0, b1, j0, j1] +
      (10 : ℂ) * wbOp (d := d) dual31 (perm24 5) ![a0, a1, i0, i1] ![b0, b1, j0, j1] +
      (-3 : ℂ) * wbOp (d := d) dual31 (perm24 14) ![a0, a1, i0, i1] ![b0, b1, j0, j1] +
      (-6 : ℂ) * wbOp (d := d) dual31 (perm24 16) ![a0, a1, i0, i1] ![b0, b1, j0, j1] := by
    rw [Fin.sum_univ_def]
    simp [List.finRange, jBaseCoeff]
    ring
  rw [hsum24]
  have hB0 : wbOp (d := d) dual31 (perm24 0) ![a0, a1, i0, i1] ![b0, b1, j0, j1] =
      if a0 = b0 ∧ i0 = j0 ∧ a1 = b1 ∧ i1 = j1 then 1 else 0 := by
    have hp : perm24 0 = mkPerm4 ![0, 1, 2, 3] ![0, 1, 2, 3] (by decide) (by decide) := rfl
    rw [hp]
    by_cases h : a0 = b0 ∧ i0 = j0 ∧ a1 = b1 ∧ i1 = j1
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [wbOp, forall_fin_four, dual31, mkPerm4]
    · simp only [wbOp, Matrix.of_apply, h, ↓reduceIte]
      refine if_neg fun h2 => h ?_
      simp only [forall_fin_four, dual31, mkPerm4, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte] at h2
      exact ⟨h2.1, h2.2.2.1, h2.2.1.symm, h2.2.2.2⟩
  have hB5 : wbOp (d := d) dual31 (perm24 5) ![a0, a1, i0, i1] ![b0, b1, j0, j1] =
      if a0 = b0 ∧ i0 = j0 ∧ a1 = i1 ∧ b1 = j1 then 1 else 0 := by
    have hp : perm24 5 = mkPerm4 ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide) := rfl
    rw [hp]
    by_cases h : a0 = b0 ∧ i0 = j0 ∧ a1 = i1 ∧ b1 = j1
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [wbOp, forall_fin_four, dual31, mkPerm4]
    · simp only [wbOp, Matrix.of_apply, h, ↓reduceIte]
      refine if_neg fun h2 => h ?_
      simp only [forall_fin_four, dual31, mkPerm4, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte] at h2
      exact ⟨h2.1, h2.2.2.1, h2.2.2.2.symm, h2.2.1⟩
  have hB14 : wbOp (d := d) dual31 (perm24 14) ![a0, a1, i0, i1] ![b0, b1, j0, j1] =
      if a0 = j0 ∧ i0 = b0 ∧ a1 = b1 ∧ i1 = j1 then 1 else 0 := by
    have hp : perm24 14 = mkPerm4 ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide) := rfl
    rw [hp]
    by_cases h : a0 = j0 ∧ i0 = b0 ∧ a1 = b1 ∧ i1 = j1
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [wbOp, forall_fin_four, dual31, mkPerm4]
    · simp only [wbOp, Matrix.of_apply, h, ↓reduceIte]
      refine if_neg fun h2 => h ?_
      simp only [forall_fin_four, dual31, mkPerm4, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte] at h2
      exact ⟨h2.1, h2.2.2.1, h2.2.1.symm, h2.2.2.2⟩
  have hB16 : wbOp (d := d) dual31 (perm24 16) ![a0, a1, i0, i1] ![b0, b1, j0, j1] =
      if a0 = j0 ∧ i0 = b0 ∧ a1 = i1 ∧ b1 = j1 then 1 else 0 := by
    have hp : perm24 16 = mkPerm4 ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide) := rfl
    rw [hp]
    by_cases h : a0 = j0 ∧ i0 = b0 ∧ a1 = i1 ∧ b1 = j1
    · rcases h with ⟨rfl, rfl, rfl, rfl⟩
      simp [wbOp, forall_fin_four, dual31, mkPerm4]
    · simp only [wbOp, Matrix.of_apply, h, ↓reduceIte]
      refine if_neg fun h2 => h ?_
      simp only [forall_fin_four, dual31, mkPerm4, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte] at h2
      exact ⟨h2.1, h2.2.2.1, h2.2.2.2.symm, h2.2.1⟩
  rw [hB0, hB5, hB14, hB16]
  have hstar : (if a1 = i1 then (1 : ℂ) else 0) * star (if b1 = j1 then (1 : ℂ) else 0) =
      if a1 = i1 ∧ b1 = j1 then 1 else 0 := by
    by_cases ha : a1 = i1 <;> by_cases hb : b1 = j1 <;> simp [ha, hb]
  rw [hstar]
  have hmul : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P ∧ Q then (1 : ℂ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
    intro P Q _ _; by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]
  have hB0' : (if a0 = b0 ∧ i0 = j0 ∧ a1 = b1 ∧ i1 = j1 then (1 : ℂ) else 0) =
      (if a0 = b0 ∧ i0 = j0 then 1 else 0) * (if a1 = b1 ∧ i1 = j1 then 1 else 0) := by
    rw [← hmul]; congr 1; tauto
  have hB5' : (if a0 = b0 ∧ i0 = j0 ∧ a1 = i1 ∧ b1 = j1 then (1 : ℂ) else 0) =
      (if a0 = b0 ∧ i0 = j0 then 1 else 0) * (if a1 = i1 ∧ b1 = j1 then 1 else 0) := by
    rw [← hmul]; congr 1; tauto
  have hB14' : (if a0 = j0 ∧ i0 = b0 ∧ a1 = b1 ∧ i1 = j1 then (1 : ℂ) else 0) =
      (if a0 = j0 ∧ i0 = b0 then 1 else 0) * (if a1 = b1 ∧ i1 = j1 then 1 else 0) := by
    rw [← hmul]; congr 1; tauto
  have hB16' : (if a0 = j0 ∧ i0 = b0 ∧ a1 = i1 ∧ b1 = j1 then (1 : ℂ) else 0) =
      (if a0 = j0 ∧ i0 = b0 then 1 else 0) * (if a1 = i1 ∧ b1 = j1 then 1 else 0) := by
    rw [← hmul]; congr 1; tauto
  rw [hB0', hB5', hB14', hB16']
  ring

/-- Exact partial-transpose conjugation identity for `wbOp dual31 (perm24 k)`. -/
lemma partialTransposeIn_wbOp_eq (d : ℕ) (k : Fin 24) :
    (partialTransposeIn ((wbOp (d := d) dual31 (perm24 k)).submatrix (e4Equiv d) (e4Equiv d))) =
      ((wbOp (d := d) dual31 (perm24 (ptConjIdx24 k))).submatrix
        (fun x : (Fin d × Fin d) × (Fin d × Fin d) => ![x.1.2, x.1.1, x.2.1, x.2.2])
        (fun x : (Fin d × Fin d) × (Fin d × Fin d) => ![x.1.2, x.1.1, x.2.1, x.2.2])) := by
  ext ⟨⟨a0, a1⟩, ⟨i0, i1⟩⟩ ⟨⟨b0, b1⟩, ⟨j0, j1⟩⟩
  simp only [partialTransposeIn, Matrix.submatrix, Matrix.of_apply, wbOp, e4Equiv, Equiv.coe_fn_mk,
    ← perm24_ptConj k]
  have hiff :
      (∀ m : Fin 4,
        (if dual31 m then (![b0, b1, i0, i1] : Fin 4 → Fin d) m else ![a0, a1, j0, j1] m) =
        (if dual31 (perm24 k m) then ![a0, a1, j0, j1] (perm24 k m) else ![b0, b1, i0, i1] (perm24 k m))) ↔
      (∀ m : Fin 4,
        (if dual31 m then (![b1, b0, j0, j1] : Fin 4 → Fin d) m else ![a1, a0, i0, i1] m) =
        (if dual31 ((swap01 * (perm24 k)⁻¹ * swap01) m) then
          ![a1, a0, i0, i1] ((swap01 * (perm24 k)⁻¹ * swap01) m)
         else ![b1, b0, j0, j1] ((swap01 * (perm24 k)⁻¹ * swap01) m))) := by
    have hsideA : ∀ m : Fin 4,
        (if dual31 m then (![b1, b0, j0, j1] : Fin 4 → Fin d) m else ![a1, a0, i0, i1] m) =
        (if dual31 (swap01 m) then ![a0, a1, j0, j1] (swap01 m) else ![b0, b1, i0, i1] (swap01 m)) := by
      intro m; fin_cases m <;> simp [dual31, swap01, Equiv.swap_apply_def]
    have hsideB : ∀ m : Fin 4,
        (if dual31 m then (![a1, a0, i0, i1] : Fin 4 → Fin d) m else ![b1, b0, j0, j1] m) =
        (if dual31 (swap01 m) then ![b0, b1, i0, i1] (swap01 m) else ![a0, a1, j0, j1] (swap01 m)) := by
      intro m; fin_cases m <;> simp [dual31, swap01, Equiv.swap_apply_def]
    constructor
    · intro h m
      rw [hsideA m, hsideB]
      have hsw : swap01 ((swap01 * (perm24 k)⁻¹ * swap01) m) = (perm24 k)⁻¹ (swap01 m) := by
        simp [swap01]
      rw [hsw]
      have hm := h ((perm24 k)⁻¹ (swap01 m))
      rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hm
      exact hm.symm
    · intro h m
      have hm := h (swap01 (perm24 k m))
      rw [hsideA, hsideB] at hm
      have h1 : swap01 (swap01 (perm24 k m)) = perm24 k m := by simp [swap01]
      have h2 : swap01 ((swap01 * (perm24 k)⁻¹ * swap01) (swap01 (perm24 k m))) = m := by
        simp [swap01]
      rw [h1, h2] at hm
      exact hm.symm
  by_cases h1 : ∀ m : Fin 4,
      (if dual31 m then (![b0, b1, i0, i1] : Fin 4 → Fin d) m else ![a0, a1, j0, j1] m) =
      (if dual31 (perm24 k m) then ![a0, a1, j0, j1] (perm24 k m) else ![b0, b1, i0, i1] (perm24 k m))
  · have h2 := hiff.mp h1
    simp only [h1, h2, ↓reduceIte]
  · have h2 := mt hiff.mpr h1
    simp only [h1, h2, ↓reduceIte]

/-- Contraction of `wbOp dual31 (perm24 k)` against `|Φ⁺_d⟩` on slots `0, 1`. -/
def contractGroup (k : Fin 24) : Fin 6 :=
  ![0, 1, 2, 3, 4, 5, 0, 1, 0, 1, 1, 0, 2, 3, 2, 3, 3, 2, 4, 5, 4, 5, 5, 4] k

def contractHasLoop (k : Fin 24) : Bool :=
  k == 6 || k == 7 || k == 12 || k == 13 || k == 18 || k == 19

def contractPred {d : ℕ} (a0 a1 i0 i1 j0 j1 : Fin d) (g : Fin 6) : Prop :=
  match g.1 with
  | 0 => a0 = a1 ∧ i0 = j0 ∧ i1 = j1
  | 1 => a0 = a1 ∧ i0 = j1 ∧ i1 = j0
  | 2 => a0 = j0 ∧ a1 = i0 ∧ i1 = j1
  | 3 => a0 = j0 ∧ a1 = i1 ∧ i0 = j1
  | 4 => a0 = j1 ∧ a1 = i0 ∧ i1 = j0
  | _ => a0 = j1 ∧ a1 = i1 ∧ i0 = j0

instance instDecidableContractPred {d : ℕ} (a0 a1 i0 i1 j0 j1 : Fin d) (g : Fin 6) :
    Decidable (contractPred a0 a1 i0 i1 j0 j1 g) := by
  unfold contractPred
  split <;> infer_instance

lemma wbOp_contract_maxEnt (d : ℕ) (k : Fin 24) (a0 a1 i0 i1 j0 j1 : Fin d) :
    (∑ x : Fin d, wbOp (d := d) dual31 (perm24 k) ![a0, a1, i0, i1] ![x, x, j0, j1]) =
      (if contractHasLoop k then (d : ℂ) else 1) *
      (if contractPred a0 a1 i0 i1 j0 j1 (contractGroup k) then 1 else 0) := by
  classical
  by_cases hp : contractPred a0 a1 i0 i1 j0 j1 (contractGroup k)
  · simp only [hp, ↓reduceIte, mul_one]
    fin_cases k <;>
    · dsimp [contractHasLoop, contractGroup, contractPred] at hp ⊢
      simp only [wbOp, Matrix.of_apply, forall_fin_four, dual31, perm24, mkPerm4,
        Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte] at hp ⊢
      first
      | (rcases hp with ⟨rfl, rfl, rfl⟩; simp; done)
      | (rcases hp with ⟨h1, h2, h3⟩
         try subst h1; try subst h2; try subst h3
         first
         | (rw [Finset.sum_eq_single a0] <;> simp_all [eq_comm])
         | (rw [Finset.sum_eq_single a1] <;> simp_all [eq_comm])
         | (rw [Finset.sum_eq_single i0] <;> simp_all [eq_comm])
         | (rw [Finset.sum_eq_single i1] <;> simp_all [eq_comm])
         | (rw [Finset.sum_eq_single j0] <;> simp_all [eq_comm])
         | (rw [Finset.sum_eq_single j1] <;> simp_all [eq_comm]))
  · simp only [hp, ↓reduceIte, mul_zero]
    fin_cases k <;>
    · dsimp [contractGroup, contractPred] at hp
      apply Finset.sum_eq_zero
      intro x _
      simp only [wbOp, Matrix.of_apply]
      refine if_neg fun h => hp ?_
      simp only [forall_fin_four, dual31, perm24, mkPerm4, Equiv.coe_fn_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Bool.false_eq_true, ↓reduceIte] at h
      simp_all

/-- Channel evaluation: `Φ_{J_L, J_M}(|Φ⁺_d⟩⟨Φ⁺_d|) = d(5d² + 7d - 6) · ρ(d, -6 / (5d + 7))`. -/
lemma choiApply_wbJL_wbJM_maxEnt (d : ℕ) (hd : 2 ≤ d) :
    choiApply (bipartiteChoi (wbJL d) (wbJM d)) (ketBra (maxEntVec d) (maxEntVec d)) =
      (((d : ℝ) * (5 * (d : ℝ) ^ 2 + 7 * (d : ℝ) - 6) : ℝ) : ℂ) •
        wernerState d (-6 / (5 * (d : ℝ) + 7)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hden1 : (5 * (d : ℝ) + 7) ≠ 0 := by positivity
  have hden2 : (d : ℝ) ^ 2 + (-6 / (5 * (d : ℝ) + 7)) * (d : ℝ) ≠ 0 := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have : 0 < (d : ℝ) ^ 2 + (-6 / (5 * (d : ℝ) + 7)) * (d : ℝ) := by
      have h1 : (5 * (d : ℝ) + 7) * ((d : ℝ) ^ 2 + (-6 / (5 * (d : ℝ) + 7)) * (d : ℝ)) =
          (d : ℝ) * (5 * (d : ℝ) ^ 2 + 7 * (d : ℝ) - 6) := by field_simp [hden1]; ring
      nlinarith
    exact this.ne'
  ext ⟨i0, i1⟩ ⟨j0, j1⟩
  simp only [choiApply, bipartiteChoi, wbJL, wbJM, ketBra, maxEntVec, swapMatrix, wernerState,
    Matrix.of_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply,
    Prod.mk.injEq, smul_eq_mul]
  -- Evaluate the double sum over `(a0, a1)` and `(b0, b1)` where `a0 = a1` and `b0 = b1`
  have hsum :
      ∑ a : Fin d × Fin d, ∑ b : Fin d × Fin d,
        (((5 : ℂ) * (if a.1 = b.1 ∧ i0 = j0 then 1 else 0) -
          (3 : ℂ) * (if a.1 = j0 ∧ i0 = b.1 then 1 else 0)) *
         ((if a.2 = b.2 ∧ i1 = j1 then 1 else 0) +
          (2 : ℂ) * ((if a.2 = i1 then 1 else 0) * star (if b.2 = j1 then 1 else 0)))) *
        ((if a.1 = a.2 then 1 else 0) * star (if b.1 = b.2 then 1 else 0)) =
      ((5 * (d : ℂ) + 7) * (if i0 = j0 ∧ i1 = j1 then 1 else 0) -
        (6 : ℂ) * (if i0 = j1 ∧ i1 = j0 then 1 else 0)) := by
    simp only [Fintype.sum_prod_type]
    have hcollapse :
        ∑ a0 : Fin d, ∑ a1 : Fin d, ∑ b0 : Fin d, ∑ b1 : Fin d,
          (((5 : ℂ) * (if a0 = b0 ∧ i0 = j0 then 1 else 0) -
            (3 : ℂ) * (if a0 = j0 ∧ i0 = b0 then 1 else 0)) *
           ((if a1 = b1 ∧ i1 = j1 then 1 else 0) +
            (2 : ℂ) * ((if a1 = i1 then 1 else 0) * star (if b1 = j1 then 1 else 0)))) *
          ((if a0 = a1 then 1 else 0) * star (if b0 = b1 then 1 else 0)) =
        ∑ a0 : Fin d, ∑ b0 : Fin d,
          ((5 : ℂ) * (if a0 = b0 ∧ i0 = j0 then 1 else 0) -
           (3 : ℂ) * (if a0 = j0 ∧ i0 = b0 then 1 else 0)) *
          ((if a0 = b0 ∧ i1 = j1 then 1 else 0) +
           (2 : ℂ) * ((if a0 = i1 then 1 else 0) * (if b0 = j1 then 1 else 0))) := by
      congr 1; ext a0
      rw [Finset.sum_eq_single a0]
      · congr 1; ext b0
        rw [Finset.sum_eq_single b0]
        · by_cases hb : b0 = j1 <;> simp [hb]
        · intro b1 _ hb1; simp [Ne.symm hb1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro b0 _
        apply Finset.sum_eq_zero; intro b1 _; simp [Ne.symm ha1]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hcollapse]
    have h4 :
        ∑ a0 : Fin d, ∑ b0 : Fin d,
          ((5 : ℂ) * (if a0 = b0 ∧ i0 = j0 then 1 else 0) -
           (3 : ℂ) * (if a0 = j0 ∧ i0 = b0 then 1 else 0)) *
          ((if a0 = b0 ∧ i1 = j1 then 1 else 0) +
           (2 : ℂ) * ((if a0 = i1 then 1 else 0) * (if b0 = j1 then 1 else 0))) =
        (5 : ℂ) * (∑ a0 : Fin d, ∑ b0 : Fin d,
          (if a0 = b0 ∧ i0 = j0 then (1 : ℂ) else 0) * (if a0 = b0 ∧ i1 = j1 then 1 else 0)) +
        (10 : ℂ) * (∑ a0 : Fin d, ∑ b0 : Fin d,
          (if a0 = b0 ∧ i0 = j0 then (1 : ℂ) else 0) * ((if a0 = i1 then 1 else 0) * (if b0 = j1 then 1 else 0))) -
        (3 : ℂ) * (∑ a0 : Fin d, ∑ b0 : Fin d,
          (if a0 = j0 ∧ i0 = b0 then (1 : ℂ) else 0) * (if a0 = b0 ∧ i1 = j1 then 1 else 0)) -
        (6 : ℂ) * (∑ a0 : Fin d, ∑ b0 : Fin d,
          (if a0 = j0 ∧ i0 = b0 then (1 : ℂ) else 0) * ((if a0 = i1 then 1 else 0) * (if b0 = j1 then 1 else 0))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      congr 1; ext a0; congr 1; ext b0; ring
    rw [h4]
    have s1 : ∑ a0 : Fin d, ∑ b0 : Fin d,
        (if a0 = b0 ∧ i0 = j0 then (1 : ℂ) else 0) * (if a0 = b0 ∧ i1 = j1 then 1 else 0) =
        (d : ℂ) * (if i0 = j0 ∧ i1 = j1 then 1 else 0) := by
      have hi : ∀ a0 : Fin d, ∑ b0 : Fin d,
          (if a0 = b0 ∧ i0 = j0 then (1 : ℂ) else 0) * (if a0 = b0 ∧ i1 = j1 then 1 else 0) =
          if i0 = j0 ∧ i1 = j1 then 1 else 0 := by
        intro a0
        rw [Finset.sum_eq_single a0]
        · by_cases h1 : i0 = j0 <;> by_cases h2 : i1 = j1 <;> simp [h1, h2]
        · intro b0 _ hb0; simp [Ne.symm hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hi]
      by_cases h1 : i0 = j0 ∧ i1 = j1 <;> simp [h1]
    have s2 : ∑ a0 : Fin d, ∑ b0 : Fin d,
        (if a0 = b0 ∧ i0 = j0 then (1 : ℂ) else 0) * ((if a0 = i1 then 1 else 0) * (if b0 = j1 then 1 else 0)) =
        if i0 = j0 ∧ i1 = j1 then 1 else 0 := by
      rw [Finset.sum_eq_single i1]
      · rw [Finset.sum_eq_single j1]
        · by_cases h1 : i0 = j0 <;> by_cases h2 : i1 = j1 <;> simp [h1, h2]
        · intro b0 _ hb0; simp [hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a0 _ ha0; apply Finset.sum_eq_zero; intro b0 _; simp [ha0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s3 : ∑ a0 : Fin d, ∑ b0 : Fin d,
        (if a0 = j0 ∧ i0 = b0 then (1 : ℂ) else 0) * (if a0 = b0 ∧ i1 = j1 then 1 else 0) =
        if i0 = j0 ∧ i1 = j1 then 1 else 0 := by
      rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single i0]
        · by_cases h1 : i0 = j0 <;> by_cases h2 : i1 = j1 <;> simp [h1, h2, eq_comm]
        · intro b0 _ hb0; simp [Ne.symm hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a0 _ ha0; apply Finset.sum_eq_zero; intro b0 _; simp [ha0]
      · intro h; exact absurd (Finset.mem_univ _) h
    have s4 : ∑ a0 : Fin d, ∑ b0 : Fin d,
        (if a0 = j0 ∧ i0 = b0 then (1 : ℂ) else 0) * ((if a0 = i1 then 1 else 0) * (if b0 = j1 then 1 else 0)) =
        if i0 = j1 ∧ i1 = j0 then 1 else 0 := by
      rw [Finset.sum_eq_single j0]
      · rw [Finset.sum_eq_single i0]
        · by_cases h1 : i0 = j1 <;> by_cases h2 : i1 = j0 <;> simp [h1, h2, eq_comm]
        · intro b0 _ hb0; simp [Ne.symm hb0]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a0 _ ha0; apply Finset.sum_eq_zero; intro b0 _; simp [ha0]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [s1, s2, s3, s4]; ring
  rw [hsum]
  have hscalar_R : ((d : ℝ) * (5 * (d : ℝ) ^ 2 + 7 * (d : ℝ) - 6)) *
      ((d : ℝ) ^ 2 + (-6 / (5 * (d : ℝ) + 7)) * (d : ℝ))⁻¹ = 5 * (d : ℝ) + 7 := by
    rw [mul_inv_eq_iff_eq_mul₀ hden2]
    field_simp [hden1]
    ring
  have hscalar :
      (((d : ℝ) * (5 * (d : ℝ) ^ 2 + 7 * (d : ℝ) - 6) : ℝ) : ℂ) *
        ((d : ℂ) ^ 2 + ((-6 / (5 * (d : ℝ) + 7) : ℝ) : ℂ) * (d : ℂ))⁻¹ =
      (5 * (d : ℂ) + 7) := by
    exact_mod_cast hscalar_R
  have hden1C : (5 * (d : ℂ) + 7) ≠ 0 := by exact_mod_cast hden1
  rw [← mul_assoc, hscalar]
  push_cast
  field_simp [hden1C]
  ring

end Entanglement
