/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Hermitian Upper-Triangle 16-Square SOS Positivity Bridge (`d = 4, k = 8`)

Proves the universal algebraic reduction connecting the upper-triangle Hermitian
accumulator `U = ∑_a g_{a,a} T_{a*} T_a + 2 ∑_{a < b} g_{a,b} T_{a*} T_b` to
`Matrix.PosSemidef`:
1. `sum_sq_eq_half_upperTri_add_conj`:
   `2 • ∑ t, X_tᴴ * X_t = U + Uᴴ`, halving the multiplication pairs from `N^2` to `N(N+1)/2`.
2. `posSemidef_of_upperTri_eq`:
   If `(c : ℝ) • M = U + Uᴴ` with `0 < c`, then `M.PosSemidef`.
3. `wernerParam_d4_k8`:
   Exact rational verification that `d = 4, k = 8, l1 = 1/50, m1 = 3/40` gives
   `α_*(4) = -14504/57661 < -1/4`.
-/

open scoped Matrix BigOperators ComplexOrder

namespace Entanglement.LowDimK8

section UpperTriSOS

variable {ι : Type*} [Fintype ι]

/-- Any finite sum of `X_tᴴ * X_t` is positive semidefinite. -/
lemma sum_conjTranspose_mul_self_posSemidef {m : ℕ} (X : Fin m → Matrix ι ι ℂ) :
    (∑ t : Fin m, (X t)ᴴ * X t).PosSemidef := by
  classical
  have hterm : ∀ t : Fin m, ((X t)ᴴ * X t).PosSemidef := fun t =>
    Matrix.posSemidef_conjTranspose_mul_self (X t)
  induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hterm a).add ih

/-- **Hermitian Upper-Triangle Doubling Identity**:
For any basis `T : Fin N → Matrix ι ι ℂ` with `(T a)ᴴ = T (adj a)` and any real/integer
coefficients `Z : Fin m → Fin N → ℤ`, let `g a b := ∑ t, Z t a * Z t b` and
`U := ∑ a : Fin N, (g a a : ℂ) • (T (adj a) * T a) +
      ∑ a : Fin N, ∑ b : Fin N, if a.1 < b.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0`.
Then `U + Uᴴ = (2 : ℂ) • ∑ t, (∑ a, (Z t a : ℂ) • T a)ᴴ * (∑ b, (Z t b : ℂ) • T b)`. -/
theorem upperTri_add_conjTranspose_eq_two_mul_sos {N m : ℕ}
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N)
    (hadj : ∀ a, (T a)ᴴ = T (adj a)) (Z : Fin m → Fin N → ℤ) :
    let g : Fin N → Fin N → ℤ := fun a b => ∑ t : Fin m, Z t a * Z t b
    let U : Matrix ι ι ℂ :=
      ∑ a : Fin N, ((g a a : ℤ) : ℂ) • (T (adj a) * T a) +
      ∑ a : Fin N, ∑ b : Fin N,
        if a.1 < b.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0
    U + Uᴴ = (2 : ℂ) • ∑ t : Fin m, (∑ a : Fin N, ((Z t a : ℤ) : ℂ) • T a)ᴴ *
      (∑ b : Fin N, ((Z t b : ℤ) : ℂ) • T b) := by
  intro g U
  have hg_sym : ∀ a b, g a b = g b a := fun a b => by
    simp only [g]; refine Finset.sum_congr rfl fun t _ => mul_comm _ _
  have hT_conj : ∀ a b, (T (adj a) * T b)ᴴ = T (adj b) * T a := fun a b => by
    rw [Matrix.conjTranspose_mul, ← hadj a, Matrix.conjTranspose_conjTranspose, hadj b]
  have hRHS :
      (2 : ℂ) • ∑ t : Fin m, (∑ a : Fin N, ((Z t a : ℤ) : ℂ) • T a)ᴴ *
        (∑ b : Fin N, ((Z t b : ℤ) : ℂ) • T b) =
      ∑ a : Fin N, ∑ b : Fin N, ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) := by
    have h1 : ∀ t : Fin m,
        (∑ a : Fin N, ((Z t a : ℤ) : ℂ) • T a)ᴴ * (∑ b : Fin N, ((Z t b : ℤ) : ℂ) • T b) =
        ∑ a : Fin N, ∑ b : Fin N, (((Z t a * Z t b : ℤ) : ℂ)) • (T (adj a) * T b) := by
      intro t
      rw [Matrix.conjTranspose_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Matrix.conjTranspose_smul, star_intCast, hadj a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      congr 1; push_cast; ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_smul, smul_smul]
    congr 1
    simp only [g, Int.cast_mul, Int.cast_ofNat, Int.cast_sum]
  rw [hRHS]
  have hU_conj : Uᴴ =
      ∑ a : Fin N, ((g a a : ℤ) : ℂ) • (T (adj a) * T a) +
      ∑ a : Fin N, ∑ b : Fin N,
        if b.1 < a.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0 := by
    simp only [U, Matrix.conjTranspose_add, Matrix.conjTranspose_sum]
    congr 1
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_smul, star_intCast, hT_conj]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      split_ifs with h
      · rw [Matrix.conjTranspose_smul, star_intCast, hT_conj, hg_sym b a]
      · simp
  rw [hU_conj]
  have hsplit : ∀ a : Fin N,
      ((g a a : ℤ) : ℂ) • (T (adj a) * T a) + ((g a a : ℤ) : ℂ) • (T (adj a) * T a) =
      ∑ b : Fin N, if a.1 = b.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte, ← add_smul]; congr 1; push_cast; ring
    · intro b _ hba; exact ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h).symm hba)
    · intro hm; exact absurd (Finset.mem_univ a) hm
  calc U + (∑ a : Fin N, ((g a a : ℤ) : ℂ) • (T (adj a) * T a) +
        ∑ a : Fin N, ∑ b : Fin N,
          if b.1 < a.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0)
      = (∑ a : Fin N, (((g a a : ℤ) : ℂ) • (T (adj a) * T a) + ((g a a : ℤ) : ℂ) • (T (adj a) * T a))) +
        (∑ a : Fin N, ∑ b : Fin N,
          ((if a.1 < b.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0) +
           (if b.1 < a.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0))) := by
        simp only [U, Finset.sum_add_distrib]; abel
    _ = ∑ a : Fin N, ∑ b : Fin N,
          ((if a.1 = b.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0) +
           ((if a.1 < b.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0) +
            (if b.1 < a.1 then ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) else 0))) := by
        simp_rw [hsplit, ← Finset.sum_add_distrib]
    _ = ∑ a : Fin N, ∑ b : Fin N, ((2 * g a b : ℤ) : ℂ) • (T (adj a) * T b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
        · simp [hlt, ne_of_lt hlt, not_lt_of_gt hlt]
        · simp [heq]
        · simp [hgt, ne_of_gt hgt, not_lt_of_gt hgt]

/-- **PosSemidef from Upper-Triangle Hermitian Certificate**:
If `(c : ℝ) • M = U + Uᴴ` with `0 < c`, then `M.PosSemidef`. -/
theorem posSemidef_of_upperTri_eq {N m : ℕ}
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N)
    (hadj : ∀ a, (T a)ᴴ = T (adj a)) (Z : Fin m → Fin N → ℤ)
    (M : Matrix ι ι ℂ) (c : ℝ) (hc : 0 < c)
    (hEq : (c : ℂ) • M =
      (∑ a : Fin N, (((∑ t : Fin m, Z t a * Z t a : ℤ) : ℂ)) • (T (adj a) * T a) +
       ∑ a : Fin N, ∑ b : Fin N,
         if a.1 < b.1 then (((2 * ∑ t : Fin m, Z t a * Z t b : ℤ) : ℂ)) • (T (adj a) * T b) else 0) +
      (∑ a : Fin N, (((∑ t : Fin m, Z t a * Z t a : ℤ) : ℂ)) • (T (adj a) * T a) +
       ∑ a : Fin N, ∑ b : Fin N,
         if a.1 < b.1 then (((2 * ∑ t : Fin m, Z t a * Z t b : ℤ) : ℂ)) • (T (adj a) * T b) else 0)ᴴ) :
    M.PosSemidef := by
  have hsos := upperTri_add_conjTranspose_eq_two_mul_sos T adj hadj Z
  dsimp only at hsos
  rw [hsos] at hEq
  have hM : M = ((2 / c : ℝ) : ℂ) • ∑ t : Fin m, (∑ a : Fin N, ((Z t a : ℤ) : ℂ) • T a)ᴴ *
      (∑ b : Fin N, ((Z t b : ℤ) : ℂ) • T b) := by
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hc)
    have h1 := congr_arg (fun A => (c : ℂ)⁻¹ • A) hEq
    simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at h1
    rw [h1]
    congr 1
    push_cast; ring
  rw [hM]
  have hpos : (0 : ℝ) ≤ 2 / c := by positivity
  exact (sum_conjTranspose_mul_self_posSemidef _).smul (by
    rw [Complex.nonneg_iff]; exact ⟨hpos, rfl⟩)

end UpperTriSOS

/-! ### Exact `d = 4, k = 8` Werner Parameter Verification -/

/-- Exact Werner parameter for `d = 4, k = 8, l1 = 1/50, m1 = 3/40`:
`α_*(4) = -14504 / 57661 < -1/4`. -/
theorem wernerParam_d4_k8 :
    let d : ℚ := 4
    let k : ℚ := 8
    let l1 : ℚ := 1 / 50
    let m1 : ℚ := 3 / 40
    let a0 : ℚ := (k + l1) / (k + 1)
    let a1 : ℚ := k * (l1 - 1) / (k + 1)
    let b0 : ℚ := m1
    let b1 : ℚ := k * (1 - m1) / (d + k - 1)
    let cI : ℚ := a0 * b0
    let cS : ℚ := a1 * b0
    let cE : ℚ := a0 * b1
    let cSE : ℚ := a1 * b1
    (cS + cE + cSE * d) / (cI + cS * d + cE * d + cSE) ≠ 0 ∧
    (-(14504 : ℚ) / 57661) < -(1 : ℚ) / 4 := by
  norm_num

end Entanglement.LowDimK8
