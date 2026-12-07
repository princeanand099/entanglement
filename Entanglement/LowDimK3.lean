/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Base
import Entanglement.LowDimK3Plus
import Entanglement.LowDimK3Minus
import Entanglement.LowDimK3PT

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace LowDimK3

open SymPower

theorem proposition_6_1_d5 :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (E : SeparableOp 5 n),
        0 < (applySeparableOp E (tensorPower n (wernerState 5 (-(99 : ℝ) / 491)))).trace.re →
        ∀ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ →
          bellFidelity ψ
            (((applySeparableOp E (tensorPower n (wernerState 5 (-(99 : ℝ) / 491)))).trace)⁻¹ •
              applySeparableOp E (tensorPower n (wernerState 5 (-(99 : ℝ) / 491)))) ≤
            (1 + Real.sqrt 2) / 4 := by
  let l1 : ℚ := (1 / 12 : ℚ)
  let m1 : ℚ := (1 / 10 : ℚ)
  let JL := symJL 3 5 l1
  let JM := symJM 3 5 (by omega) m1
  let J := bipartiteChoi JL JM
  let Qmat : Matrix (Fin 8 → Fin 5) (Fin 8 → Fin 5) ℂ :=
    ∑ c : Fin 92, (((coeffPlus_d5 c - coeffMinus_d5 c) / 2 : ℚ) : ℂ) • T3 c
  let Q := Qmat.submatrix (eKFin 3 5) (eKFin 3 5)
  have hJ_eq : J.submatrix (eKFin 3 5).symm (eKFin 3 5).symm =
      ∑ c : Fin 92, (((coeffPlus_d5 c + coeffMinus_d5 c) / 2 : ℚ) : ℂ) • T3 c := by
    rw [bipartiteChoi_symJL_symJM_eq 3 5 (by omega) l1 m1]
    rcases T3_canonical_4 with ⟨hI, hS, hE, hSE, _⟩
    simp only [Nat.cast_ofNat]
    rw [hI, hS, hE, hSE]
    have hcoeff_J : ∀ c : Fin 92,
        (coeffPlus_d5 c + coeffMinus_d5 c) / 2 =
        (if c = ⟨91, by omega⟩ then ((3 + l1) / 4) * m1 else 0) +
        (if c = ⟨68, by omega⟩ then ((l1 - 1) / 4) * m1 else 0) +
        (if c = ⟨86, by omega⟩ then ((3 + l1) / 4) * ((1 - m1) / (5 + 3 - 1 : ℕ)) else 0) +
        (if c = ⟨66, by omega⟩ then ((l1 - 1) / 4) * ((1 - m1) / (5 + 3 - 1 : ℕ)) else 0) := by
      intro c
      let rhsNum : Fin 92 → ℤ := fun x =>
        (if x = ⟨91, by omega⟩ then (259 : ℤ) else 0) +
        (if x = ⟨68, by omega⟩ then (-77 : ℤ) else 0) +
        (if x = ⟨86, by omega⟩ then (333 : ℤ) else 0) +
        (if x = ⟨66, by omega⟩ then (-99 : ℤ) else 0)
      have hrhs :
          (if c = ⟨91, by omega⟩ then ((3 + l1) / 4) * m1 else 0) +
          (if c = ⟨68, by omega⟩ then ((l1 - 1) / 4) * m1 else 0) +
          (if c = ⟨86, by omega⟩ then ((3 + l1) / 4) * ((1 - m1) / (5 + 3 - 1 : ℕ)) else 0) +
          (if c = ⟨66, by omega⟩ then ((l1 - 1) / 4) * ((1 - m1) / (5 + 3 - 1 : ℕ)) else 0) =
          (rhsNum c : ℚ) / (3360 : ℚ) := by
        dsimp only [rhsNum, l1, m1]
        split_ifs <;> norm_num
      rw [hrhs]
      simp only [coeffPlus_d5, coeffMinus_d5]
      have hp : ((coeffPlus_d5_nd c).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (coeffPlus_d5_nd_pos c))
      have hm : ((coeffMinus_d5_nd c).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (coeffMinus_d5_nd_pos c))
      field_simp [hp, hm]
      have hint : ∀ x : Fin 92,
          ((coeffPlus_d5_nd x).1 * ((coeffMinus_d5_nd x).2 : ℤ) +
            (coeffMinus_d5_nd x).1 * ((coeffPlus_d5_nd x).2 : ℤ)) * (3360 : ℤ) =
          rhsNum x * (2 * (((coeffPlus_d5_nd x).2 : ℤ) * ((coeffMinus_d5_nd x).2 : ℤ))) := by
        decide
      have hx := congr_arg (fun z : ℤ => (z : ℚ)) (hint c)
      push_cast at hx ⊢
      linarith
    simp_rw [hcoeff_J]
    simp only [Rat.cast_add, add_smul, Finset.sum_add_distrib, apply_ite (fun q : ℚ => (q : ℂ)),
      Rat.cast_zero, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;> (congr 1; norm_num [l1, m1])
  have hJ_sub : J = (∑ c : Fin 92, (((coeffPlus_d5 c + coeffMinus_d5 c) / 2 : ℚ) : ℂ) • T3 c).submatrix
      (eKFin 3 5) (eKFin 3 5) := by
    rw [← hJ_eq]; ext i j; simp
  have hplus : (J + Q).PosSemidef := by
    have hsum_sub : J + Q = (∑ c : Fin 92, ((coeffPlus_d5 c : ℚ) : ℂ) • T3 c).submatrix (eKFin 3 5) (eKFin 3 5) := by
      rw [hJ_sub]; ext i j
      simp only [Q, Qmat, Matrix.add_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    rw [hsum_sub]
    exact (linComb_posSemidef_of_scaledIntSOS T3 adj3 (by decide) (1 / 1296) 1296 (by omega) (by norm_num) mulTable3
      T3_adj T3_mul commonDenPlus_d5 (by decide) sosPlus_d5 coeffPlus_d5_nd coeffPlus_d5_nd_pos coeffPlus_d5 (fun _ => rfl) hmatchPlus_d5).submatrix _
  have hminus : (J - Q).PosSemidef := by
    have hsub_sub : J - Q = (∑ c : Fin 92, ((coeffMinus_d5 c : ℚ) : ℂ) • T3 c).submatrix (eKFin 3 5) (eKFin 3 5) := by
      rw [hJ_sub]; ext i j
      simp only [Q, Qmat, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    rw [hsub_sub]
    exact (linComb_posSemidef_of_scaledIntSOS T3 adj3 (by decide) (1 / 1296) 1296 (by omega) (by norm_num) mulTable3
      T3_adj T3_mul commonDenMinus_d5 (by decide) sosMinus_d5 coeffMinus_d5_nd coeffMinus_d5_nd_pos coeffMinus_d5 (fun _ => rfl) hmatchMinus_d5).submatrix _
  have hpt : (partialTransposeIn Q).PosSemidef := by
    apply partialTransposeIn_posSemidef_of_conj
    have hpt_eq : (partialTransposeIn Q).submatrix (swapInEquiv 3 5) (swapInEquiv 3 5) =
        (∑ c : Fin 92, ((coeffPT_d5 c : ℚ) : ℂ) • T3 c).submatrix (eKFin 3 5) (eKFin 3 5) := by
      have hlin : (partialTransposeIn Q).submatrix (swapInEquiv 3 5) (swapInEquiv 3 5) =
          ∑ c : Fin 92, (((coeffPlus_d5 c - coeffMinus_d5 c) / 2 : ℚ) : ℂ) •
            ((T3 (ptSwap3 c)).submatrix (eKFin 3 5) (eKFin 3 5)) := by
        simp only [Q, Qmat]
        ext ⟨⟨a0, a1⟩, ⟨i0, i1⟩⟩ ⟨⟨b0, b1⟩, ⟨j0, j1⟩⟩
        simp only [Matrix.submatrix_apply, partialTransposeIn, Matrix.of_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, swapInEquiv, Equiv.coe_fn_mk]
        refine Finset.sum_congr rfl fun c _ => ?_
        congr 1
        have hc := congr_fun (congr_fun (T3_ptSwap c) ((a0, a1), (i0, i1))) ((b0, b1), (j0, j1))
        simpa [Matrix.submatrix_apply, partialTransposeIn, swapInEquiv] using hc
      have hsub_sum : ∀ (f : Fin 92 → Matrix (Fin 8 → Fin 5) (Fin 8 → Fin 5) ℂ),
          (∑ c : Fin 92, f c).submatrix (eKFin 3 5) (eKFin 3 5) =
          ∑ c : Fin 92, (f c).submatrix (eKFin 3 5) (eKFin 3 5) := fun f => by
        ext i j; simp [Matrix.sum_apply]
      rw [hlin, hsub_sum]
      have hpt_inv : ∀ c : Fin 92, ptSwap3 (ptSwap3 c) = c := by decide
      let ePT : Fin 92 ≃ Fin 92 := ⟨ptSwap3, ptSwap3, hpt_inv, hpt_inv⟩
      rw [Fintype.sum_equiv ePT _ (fun c : Fin 92 =>
        ((coeffPT_d5 c : ℚ) : ℂ) • (T3 c).submatrix (eKFin 3 5) (eKFin 3 5)) (fun c => by
          have hcm : (coeffPlus_d5 c - coeffMinus_d5 c) / 2 = coeffPT_d5 (ptSwap3 c) := by
            simp only [coeffPlus_d5, coeffMinus_d5, coeffPT_d5]
            have hp : ((coeffPlus_d5_nd c).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (coeffPlus_d5_nd_pos c))
            have hm : ((coeffMinus_d5_nd c).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (coeffMinus_d5_nd_pos c))
            have ht : ((coeffPT_d5_nd (ptSwap3 c)).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (coeffPT_d5_nd_pos (ptSwap3 c)))
            field_simp [hp, hm, ht]
            have hint : ∀ x : Fin 92,
                ((coeffPlus_d5_nd x).1 * ((coeffMinus_d5_nd x).2 : ℤ) -
                  (coeffMinus_d5_nd x).1 * ((coeffPlus_d5_nd x).2 : ℤ)) *
                  ((coeffPT_d5_nd (ptSwap3 x)).2 : ℤ) =
                (coeffPT_d5_nd (ptSwap3 x)).1 * (2 * (((coeffPlus_d5_nd x).2 : ℤ) * ((coeffMinus_d5_nd x).2 : ℤ))) := by
              decide
            have hx := congr_arg (fun z : ℤ => (z : ℚ)) (hint c)
            push_cast at hx ⊢
            linarith
          simp only [ePT, Equiv.coe_fn_mk, hcm])]
      refine Finset.sum_congr rfl fun c _ => by ext i j; rfl
    rw [hpt_eq]
    exact (linComb_posSemidef_of_scaledIntSOS T3 adj3 (by decide) (1 / 1296) 1296 (by omega) (by norm_num) mulTable3
      T3_adj T3_mul commonDenPT_d5 (by decide) sosPT_d5 coeffPT_d5_nd coeffPT_d5_nd_pos coeffPT_d5 (fun _ => rfl) hmatchPT_d5).submatrix _
  have haff : ∀ (a : Fin (5 ^ 3) × Fin (5 ^ 3)) (i j : Fin 5 × Fin 5),
      ∑ b : Fin (5 ^ 3) × Fin (5 ^ 3), (J (a, i) (b, j) - Q (a, i) (b, j)) * maxEntVec (5 ^ 3) b = 0 := by
    let M : Matrix (Fin 8 → Fin 5) (Fin 8 → Fin 5) ℂ :=
      ∑ c : Fin 92, ((coeffMinus_d5 c : ℚ) : ℂ) • T3 c
    have hJM_eq : J - Q = M.submatrix (eKFin 3 5) (eKFin 3 5) := by
      rw [hJ_sub]; ext i j
      simp only [M, Q, Qmat, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by push_cast; ring
    have hM_proj : M * symProj 3 5 = M := by
      simp only [M, Finset.sum_mul, Matrix.smul_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [T3, symOp, Matrix.smul_mul, Matrix.mul_assoc, symProj_sq]
    have hM_zero : M * symOp 3 5 1 (swap01Perm 3) = 0 := by
      rw [T3_canonical_4.2.2.2.2]
      simp only [M, Finset.sum_mul, Matrix.smul_mul, T3_mul]
      have hlin : ∀ (a : Fin 92),
          intLinComb T3 (mulTable3 a ⟨24, by omega⟩) =
          ∑ c : Fin 92,
            (((mulTable3 a ⟨24, by omega⟩).foldr
              (fun (p : Fin 92 × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0 : ℚ) : ℂ) •
              T3 c := by
        intro a
        induction (mulTable3 a ⟨24, by omega⟩) with
        | nil => simp [intLinComb]
        | cons p rest ih =>
          rcases p with ⟨c0, m0⟩
          simp only [intLinComb, List.foldr_cons] at ih ⊢
          rw [ih]
          have hs : ((m0 : ℤ) : ℂ) • T3 c0 =
              ∑ c : Fin 92, (if c0 = c then ((m0 : ℤ) : ℂ) else 0) • T3 c := by
            rw [Finset.sum_eq_single c0]; · simp
            · intro c _ hc; simp [Ne.symm hc]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hs, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          by_cases h : c0 = c
          · subst h; simp only [↓reduceIte, ← add_smul]; congr 1; push_cast; ring
          · simp [h]
      simp_rw [hlin, smul_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero; intro c _
      rw [← Finset.sum_smul]
      have hsc0 : ∑ a : Fin 92, ((coeffMinus_d5 a : ℚ) : ℂ) * ((1 / 1296 : ℚ) : ℂ) *
          (((mulTable3 a ⟨24, by omega⟩).foldr
            (fun (p : Fin 92 × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0 : ℚ) : ℂ) = 0 := by
        have hq := haff_check_d5 c
        have hqc := congr_arg (fun q : ℚ => ((1 / 1296 : ℚ) : ℂ) * (q : ℂ)) hq
        simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, mul_zero, Finset.mul_sum] at hqc
        rw [← hqc]; refine Finset.sum_congr rfl fun a _ => by ring
      rw [hsc0, zero_smul]
    have h := haff_of_mul_swap01Perm (k := 3) (d := 5) (by omega) M hM_proj hM_zero
    intro a i j
    have h1 := h a i j
    rw [← hJM_eq] at h1
    simpa [Matrix.sub_apply] using h1
  have hwp : wernerParam (5 : ℝ) (3 : ℝ) (l1 : ℝ) (m1 : ℝ) = -(99 : ℝ) / 491 := by
    simpa [l1, m1] using proposition_6_1_werner_params.1
  have hdenom : 0 < wernerDenom (5 : ℝ) (3 : ℝ) (l1 : ℝ) (m1 : ℝ) := by
    unfold wernerDenom; norm_num [l1, m1]
  have hα_gt : -(5 : ℝ) < wernerParam (5 : ℝ) (3 : ℝ) (l1 : ℝ) (m1 : ℝ) := by
    rw [hwp]; norm_num
  obtain ⟨c, hc_pos, hρ⟩ := choiApply_symJL_symJM_maxEnt 3 5 (by omega) (by omega) l1 m1 hdenom hα_gt
  simp only [Nat.cast_ofNat] at hρ
  rw [hwp] at hρ
  exact proposition_3_4_choi_sandwich JL JM
    (symJL_posSemidef 3 5 l1 (by norm_num [l1]))
    (symJM_posSemidef 3 5 (by omega) m1 (by norm_num [m1]) (by norm_num [m1]))
    Q hplus hminus hpt haff (wernerState 5 (-(99 : ℝ) / 491)) c hc_pos hρ

end LowDimK3

end Entanglement
