/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8CombFull

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

/-!
# Layer 4: Complete Soundness of `mulClosedFormVec` (`d = 4, k = 8`)

Connects `mulLoopR_models` (from `LowDimK8CombFull`) to `mulClosedFormCoeff` and
`T8_mul_eq_closedForm` (from `LowDimK8CombSound`), yielding:
- `mulClosedFormVec_models`: `Vec8.Models B40 (mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4) (mulClosedFormCoeff a b)`
- `T8_mul_of_vec8_eq`: lifts any kernel-checked `mulClosedFormVec = unpackToVec8` equality
  directly to the complex matrix multiplication identity for `T8 a * T8 b`.
-/

open scoped Matrix BigOperators

namespace Entanglement.LowDimK8

open Entanglement.SymPower Entanglement.SymPowerComb

/-! ### 1. Re-indexing the `(r, dp2, dp3, dq2, dq3, M0)` sum into `K ∈ validMatFinset` -/

/-- Assemble a `4 × 4` matrix `K` from `(r, dp0, dp2, dp3, dq0, dq2, dq3)` and `M0` (zero on row 1 & col 1). -/
private def assembleK (r dp0 dp2 dp3 dq0 dq2 dq3 : ℕ) (M0 : Fin 4 → Fin 4 → Fin 9) : Fin 4 → Fin 4 → Fin 9 :=
  fun i j =>
    match i.1, j.1 with
    | 1, 1 => ⟨r % 9, Nat.mod_lt _ (by omega)⟩
    | 1, 0 => ⟨dp0 % 9, Nat.mod_lt _ (by omega)⟩
    | 1, 2 => ⟨dp2 % 9, Nat.mod_lt _ (by omega)⟩
    | 1, 3 => ⟨dp3 % 9, Nat.mod_lt _ (by omega)⟩
    | 0, 1 => ⟨dq0 % 9, Nat.mod_lt _ (by omega)⟩
    | 2, 1 => ⟨dq2 % 9, Nat.mod_lt _ (by omega)⟩
    | 3, 1 => ⟨dq3 % 9, Nat.mod_lt _ (by omega)⟩
    | _, _ => M0 i j

/-- Extract the `3 × 3` submatrix `M0` of `K` by zeroing row 1 and column 1. -/
def stripRowCol1 (K : Fin 4 → Fin 4 → Fin 9) : Fin 4 → Fin 4 → Fin 9 :=
  fun i j => match i.1, j.1 with
    | 1, _ => ⟨0, by omega⟩
    | _, 1 => ⟨0, by omega⟩
    | _, _ => K i j

private lemma prod_fact_M0_eq (c0 c2 c3 r0 r2 r3 : ℕ)
    (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1) (hr2 : r2 ≤ 1) (hr3 : r3 ≤ 1)
    (M0 : Fin 4 → Fin 4 → Fin 9)
    (hM0 : isValidMat (vec4 c0 0 c2 c3) (vec4 r0 0 r2 r3) M0) :
    (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial) = (M0 0 0).1.factorial := by
  have hr := fun i => hM0.1 i
  have hc := fun j => hM0.2 j
  have hr1 := hr 1; have hr2' := hr 2; have hr3' := hr 3
  have hc1 := hc 1; have hc2' := hc 2; have hc3' := hc 3
  simp only [Fin.sum_univ_four, vec4] at hr1 hr2' hr3' hc1 hc2' hc3'
  have hf_le1 : ∀ n, n ≤ 1 → n.factorial = 1 := fun n hn => by interval_cases n <;> rfl
  rw [Fin.prod_univ_four]
  simp only [Fin.prod_univ_four]
  have e01 : (M0 0 1).1.factorial = 1 := hf_le1 _ (by omega)
  have e02 : (M0 0 2).1.factorial = 1 := hf_le1 _ (by omega)
  have e03 : (M0 0 3).1.factorial = 1 := hf_le1 _ (by omega)
  have e10 : (M0 1 0).1.factorial = 1 := hf_le1 _ (by omega)
  have e11 : (M0 1 1).1.factorial = 1 := hf_le1 _ (by omega)
  have e12 : (M0 1 2).1.factorial = 1 := hf_le1 _ (by omega)
  have e13 : (M0 1 3).1.factorial = 1 := hf_le1 _ (by omega)
  have e20 : (M0 2 0).1.factorial = 1 := hf_le1 _ (by omega)
  have e21 : (M0 2 1).1.factorial = 1 := hf_le1 _ (by omega)
  have e22 : (M0 2 2).1.factorial = 1 := hf_le1 _ (by omega)
  have e23 : (M0 2 3).1.factorial = 1 := hf_le1 _ (by omega)
  have e30 : (M0 3 0).1.factorial = 1 := hf_le1 _ (by omega)
  have e31 : (M0 3 1).1.factorial = 1 := hf_le1 _ (by omega)
  have e32 : (M0 3 2).1.factorial = 1 := hf_le1 _ (by omega)
  have e33 : (M0 3 3).1.factorial = 1 := hf_le1 _ (by omega)
  rw [e01, e02, e03, e10, e11, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  simp only [mul_one]

private lemma prod_fact_K_eq (i0_0 p i0_2 i0_3 o0_0 q o0_2 o0_3 : ℕ)
    (hi02 : i0_2 ≤ 1) (hi03 : i0_3 ≤ 1) (ho02 : o0_2 ≤ 1) (ho03 : o0_3 ≤ 1)
    (K : Fin 4 → Fin 4 → Fin 9)
    (hK : isValidMat (vec4 i0_0 p i0_2 i0_3) (vec4 o0_0 q o0_2 o0_3) K) :
    (∏ i : Fin 4, ∏ j : Fin 4, (K i j).1.factorial) =
    (K 1 1).1.factorial * (K 1 0).1.factorial * (K 0 1).1.factorial * (K 0 0).1.factorial := by
  have hr2' := hK.1 2; have hr3' := hK.1 3
  have hc2' := hK.2 2; have hc3' := hK.2 3
  simp only [Fin.sum_univ_four, vec4] at hr2' hr3' hc2' hc3'
  have hf_le1 : ∀ n, n ≤ 1 → n.factorial = 1 := fun n hn => by interval_cases n <;> rfl
  rw [Fin.prod_univ_four]
  simp only [Fin.prod_univ_four]
  have e02 : (K 0 2).1.factorial = 1 := hf_le1 _ (by omega)
  have e03 : (K 0 3).1.factorial = 1 := hf_le1 _ (by omega)
  have e12 : (K 1 2).1.factorial = 1 := hf_le1 _ (by omega)
  have e13 : (K 1 3).1.factorial = 1 := hf_le1 _ (by omega)
  have e20 : (K 2 0).1.factorial = 1 := hf_le1 _ (by omega)
  have e21 : (K 2 1).1.factorial = 1 := hf_le1 _ (by omega)
  have e22 : (K 2 2).1.factorial = 1 := hf_le1 _ (by omega)
  have e23 : (K 2 3).1.factorial = 1 := hf_le1 _ (by omega)
  have e30 : (K 3 0).1.factorial = 1 := hf_le1 _ (by omega)
  have e31 : (K 3 1).1.factorial = 1 := hf_le1 _ (by omega)
  have e32 : (K 3 2).1.factorial = 1 := hf_le1 _ (by omega)
  have e33 : (K 3 3).1.factorial = 1 := hf_le1 _ (by omega)
  rw [e02, e03, e12, e13, e20, e21, e22, e23, e30, e31, e32, e33]
  ring

/-- Abstract decomposition of a sum over `validMatFinset (vec4 i0_0 p i0_2 i0_3) (vec4 o0_0 q o0_2 o0_3)`
by `(r, dp2, dp3, dq2, dq3)` and the stripped `3 × 3` submatrix `M0`. -/
private lemma sum_validMatFinset_decomp
    (p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 : ℕ)
    (ho02 : o0_2 ≤ 1) (ho03 : o0_3 ≤ 1) (hi02 : i0_2 ≤ 1) (hi03 : i0_3 ≤ 1)
    (hsum_f0 : i0_0 + p + i0_2 + i0_3 = 8) (hsum_g0 : o0_0 + q + o0_2 + o0_3 = 8)
    (G : (Fin 4 → Fin 4 → Fin 9) → ℕ) :
    (∑ K ∈ validMatFinset (vec4 i0_0 p i0_2 i0_3) (vec4 o0_0 q o0_2 o0_3), G K) =
    ∑ r ∈ Finset.range (Nat.min p q + 1),
      ∑ dp2 : Fin 2, ∑ dp3 : Fin 2, ∑ dq2 : Fin 2, ∑ dq3 : Fin 2,
        if dp2.1 ≤ o0_2 ∧ dp3.1 ≤ o0_3 ∧ dp2.1 + dp3.1 ≤ p - r ∧ p - r - dp2.1 - dp3.1 ≤ o0_0 ∧
            dq2.1 ≤ i0_2 ∧ dq3.1 ≤ i0_3 ∧ dq2.1 + dq3.1 ≤ q - r ∧ q - r - dq2.1 - dq3.1 ≤ i0_0 then
          let dp0 := p - r - dp2.1 - dp3.1
          let dq0 := q - r - dq2.1 - dq3.1
          ∑ M0 ∈ validMatFinset (vec4 (i0_0 - dq0) 0 (i0_2 - dq2.1) (i0_3 - dq3.1))
              (vec4 (o0_0 - dp0) 0 (o0_2 - dp2.1) (o0_3 - dp3.1)),
            G (assembleK r dp0 dp2.1 dp3.1 dq0 dq2.1 dq3.1 M0)
        else 0 := by
  classical
  let cK := vec4 i0_0 p i0_2 i0_3
  let rK := vec4 o0_0 q o0_2 o0_3
  let toBit (n : ℕ) : Fin 2 := if n = 0 then 0 else 1
  have htoBit : ∀ (n : ℕ), n ≤ 1 → (toBit n).1 = n := fun n hn => by
    dsimp only [toBit]; interval_cases n <;> rfl
  let proj : (Fin 4 → Fin 4 → Fin 9) → ℕ × Fin 2 × Fin 2 × Fin 2 × Fin 2 := fun K =>
    ((K 1 1).1, toBit (K 1 2).1, toBit (K 1 3).1, toBit (K 2 1).1, toBit (K 3 1).1)
  let T : Finset (ℕ × Fin 2 × Fin 2 × Fin 2 × Fin 2) :=
    Finset.range (Nat.min p q + 1) ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ (Finset.univ ×ˢ Finset.univ)))
  have hmaps : ∀ K ∈ validMatFinset cK rK, proj K ∈ T := by
    intro K hK; rw [mem_validMatFinset] at hK
    have hr1 := hK.1 1; have hc1 := hK.2 1
    simp only [Fin.sum_univ_four, cK, rK, vec4] at hr1 hc1
    have hr_le : (K 1 1).1 ≤ Nat.min p q := Nat.le_min.mpr ⟨by omega, by omega⟩
    simp only [T, proj, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  simp only [T, Finset.sum_product]
  refine Finset.sum_congr rfl fun r hr_mem =>
    Finset.sum_congr rfl fun dp2 _ => Finset.sum_congr rfl fun dp3 _ =>
      Finset.sum_congr rfl fun dq2 _ => Finset.sum_congr rfl fun dq3 _ => ?_
  rw [Finset.mem_range] at hr_mem
  have hrp : r ≤ p := le_trans (by omega : r ≤ Nat.min p q) (Nat.min_le_left p q)
  have hrq : r ≤ q := le_trans (by omega : r ≤ Nat.min p q) (Nat.min_le_right p q)
  by_cases hcond : dp2.1 ≤ o0_2 ∧ dp3.1 ≤ o0_3 ∧ dp2.1 + dp3.1 ≤ p - r ∧ p - r - dp2.1 - dp3.1 ≤ o0_0 ∧
      dq2.1 ≤ i0_2 ∧ dq3.1 ≤ i0_3 ∧ dq2.1 + dq3.1 ≤ q - r ∧ q - r - dq2.1 - dq3.1 ≤ i0_0
  · simp only [if_pos hcond]
    rcases hcond with ⟨hdp2_le, hdp3_le, hdp_sum_le, hdp0_le, hdq2_le, hdq3_le, hdq_sum_le, hdq0_le⟩
    let dp0 := p - r - dp2.1 - dp3.1
    let dq0 := q - r - dq2.1 - dq3.1
    have hdp_add : dp0 + r + dp2.1 + dp3.1 = p := by
      dsimp only [dp0]; clear hdq2_le hdq3_le hdq_sum_le hdq0_le hdp0_le; omega
    have hdq_add : dq0 + r + dq2.1 + dq3.1 = q := by
      dsimp only [dq0]; clear hdp2_le hdp3_le hdp_sum_le hdp0_le hdq0_le; omega
    have hdp0_le' : dp0 ≤ o0_0 := hdp0_le
    have hdq0_le' : dq0 ≤ i0_0 := hdq0_le
    clear hdp_sum_le hdq_sum_le hdp0_le hdq0_le
    have get_rc : ∀ K, isValidMat cK rK K → proj K = (r, dp2, dp3, dq2, dq3) →
        (K 1 1).1 = r ∧ (K 1 2).1 = dp2.1 ∧ (K 1 3).1 = dp3.1 ∧ (K 2 1).1 = dq2.1 ∧ (K 3 1).1 = dq3.1 ∧
        (K 1 0).1 = dp0 ∧ (K 0 1).1 = dq0 := by
      intro K hKv hpr
      have h1 := hKv.1 1; have h2 := hKv.1 2; have h3 := hKv.1 3
      have c1 := hKv.2 1; have c2 := hKv.2 2; have c3 := hKv.2 3
      simp only [Fin.sum_univ_four, cK, rK, vec4] at h1 h2 h3 c1 c2 c3
      have er := congrArg Prod.fst hpr
      have e2 := congrArg (fun x => x.2.1.1) hpr
      have e3 := congrArg (fun x => x.2.2.1.1) hpr
      have f2 := congrArg (fun x => x.2.2.2.1.1) hpr
      have f3 := congrArg (fun x => x.2.2.2.2.1) hpr
      dsimp [proj] at er e2 e3 f2 f3
      rw [htoBit _ (by linarith)] at e2; rw [htoBit _ (by linarith)] at e3
      rw [htoBit _ (by linarith)] at f2; rw [htoBit _ (by linarith)] at f3
      have hp0 : (K 1 0).1 = dp0 := by
        dsimp only [dp0]
        have : (K 1 0).1 + dp3.1 + dp2.1 + r = p := by linarith
        exact Nat.eq_sub_of_add_eq (Nat.eq_sub_of_add_eq (Nat.eq_sub_of_add_eq this))
      have hq0 : (K 0 1).1 = dq0 := by
        dsimp only [dq0]
        have : (K 0 1).1 + dq3.1 + dq2.1 + r = q := by linarith
        exact Nat.eq_sub_of_add_eq (Nat.eq_sub_of_add_eq (Nat.eq_sub_of_add_eq this))
      exact ⟨er, e2, e3, f2, f3, hp0, hq0⟩
    refine Finset.sum_bij (fun K _ => stripRowCol1 K) (fun K hK => ?_) (fun K1 hK1 K2 hK2 heq => ?_)
      (fun M0 hM0 => ?_) (fun K hK => ?_)
    · simp only [Finset.mem_filter, mem_validMatFinset] at hK ⊢
      obtain ⟨r1, p21, p31, q21, q31, p01, q01⟩ := get_rc K hK.1 hK.2
      dsimp only [dp0, dq0] at p01 q01
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have h0 := hK.1.1 0; have h2 := hK.1.1 2; have h3 := hK.1.1 3
        simp only [Fin.sum_univ_four, cK, vec4] at h0 h2 h3
        fin_cases i
        · rw [Fin.sum_univ_four]; change (K 0 0).1 + 0 + (K 0 2).1 + (K 0 3).1 = i0_0 - dq0; exact Nat.eq_sub_of_add_eq (by linarith)
        · change 0 + 0 + 0 + 0 = 0; rfl
        · rw [Fin.sum_univ_four]; change (K 2 0).1 + 0 + (K 2 2).1 + (K 2 3).1 = i0_2 - dq2.1; exact Nat.eq_sub_of_add_eq (by linarith)
        · rw [Fin.sum_univ_four]; change (K 3 0).1 + 0 + (K 3 2).1 + (K 3 3).1 = i0_3 - dq3.1; exact Nat.eq_sub_of_add_eq (by linarith)
      · have c0 := hK.1.2 0; have c2 := hK.1.2 2; have c3 := hK.1.2 3
        simp only [Fin.sum_univ_four, rK, vec4] at c0 c2 c3
        fin_cases j
        · rw [Fin.sum_univ_four]; change (K 0 0).1 + 0 + (K 2 0).1 + (K 3 0).1 = o0_0 - dp0; exact Nat.eq_sub_of_add_eq (by linarith)
        · change 0 + 0 + 0 + 0 = 0; rfl
        · rw [Fin.sum_univ_four]; change (K 0 2).1 + 0 + (K 2 2).1 + (K 3 2).1 = o0_2 - dp2.1; exact Nat.eq_sub_of_add_eq (by linarith)
        · rw [Fin.sum_univ_four]; change (K 0 3).1 + 0 + (K 2 3).1 + (K 3 3).1 = o0_3 - dp3.1; exact Nat.eq_sub_of_add_eq (by linarith)
    · simp only [Finset.mem_filter, mem_validMatFinset] at hK1 hK2
      obtain ⟨r1, p21, p31, q21, q31, p01, q01⟩ := get_rc K1 hK1.1 hK1.2
      obtain ⟨r2, p22, p32, q22, q32, p02, q02⟩ := get_rc K2 hK2.1 hK2.2
      funext i j; apply Fin.ext
      have hstrip := fun a b => congr_arg Fin.val (congr_fun (congr_fun heq a) b)
      fin_cases i <;> fin_cases j
      · exact hstrip 0 0
      · exact q01.trans q02.symm
      · exact hstrip 0 2
      · exact hstrip 0 3
      · exact p01.trans p02.symm
      · exact r1.trans r2.symm
      · exact p21.trans p22.symm
      · exact p31.trans p32.symm
      · exact hstrip 2 0
      · exact q21.trans q22.symm
      · exact hstrip 2 2
      · exact hstrip 2 3
      · exact hstrip 3 0
      · exact q31.trans q32.symm
      · exact hstrip 3 2
      · exact hstrip 3 3
    · rw [mem_validMatFinset] at hM0
      let K := assembleK r dp0 dp2.1 dp3.1 dq0 dq2.1 dq3.1 M0
      have hM0_r1 : ∀ j : Fin 4, (M0 1 j).1 = 0 := fun j =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun k => (M0 1 k).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (hM0.1 1))
      have hM0_c1 : ∀ i : Fin 4, (M0 i 1).1 = 0 := fun i =>
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun k => (M0 k 1).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (hM0.2 1))
      refine ⟨K, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_validMatFinset]
        refine ⟨⟨fun i => ?_, fun j => ?_⟩, ?_⟩
        · have hmr : r % 9 = r := Nat.mod_eq_of_lt (by linarith)
          have hmp0 : dp0 % 9 = dp0 := Nat.mod_eq_of_lt (by linarith)
          have hmp2 : dp2.1 % 9 = dp2.1 := Nat.mod_eq_of_lt (by linarith)
          have hmp3 : dp3.1 % 9 = dp3.1 := Nat.mod_eq_of_lt (by linarith)
          have hmq0 : dq0 % 9 = dq0 := Nat.mod_eq_of_lt (by linarith)
          have hmq2 : dq2.1 % 9 = dq2.1 := Nat.mod_eq_of_lt (by linarith)
          have hmq3 : dq3.1 % 9 = dq3.1 := Nat.mod_eq_of_lt (by linarith)
          fin_cases i
          · rw [Fin.sum_univ_four]; change (M0 0 0).1 + dq0 % 9 + (M0 0 2).1 + (M0 0 3).1 = i0_0
            have h0 := hM0.1 0; have hc := hM0_c1 0; simp only [Fin.sum_univ_four, vec4] at h0
            have hsub : i0_0 - dq0 + dq0 = i0_0 := Nat.sub_add_cancel hdq0_le'; linarith
          · rw [Fin.sum_univ_four]; change dp0 % 9 + r % 9 + dp2.1 % 9 + dp3.1 % 9 = p; linarith
          · rw [Fin.sum_univ_four]; change (M0 2 0).1 + dq2.1 % 9 + (M0 2 2).1 + (M0 2 3).1 = i0_2
            have h2 := hM0.1 2; have hc := hM0_c1 2; simp only [Fin.sum_univ_four, vec4] at h2
            have hsub : i0_2 - dq2.1 + dq2.1 = i0_2 := Nat.sub_add_cancel hdq2_le; linarith
          · rw [Fin.sum_univ_four]; change (M0 3 0).1 + dq3.1 % 9 + (M0 3 2).1 + (M0 3 3).1 = i0_3
            have h3 := hM0.1 3; have hc := hM0_c1 3; simp only [Fin.sum_univ_four, vec4] at h3
            have hsub : i0_3 - dq3.1 + dq3.1 = i0_3 := Nat.sub_add_cancel hdq3_le; linarith
        · have hmr : r % 9 = r := Nat.mod_eq_of_lt (by linarith)
          have hmp0 : dp0 % 9 = dp0 := Nat.mod_eq_of_lt (by linarith)
          have hmp2 : dp2.1 % 9 = dp2.1 := Nat.mod_eq_of_lt (by linarith)
          have hmp3 : dp3.1 % 9 = dp3.1 := Nat.mod_eq_of_lt (by linarith)
          have hmq0 : dq0 % 9 = dq0 := Nat.mod_eq_of_lt (by linarith)
          have hmq2 : dq2.1 % 9 = dq2.1 := Nat.mod_eq_of_lt (by linarith)
          have hmq3 : dq3.1 % 9 = dq3.1 := Nat.mod_eq_of_lt (by linarith)
          fin_cases j
          · rw [Fin.sum_univ_four]; change (M0 0 0).1 + dp0 % 9 + (M0 2 0).1 + (M0 3 0).1 = o0_0
            have h0 := hM0.2 0; have hr := hM0_r1 0; simp only [Fin.sum_univ_four, vec4] at h0
            have hsub : o0_0 - dp0 + dp0 = o0_0 := Nat.sub_add_cancel hdp0_le'; linarith
          · rw [Fin.sum_univ_four]; change dq0 % 9 + r % 9 + dq2.1 % 9 + dq3.1 % 9 = q; linarith
          · rw [Fin.sum_univ_four]; change (M0 0 2).1 + dp2.1 % 9 + (M0 2 2).1 + (M0 3 2).1 = o0_2
            have h2 := hM0.2 2; have hr := hM0_r1 2; simp only [Fin.sum_univ_four, vec4] at h2
            have hsub : o0_2 - dp2.1 + dp2.1 = o0_2 := Nat.sub_add_cancel hdp2_le; linarith
          · rw [Fin.sum_univ_four]; change (M0 0 3).1 + dp3.1 % 9 + (M0 2 3).1 + (M0 3 3).1 = o0_3
            have h3 := hM0.2 3; have hr := hM0_r1 3; simp only [Fin.sum_univ_four, vec4] at h3
            have hsub : o0_3 - dp3.1 + dp3.1 = o0_3 := Nat.sub_add_cancel hdp3_le; linarith
        · refine Prod.ext (Nat.mod_eq_of_lt (by linarith)) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))))
          · change (toBit (dp2.1 % 9)).1 = dp2.1; rw [Nat.mod_eq_of_lt (by linarith)]; exact htoBit _ (by linarith)
          · change (toBit (dp3.1 % 9)).1 = dp3.1; rw [Nat.mod_eq_of_lt (by linarith)]; exact htoBit _ (by linarith)
          · change (toBit (dq2.1 % 9)).1 = dq2.1; rw [Nat.mod_eq_of_lt (by linarith)]; exact htoBit _ (by linarith)
          · change (toBit (dq3.1 % 9)).1 = dq3.1; rw [Nat.mod_eq_of_lt (by linarith)]; exact htoBit _ (by linarith)
      · funext i j; apply Fin.ext
        fin_cases i <;> fin_cases j <;> simp [stripRowCol1, K, assembleK, hM0_r1, hM0_c1]
    · simp only [Finset.mem_filter, mem_validMatFinset] at hK
      obtain ⟨r1, p21, p31, q21, q31, p01, q01⟩ := get_rc K hK.1 hK.2
      congr 1; funext i j; apply Fin.ext
      fin_cases i <;> fin_cases j
      · rfl
      · change (K 0 1).1 = dq0 % 9; rw [Nat.mod_eq_of_lt (by linarith)]; exact q01
      · rfl
      · rfl
      · change (K 1 0).1 = dp0 % 9; rw [Nat.mod_eq_of_lt (by linarith)]; exact p01
      · change (K 1 1).1 = r % 9; rw [Nat.mod_eq_of_lt (by linarith)]; exact r1
      · change (K 1 2).1 = dp2.1 % 9; rw [Nat.mod_eq_of_lt (by linarith)]; exact p21
      · change (K 1 3).1 = dp3.1 % 9; rw [Nat.mod_eq_of_lt (by linarith)]; exact p31
      · rfl
      · change (K 2 1).1 = dq2.1 % 9; rw [Nat.mod_eq_of_lt (by linarith)]; exact q21
      · rfl
      · rfl
      · rfl
      · change (K 3 1).1 = dq3.1 % 9; rw [Nat.mod_eq_of_lt (by linarith)]; exact q31
      · rfl
      · rfl
  · simp only [if_neg hcond]
    refine Finset.sum_eq_zero fun K hK => ?_
    simp only [Finset.mem_filter, mem_validMatFinset] at hK
    have h0 := hK.1.1 0; have h1 := hK.1.1 1; have h2 := hK.1.1 2; have h3 := hK.1.1 3
    have c0 := hK.1.2 0; have c1 := hK.1.2 1; have c2 := hK.1.2 2; have c3 := hK.1.2 3
    simp only [Fin.sum_univ_four, cK, rK, vec4] at h0 h1 h2 h3 c0 c1 c2 c3
    have er := congrArg Prod.fst hK.2
    have e2 := congrArg (fun x => x.2.1.1) hK.2
    have e3 := congrArg (fun x => x.2.2.1.1) hK.2
    have f2 := congrArg (fun x => x.2.2.2.1.1) hK.2
    have f3 := congrArg (fun x => x.2.2.2.2.1) hK.2
    dsimp [proj] at er e2 e3 f2 f3
    rw [htoBit _ (by linarith)] at e2; rw [htoBit _ (by linarith)] at e3
    rw [htoBit _ (by linarith)] at f2; rw [htoBit _ (by linarith)] at f3
    exfalso; apply hcond
    refine ⟨by linarith, by linarith, Nat.le_sub_of_add_le (by linarith), ?_, by linarith, by linarith, Nat.le_sub_of_add_le (by linarith), ?_⟩
    · apply Nat.sub_le_of_le_add; apply Nat.sub_le_of_le_add; apply Nat.sub_le_of_le_add; linarith
    · apply Nat.sub_le_of_le_add; apply Nat.sub_le_of_le_add; apply Nat.sub_le_of_le_add; linarith

/-- Re-indexes the `(r, dp2, dp3, dq2, dq3, M0)` sum produced by `mulLoopR_models`
directly into a sum over all valid `4 × 4` contingency matrices `K ∈ validMatFinset cK rK`. -/
theorem sum_r_dpq_eq_sum_K (f0 g0 : Fin 8 → Fin 4)
    (base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 : ℕ)
    (ho02 : o0_2 ≤ 1) (ho03 : o0_3 ≤ 1) (hi02 : i0_2 ≤ 1) (hi03 : i0_3 ≤ 1)
    (hf0 : ∀ i : Fin 4, Fintype.card { u : Fin 8 // f0 u = i } = vec4 i0_0 p i0_2 i0_3 i)
    (hg0 : ∀ j : Fin 4, Fintype.card { u : Fin 8 // g0 u = j } = vec4 o0_0 q o0_2 o0_3 j)
    (s : Fin 262) :
    (∑ r ∈ Finset.range (Nat.min p q + 1),
      mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
        o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 r s) =
    ∑ K ∈ validMatFinset (vec4 i0_0 p i0_2 i0_3) (vec4 o0_0 q o0_2 o0_3),
      matSum matIdx
        ((SymPowerComb.falling (d + k1 - 1) (e + (K 1 1).1) *
            Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat f0 g0 p0 j i = (K i j).1 }) *
          ((o1_0 + (K 1 0).1).factorial * o1_1.factorial * (i1_0 + (K 0 1).1).factorial * i1_1.factorial))
        (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
        (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
        (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1)) s := by
  have hsum_f0 : i0_0 + p + i0_2 + i0_3 = 8 := by
    have h := Fintype.card_sigma (α := fun i : Fin 4 => { u : Fin 8 // f0 u = i })
    have h2 : Fintype.card (Σ i : Fin 4, { u : Fin 8 // f0 u = i }) = 8 :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv f0)).trans (Fintype.card_fin 8)
    rw [h2] at h; simp only [hf0, Fin.sum_univ_four, vec4] at h; omega
  have hsum_g0 : o0_0 + q + o0_2 + o0_3 = 8 := by
    have h := Fintype.card_sigma (α := fun j : Fin 4 => { u : Fin 8 // g0 u = j })
    have h2 : Fintype.card (Σ j : Fin 4, { u : Fin 8 // g0 u = j }) = 8 :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv g0)).trans (Fintype.card_fin 8)
    rw [h2] at h; simp only [hg0, Fin.sum_univ_four, vec4] at h; omega
  symm
  rw [sum_validMatFinset_decomp p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 ho02 ho03 hi02 hi03 hsum_f0 hsum_g0]
  refine Finset.sum_congr rfl fun r hr_mem => ?_
  rw [Finset.mem_range] at hr_mem
  have hrp : r ≤ p := le_trans (by omega : r ≤ Nat.min p q) (Nat.min_le_left p q)
  have hrq : r ≤ q := le_trans (by omega : r ≤ Nat.min p q) (Nat.min_le_right p q)
  unfold mulLoopRStepSpec
  refine Finset.sum_congr rfl fun dp2 _ => Finset.sum_congr rfl fun dp3 _ =>
    Finset.sum_congr rfl fun dq2 _ => Finset.sum_congr rfl fun dq3 _ => ?_
  unfold dpqSpec
  by_cases hcond : dp2.1 ≤ o0_2 ∧ dp3.1 ≤ o0_3 ∧ dp2.1 + dp3.1 ≤ p - r ∧ p - r - dp2.1 - dp3.1 ≤ o0_0 ∧
      dq2.1 ≤ i0_2 ∧ dq3.1 ≤ i0_3 ∧ dq2.1 + dq3.1 ≤ q - r ∧ q - r - dq2.1 - dq3.1 ≤ i0_0
  · simp only [if_pos hcond]
    rcases hcond with ⟨hdp2_le, hdp3_le, hdp_sum_le, hdp0_le, hdq2_le, hdq3_le, hdq_sum_le, hdq0_le⟩
    unfold m0m1Sum
    let dp0 := p - r - dp2.1 - dp3.1
    let dq0 := q - r - dq2.1 - dq3.1
    have hdp_add : dp0 + r + dp2.1 + dp3.1 = p := by
      dsimp only [dp0]; clear hdq2_le hdq3_le hdq_sum_le hdq0_le hdp0_le; omega
    have hdq_add : dq0 + r + dq2.1 + dq3.1 = q := by
      dsimp only [dq0]; clear hdp2_le hdp3_le hdp_sum_le hdp0_le hdq0_le; omega
    have hdp0_le' : dp0 ≤ o0_0 := hdp0_le
    have hdq0_le' : dq0 ≤ i0_0 := hdq0_le
    clear hdp_sum_le hdq_sum_le hdp0_le hdq0_le
    refine Finset.sum_congr rfl fun M0 hM0 => ?_
    rw [mem_validMatFinset] at hM0
    let K := assembleK r dp0 dp2.1 dp3.1 dq0 dq2.1 dq3.1 M0
    have hM0_r1 : ∀ j : Fin 4, (M0 1 j).1 = 0 := fun j =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun k => (M0 1 k).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq (hM0.1 1))
    have hM0_c1 : ∀ i : Fin 4, (M0 i 1).1 = 0 := fun i =>
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun k => (M0 k 1).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq (hM0.2 1))
    have hK_valid : isValidMat (vec4 i0_0 p i0_2 i0_3) (vec4 o0_0 q o0_2 o0_3) K := by
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hmr : r % 9 = r := Nat.mod_eq_of_lt (by linarith)
        have hmp0 : dp0 % 9 = dp0 := Nat.mod_eq_of_lt (by linarith)
        have hmp2 : dp2.1 % 9 = dp2.1 := Nat.mod_eq_of_lt (by linarith)
        have hmp3 : dp3.1 % 9 = dp3.1 := Nat.mod_eq_of_lt (by linarith)
        have hmq0 : dq0 % 9 = dq0 := Nat.mod_eq_of_lt (by linarith)
        have hmq2 : dq2.1 % 9 = dq2.1 := Nat.mod_eq_of_lt (by linarith)
        have hmq3 : dq3.1 % 9 = dq3.1 := Nat.mod_eq_of_lt (by linarith)
        fin_cases i
        · rw [Fin.sum_univ_four]; change (M0 0 0).1 + dq0 % 9 + (M0 0 2).1 + (M0 0 3).1 = i0_0
          have h0 := hM0.1 0; have hc := hM0_c1 0; simp only [Fin.sum_univ_four, vec4] at h0
          have hsub : i0_0 - dq0 + dq0 = i0_0 := Nat.sub_add_cancel hdq0_le'; linarith
        · rw [Fin.sum_univ_four]; change dp0 % 9 + r % 9 + dp2.1 % 9 + dp3.1 % 9 = p; linarith
        · rw [Fin.sum_univ_four]; change (M0 2 0).1 + dq2.1 % 9 + (M0 2 2).1 + (M0 2 3).1 = i0_2
          have h2 := hM0.1 2; have hc := hM0_c1 2; simp only [Fin.sum_univ_four, vec4] at h2
          have hsub : i0_2 - dq2.1 + dq2.1 = i0_2 := Nat.sub_add_cancel hdq2_le; linarith
        · rw [Fin.sum_univ_four]; change (M0 3 0).1 + dq3.1 % 9 + (M0 3 2).1 + (M0 3 3).1 = i0_3
          have h3 := hM0.1 3; have hc := hM0_c1 3; simp only [Fin.sum_univ_four, vec4] at h3
          have hsub : i0_3 - dq3.1 + dq3.1 = i0_3 := Nat.sub_add_cancel hdq3_le; linarith
      · have hmr : r % 9 = r := Nat.mod_eq_of_lt (by linarith)
        have hmp0 : dp0 % 9 = dp0 := Nat.mod_eq_of_lt (by linarith)
        have hmp2 : dp2.1 % 9 = dp2.1 := Nat.mod_eq_of_lt (by linarith)
        have hmp3 : dp3.1 % 9 = dp3.1 := Nat.mod_eq_of_lt (by linarith)
        have hmq0 : dq0 % 9 = dq0 := Nat.mod_eq_of_lt (by linarith)
        have hmq2 : dq2.1 % 9 = dq2.1 := Nat.mod_eq_of_lt (by linarith)
        have hmq3 : dq3.1 % 9 = dq3.1 := Nat.mod_eq_of_lt (by linarith)
        fin_cases j
        · rw [Fin.sum_univ_four]; change (M0 0 0).1 + dp0 % 9 + (M0 2 0).1 + (M0 3 0).1 = o0_0
          have h0 := hM0.2 0; have hr := hM0_r1 0; simp only [Fin.sum_univ_four, vec4] at h0
          have hsub : o0_0 - dp0 + dp0 = o0_0 := Nat.sub_add_cancel hdp0_le'; linarith
        · rw [Fin.sum_univ_four]; change dq0 % 9 + r % 9 + dq2.1 % 9 + dq3.1 % 9 = q; linarith
        · rw [Fin.sum_univ_four]; change (M0 0 2).1 + dp2.1 % 9 + (M0 2 2).1 + (M0 3 2).1 = o0_2
          have h2 := hM0.2 2; have hr := hM0_r1 2; simp only [Fin.sum_univ_four, vec4] at h2
          have hsub : o0_2 - dp2.1 + dp2.1 = o0_2 := Nat.sub_add_cancel hdp2_le; linarith
        · rw [Fin.sum_univ_four]; change (M0 0 3).1 + dp3.1 % 9 + (M0 2 3).1 + (M0 3 3).1 = o0_3
          have h3 := hM0.2 3; have hr := hM0_r1 3; simp only [Fin.sum_univ_four, vec4] at h3
          have hsub : o0_3 - dp3.1 + dp3.1 = o0_3 := Nat.sub_add_cancel hdp3_le; linarith
    have hstrip_eq : stripRowCol1 K = M0 := by
      funext i j; apply Fin.ext
      fin_cases i <;> fin_cases j <;> simp [stripRowCol1, K, assembleK, hM0_r1, hM0_c1]
    have hprodM0 := prod_fact_M0_eq (i0_0 - dq0) (i0_2 - dq2.1) (i0_3 - dq3.1) (o0_0 - dp0) (o0_2 - dp2.1) (o0_3 - dp3.1)
      (by omega) (by omega) (by omega) (by omega) M0 hM0
    have hK00_le : (M0 0 0).1 ≤ o0_0 - dp0 := by
      have hc0 := hM0.2 0; simp only [Fin.sum_univ_four, vec4] at hc0; omega
    have hcardK := card_equiv_cmat_eq f0 g0 (fun i j => (K i j).1)
      (fun i => (hK_valid.1 i).trans (hf0 i).symm) (fun j => (hK_valid.2 j).trans (hg0 j).symm)
    simp only [hf0, hg0] at hcardK
    rw [prod_fact_K_eq i0_0 p i0_2 i0_3 o0_0 q o0_2 o0_3 hi02 hi03 ho02 ho03 K hK_valid] at hcardK
    have hprod_rhs : (∏ j : Fin 4, (vec4 o0_0 q o0_2 o0_3 j).factorial) * (∏ i : Fin 4, (vec4 i0_0 p i0_2 i0_3 i).factorial) =
        o0_0.factorial * q.factorial * i0_0.factorial * p.factorial := by
      have hf_le1 : ∀ n, n ≤ 1 → n.factorial = 1 := fun n hn => by interval_cases n <;> rfl
      simp only [Fin.prod_univ_four, vec4, hf_le1 o0_2 ho02, hf_le1 o0_3 ho03, hf_le1 i0_2 hi02, hf_le1 i0_3 hi03, mul_one]
      ring
    rw [hprod_rhs] at hcardK
    have hKr : (K 1 1).1 = r := Nat.mod_eq_of_lt (by linarith)
    have hKdp0 : (K 1 0).1 = dp0 := Nat.mod_eq_of_lt (by linarith)
    have hKdp2 : (K 1 2).1 = dp2.1 := Nat.mod_eq_of_lt (by linarith)
    have hKdp3 : (K 1 3).1 = dp3.1 := Nat.mod_eq_of_lt (by linarith)
    have hKdq0 : (K 0 1).1 = dq0 := Nat.mod_eq_of_lt (by linarith)
    have hKdq2 : (K 2 1).1 = dq2.1 := Nat.mod_eq_of_lt (by linarith)
    have hKdq3 : (K 3 1).1 = dq3.1 := Nat.mod_eq_of_lt (by linarith)
    have hK00 : (K 0 0).1 = (M0 0 0).1 := rfl
    rw [hKr, hKdp0, hKdq0, hK00] at hcardK
    have hw := weight_K_eq p q r o0_0 i0_0 dp0 dq0 (M0 0 0).1
      (SymPowerComb.falling (d + k1 - 1) (e + r))
      (Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat f0 g0 p0 j i = (K i j).1 })
      hrp hrq hdp0_le' hdq0_le' hK00_le hcardK
    have harg1 : (SymPowerComb.falling (d + k1 - 1) (e + (K 1 1).1) *
          Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat f0 g0 p0 j i = (K i j).1 }) *
        ((o1_0 + (K 1 0).1).factorial * o1_1.factorial * (i1_0 + (K 0 1).1).factorial * i1_1.factorial) =
      (p.choose r * q.choose r * r.factorial * SymPowerComb.falling (d + k1 - 1) (e + r) *
        ((p - r).factorial * o0_0.choose dp0) * ((q - r).factorial * i0_0.choose dq0) *
        ((o0_0 - dp0).factorial * (i0_0 - dq0).factorial / (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial))) *
      ((o1_0 + dp0).factorial * o1_1.factorial * (i1_0 + dq0).factorial * i1_1.factorial) := by
      rw [hprodM0, hKr, hKdp0, hKdq0, hw]
    have hpm : base + packMat4Fun (fun i j => (stripRowCol1 K i j).1) =
        base + packMat4Fun (fun i j => (M0 i j).1) := by rw [hstrip_eq]
    have hc_eq : vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) =
        vec4 (i1_0 + dq0) i1_1 (i1_2 + dq2.1) (i1_3 + dq3.1) := by rw [hKdq0, hKdq2, hKdq3]
    have hr_eq : vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) =
        vec4 (o1_0 + dp0) o1_1 (o1_2 + dp2.1) (o1_3 + dp3.1) := by rw [hKdp0, hKdp2, hKdp3]
    exact congrArg (fun f => f s) (congr (congr (congr (congrArg (matSum matIdx) harg1) hpm) hc_eq) hr_eq)
  · simp only [if_neg hcond]

end Entanglement.LowDimK8
