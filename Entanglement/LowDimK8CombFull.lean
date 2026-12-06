/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8CombSound

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

/-!
# Complete Soundness of `mulClosedFormVec` (`d = 4, k = 8`)

Completes Layers 2–4 of the combinatorial multiplication soundness proof on top of
`Entanglement.LowDimK8CombSound`:
- Layer 2: `accM0M1_models` (3×3 `M₀` contingency-matrix accumulation).
- Layer 3: `mulOneDPQ_models` & `mulLoopR_models` (`p0 : Perm (Fin 8)` contingency-matrix decomposition).
- Layer 4: `mulClosedFormVec_models` & `T8_mul_of_vec8_eq`.
-/

open scoped Matrix BigOperators

namespace Entanglement.LowDimK8

open Entanglement.SymPower Entanglement.SymPowerComb

/-! ### 1. Layer 2: `accM0M1` Soundness -/

/-- General weighted sum over `M0 ∈ validMatFinset cM0 rM0` feeding into `matSum` for `M₁`. -/
noncomputable def m0m1Sum (wPref pmBase : ℕ) (cM0 rM0 cM1 rM1 : Fin 4 → ℕ) (s : Fin 262) : ℕ :=
  ∑ M0 ∈ validMatFinset cM0 rM0,
    matSum matIdx
      ((wPref * ((rM0 0).factorial * (cM0 0).factorial / (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial))) *
        ((rM1 0).factorial * (rM1 1).factorial * (cM1 0).factorial * (cM1 1).factorial))
      (pmBase + packMat4Fun (fun i j => (M0 i j).1)) cM1 rM1 s

/-- Generalized column-splitting lemma for any sum over `validMatFinset c r` when `r j0 = 1`. -/
private lemma sum_validMatFinset_split_col (c r : Fin 4 → ℕ) (j0 : Fin 4) (hrj0 : r j0 = 1)
    (G : (Fin 4 → Fin 4 → Fin 9) → ℕ) :
    ∑ M ∈ validMatFinset c r, G M =
    ∑ i0 : Fin 4,
      if 0 < c i0 then
        ∑ M' ∈ validMatFinset (Function.update c i0 (c i0 - 1)) (Function.update r j0 0),
          G (fun i j => if i = i0 ∧ j = j0 then ⟨1, by omega⟩ else M' i j)
      else 0 := by
  classical
  have huniq : ∀ M : Fin 4 → Fin 4 → Fin 9, isValidMat c r M → ∃! i0 : Fin 4, (M i0 j0).1 = 1 := by
    intro M ⟨_, hcol⟩
    have hsum : ∑ i : Fin 4, (M i j0).1 = 1 := (hcol j0).trans hrj0
    have hex : ∃ i0 : Fin 4, (M i0 j0).1 ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum
    obtain ⟨i0, hi0⟩ := hex
    have hle := Finset.single_le_sum (f := fun i : Fin 4 => (M i j0).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    have heq1 : (M i0 j0).1 = 1 := by omega
    refine ⟨i0, heq1, fun i hi => ?_⟩
    by_contra hne
    have h2 := Finset.add_le_sum (f := fun k : Fin 4 => (M k j0).1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i) (Finset.mem_univ i0) hne
    omega
  let rowOf : (Fin 4 → Fin 4 → Fin 9) → Fin 4 := fun M =>
    if (M 0 j0).1 = 1 then 0 else if (M 1 j0).1 = 1 then 1 else if (M 2 j0).1 = 1 then 2 else 3
  have hrowOf : ∀ M, isValidMat c r M → (M (rowOf M) j0).1 = 1 := by
    intro M hM
    obtain ⟨i0, hi0, huniq'⟩ := huniq M hM
    have hrow_eq : rowOf M = i0 := by
      unfold rowOf
      by_cases h0 : (M 0 j0).1 = 1
      · simp only [h0, ↓reduceIte]; exact huniq' 0 h0
      · by_cases h1 : (M 1 j0).1 = 1
        · simp only [h0, h1, ↓reduceIte]; exact huniq' 1 h1
        · by_cases h2 : (M 2 j0).1 = 1
          · simp only [h0, h1, h2, ↓reduceIte]; exact huniq' 2 h2
          · simp only [h0, h1, h2, ↓reduceIte]
            have h3 : i0 = 3 := by
              fin_cases i0
              · exact absurd hi0 h0
              · exact absurd hi0 h1
              · exact absurd hi0 h2
              · rfl
            exact h3.symm
    rw [hrow_eq]; exact hi0
  rw [← Finset.sum_fiberwise_of_maps_to (g := rowOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun i0 _ => ?_
  by_cases hci0 : 0 < c i0
  · simp only [hci0, ↓reduceIte]
    refine Finset.sum_bij
      (fun M _ => fun i j => if i = i0 ∧ j = j0 then ⟨0, by omega⟩ else M i j)
      (fun M hM => ?_)
      (fun M₁ hM₁ M₂ hM₂ heq => ?_)
      (fun M' hM' => ?_)
      (fun M hM => ?_)
    · simp only [Finset.mem_filter, mem_validMatFinset] at hM ⊢
      obtain ⟨hMval, hrowEq⟩ := hM
      have h1 : (M i0 j0).1 = 1 := by rw [← hrowEq]; exact hrowOf M hMval
      have hzero : ∀ i : Fin 4, i ≠ i0 → (M i j0).1 = 0 := by
        intro i hi
        have hsum : ∑ k : Fin 4, (M k j0).1 = 1 := (hMval.2 j0).trans hrj0
        have hle := Finset.add_le_sum (f := fun k : Fin 4 => (M k j0).1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i) (Finset.mem_univ i0) hi
        omega
      refine ⟨fun i => ?_, fun j => ?_⟩
      · by_cases hi : i = i0
        · subst i
          simp only [Function.update_self]
          have hsum := hMval.1 i0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hsum ⊢
          simp only [true_and, ↓reduceIte, zero_add]
          have hrest : ∑ j ∈ Finset.univ.erase j0, ((if j = j0 then (⟨0, by omega⟩ : Fin 9) else M i0 j).1) =
              ∑ j ∈ Finset.univ.erase j0, (M i0 j).1 :=
            Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          rw [hrest]; omega
        · simp only [Function.update_of_ne hi, hi, false_and, ↓reduceIte]; exact hMval.1 i
      · by_cases hj : j = j0
        · subst j
          simp only [Function.update_self]
          exact Finset.sum_eq_zero fun i _ => by
            by_cases hi : i = i0
            · simp [hi]
            · simp [hi, hzero i hi]
        · simp only [Function.update_of_ne hj, hj, and_false, ↓reduceIte]; exact hMval.2 j
    · simp only [Finset.mem_filter, mem_validMatFinset] at hM₁ hM₂
      have h1_1 : (M₁ i0 j0).1 = 1 := by rw [← hM₁.2]; exact hrowOf M₁ hM₁.1
      have h1_2 : (M₂ i0 j0).1 = 1 := by rw [← hM₂.2]; exact hrowOf M₂ hM₂.1
      funext i j
      by_cases hij : i = i0 ∧ j = j0
      · rcases hij with ⟨hi, hj⟩; subst i; subst j; exact Fin.ext (h1_1.trans h1_2.symm)
      · have := congr_fun (congr_fun heq i) j; simpa [hij] using this
    · simp only [mem_validMatFinset] at hM'
      let M : Fin 4 → Fin 4 → Fin 9 := fun i j => if i = i0 ∧ j = j0 then ⟨1, by omega⟩ else M' i j
      have hM'0 : ∀ i : Fin 4, (M' i j0).1 = 0 := by
        intro i
        have hsum : ∑ k : Fin 4, (M' k j0).1 = 0 := by simpa using hM'.2 j0
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun k => (M' k j0).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum)
      have hMval : isValidMat c r M := by
        refine ⟨fun i => ?_, fun j => ?_⟩
        · by_cases hi : i = i0
          · subst i
            have hsum := hM'.1 i0; simp only [Function.update_self] at hsum
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)] at hsum ⊢
            have hrest : ∑ j ∈ Finset.univ.erase j0, (M i0 j).1 = ∑ j ∈ Finset.univ.erase j0, (M' i0 j).1 :=
              Finset.sum_congr rfl fun j hj => by simp [M, (Finset.mem_erase.mp hj).1]
            rw [hrest]; simp only [M, true_and, ↓reduceIte]; have := hM'0 i0; omega
          · have hsum := hM'.1 i; simp only [Function.update_of_ne hi] at hsum; simpa [M, hi] using hsum
        · by_cases hj : j = j0
          · subst j
            rw [hrj0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have hrest : ∑ i ∈ Finset.univ.erase i0, (M i j0).1 = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [M, (Finset.mem_erase.mp hi).1, hM'0 i]
            rw [hrest, add_zero]; simp [M]
          · have hsum := hM'.2 j; simp only [Function.update_of_ne hj] at hsum; simpa [M, hj] using hsum
      have hrowM : rowOf M = i0 := by
        obtain ⟨k, _, huniq'⟩ := huniq M hMval
        have hk : i0 = k := huniq' i0 (by simp [M])
        have hr := hrowOf M hMval
        exact (huniq' (rowOf M) hr).trans hk.symm
      refine ⟨M, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_validMatFinset]; exact ⟨hMval, hrowM⟩
      · funext i j
        by_cases hij : i = i0 ∧ j = j0
        · rcases hij with ⟨hi, hj⟩; subst i; subst j; simp only [and_self, ↓reduceIte]; exact Fin.ext (hM'0 i0).symm
        · simp [M, hij]
    · simp only [Finset.mem_filter, mem_validMatFinset] at hM
      have h1 : (M i0 j0).1 = 1 := by rw [← hM.2]; exact hrowOf M hM.1
      congr 1; funext i j
      by_cases hij : i = i0 ∧ j = j0
      · rcases hij with ⟨hi, hj⟩; subst i; subst j; simp only [and_self, ↓reduceIte]; exact Fin.ext h1
      · simp [hij]
  · simp only [hci0, ↓reduceIte]
    have hci0_eq : c i0 = 0 := by omega
    have hempty : (validMatFinset c r).filter (fun M => rowOf M = i0) = ∅ := by
      ext M; simp only [Finset.mem_filter, mem_validMatFinset, Finset.notMem_empty, iff_false]
      rintro ⟨hMval, hrowEq⟩
      have h1 : (M i0 j0).1 = 1 := by rw [← hrowEq]; exact hrowOf M hMval
      have hsum : ∑ j : Fin 4, (M i0 j).1 = 0 := (hMval.1 i0).trans hci0_eq
      have hle := Finset.single_le_sum (f := fun j : Fin 4 => (M i0 j).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
      omega
    rw [hempty, Finset.sum_empty]


private lemma packMat4Fun_set_unit (i0 j0 : Fin 4) (M' : Fin 4 → Fin 4 → Fin 9)
    (hM'0 : (M' i0 j0).1 = 0) :
    packMat4Fun (fun i j => (if i = i0 ∧ j = j0 then (⟨1, by omega⟩ : Fin 9) else M' i j).1) =
      16 ^ (4 * i0.1 + j0.1) + packMat4Fun (fun i j => (M' i j).1) := by
  have hadd : (fun i j : Fin 4 => (if i = i0 ∧ j = j0 then (⟨1, by omega⟩ : Fin 9) else M' i j).1) =
      (fun i j : Fin 4 => (if i = i0 ∧ j = j0 then 1 else 0) + (M' i j).1) := by
    funext i j; by_cases hij : i = i0 ∧ j = j0
    · rcases hij with ⟨rfl, rfl⟩; simp [hM'0]
    · simp [hij]
  rw [hadd, packMat4Fun_add, packMat4Fun_unit]

private lemma prod_fact_set_unit (i0 j0 : Fin 4) (M' : Fin 4 → Fin 4 → Fin 9)
    (hM'0 : (M' i0 j0).1 = 0) :
    (∏ i : Fin 4, ∏ j : Fin 4, (if i = i0 ∧ j = j0 then (⟨1, by omega⟩ : Fin 9) else M' i j).1.factorial) =
      (∏ i : Fin 4, ∏ j : Fin 4, (M' i j).1.factorial) := by
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  by_cases hij : i = i0 ∧ j = j0
  · rcases hij with ⟨rfl, rfl⟩; simp [hM'0]
  · simp [hij]

private lemma accM0Step2_models (B wPref num0 pmBase c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' : ℕ)
    (hc0 : c0 ≤ 8) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hr2' : r2' ≤ 1) (hr3' : r3' ≤ 1) (hc2' : c2' ≤ 1) (hc3' : c3' ≤ 1)
    (hsum' : r0' + r1' + r2' + r3' = c0' + c1' + c2' + c3') (hle' : r0' + r1' + r2' + r3' ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B (accM0Step2 (mkPow33 B) wPref num0 pmBase c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc)
      (fun s => F s + ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 c3) (vec4 (c0 + c2 + c3) 0 0 0),
        matSum matIdx
          ((wPref * (num0 / (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial))) *
            (r0'.factorial * r1'.factorial * c0'.factorial * c1'.factorial))
          (pmBase + packMat4Fun (fun i j => (M0 i j).1))
          (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') s) := by
  unfold accM0Step2
  dsimp only
  have hM1 := accM1_models B (wPref * (num0 / fact8 c0)) (pmBase + c0 * sh00 + c2 * sh02 + c3 * sh03)
    r0' r1' r2' r3' c0' c1' c2' c3' hr2' hr3' hc2' hc3' hsum' hle' acc F hacc
  let M0_uniq : Fin 4 → Fin 4 → Fin 9 := fun i j =>
    match i.1, j.1 with
    | 0, 0 => ⟨c0, by omega⟩
    | 2, 0 => ⟨c2, by omega⟩
    | 3, 0 => ⟨c3, by omega⟩
    | _, _ => ⟨0, by omega⟩
  have hfilt : validMatFinset (vec4 c0 0 c2 c3) (vec4 (c0 + c2 + c3) 0 0 0) = {M0_uniq} := by
    ext M; simp only [mem_validMatFinset, Finset.mem_singleton]
    constructor
    · intro hM
      have hr0 := hM.1 0; have hr1 := hM.1 1; have hr2 := hM.1 2; have hr3 := hM.1 3
      have hc0_ := hM.2 0; have hc1_ := hM.2 1; have hc2_ := hM.2 2; have hc3_ := hM.2 3
      simp only [Fin.sum_univ_four, vec4] at hr0 hr1 hr2 hr3 hc0_ hc1_ hc2_ hc3_
      have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
      have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
      have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
      have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
      funext i j; apply Fin.ext
      have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      fin_cases i <;> fin_cases j <;> simp only [M0_uniq, h0, h1, h2, h3, Fin.val_zero, Fin.val_one, Fin.val_two, hv3] <;> linarith
    · rintro rfl
      refine ⟨fun i => ?_, fun j => ?_⟩
      · fin_cases i <;> simp [Fin.sum_univ_four, M0_uniq, vec4]
      · fin_cases j <;> simp [Fin.sum_univ_four, M0_uniq, vec4]
  have hpm : pmBase + packMat4Fun (fun i j => (M0_uniq i j).1) = pmBase + c0 * sh00 + c2 * sh02 + c3 * sh03 := by
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [packMat4Fun, Fin.sum_univ_four, M0_uniq, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      zero_mul, add_zero, sh00, sh02, sh03]
    ring
  have hfact : (∏ i : Fin 4, ∏ j : Fin 4, (M0_uniq i j).1.factorial) = fact8 c0 := by
    have hf_le1 : ∀ n, n ≤ 1 → n.factorial = 1 := fun n hn => by interval_cases n <;> rfl
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    simp only [Fin.prod_univ_four, M0_uniq, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      Nat.factorial_zero, mul_one, hf_le1 c2 hc2, hf_le1 c3 hc3, fact8_eq c0 (by omega)]
  have heq : (fun s : Fin 262 => F s + matSum matIdx
      ((wPref * (num0 / fact8 c0)) * (r0'.factorial * r1'.factorial * c0'.factorial * c1'.factorial))
      (pmBase + c0 * sh00 + c2 * sh02 + c3 * sh03)
      (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') s) =
    (fun s : Fin 262 => F s + ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 c3) (vec4 (c0 + c2 + c3) 0 0 0),
      matSum matIdx
        ((wPref * (num0 / (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial))) *
          (r0'.factorial * r1'.factorial * c0'.factorial * c1'.factorial))
        (pmBase + packMat4Fun (fun i j => (M0 i j).1))
        (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') s) := by
    funext s; rw [hfilt, Finset.sum_singleton, hpm, hfact]
  rw [← heq]; exact hM1


private lemma m0_split_col_eq (fIdx : ℕ → ℕ) (wPref num0 wM1 pmBase c0 c2 c3 sh0 sh2 sh3 : ℕ)
    (rM0 rM0' cM1 rM1 : Fin 4 → ℕ) (j0 : Fin 4)
    (hrj0 : rM0 j0 = 1) (hupd_r : Function.update rM0 j0 0 = rM0')
    (hsh0 : 16 ^ (4 * 0 + j0.1) = sh0) (hsh2 : 16 ^ (4 * 2 + j0.1) = sh2) (hsh3 : 16 ^ (4 * 3 + j0.1) = sh3)
    (s : Fin 262) :
    let term (pm : ℕ) (M0 : Fin 4 → Fin 4 → Fin 9) : ℕ :=
      matSum fIdx ((wPref * (num0 / (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial))) * wM1)
        (pm + packMat4Fun (fun i j => (M0 i j).1)) cM1 rM1 s
    ((if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) rM0', term (pmBase + sh0) M0 else 0) +
     (if 0 < c2 then ∑ M0 ∈ validMatFinset (vec4 c0 0 (c2 - 1) c3) rM0', term (pmBase + sh2) M0 else 0) +
     (if 0 < c3 then ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 (c3 - 1)) rM0', term (pmBase + sh3) M0 else 0)) =
    ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 c3) rM0, term pmBase M0 := by
  intro term
  rw [sum_validMatFinset_split_col (vec4 c0 0 c2 c3) rM0 j0 hrj0 (term pmBase)]
  rw [Fin.sum_univ_four]
  have hupd_c0 : Function.update (vec4 c0 0 c2 c3) 0 (c0 - 1) = vec4 (c0 - 1) 0 c2 c3 := by funext i; fin_cases i <;> rfl
  have hupd_c2 : Function.update (vec4 c0 0 c2 c3) 2 (c2 - 1) = vec4 c0 0 (c2 - 1) c3 := by funext i; fin_cases i <;> rfl
  have hupd_c3 : Function.update (vec4 c0 0 c2 c3) 3 (c3 - 1) = vec4 c0 0 c2 (c3 - 1) := by funext i; fin_cases i <;> rfl
  simp only [vec4, lt_self_iff_false, ↓reduceIte, add_zero, hupd_r, hupd_c0, hupd_c2, hupd_c3]
  have hstep : ∀ (i0 : Fin 4) (c' : Fin 4 → ℕ) (sh : ℕ),
      16 ^ (4 * i0.1 + j0.1) = sh →
      (∑ M' ∈ validMatFinset c' rM0',
        term pmBase (fun i j => if i = i0 ∧ j = j0 then ⟨1, by omega⟩ else M' i j)) =
      ∑ M' ∈ validMatFinset c' rM0', term (pmBase + sh) M' := by
    intro i0 c' sh hsh
    refine Finset.sum_congr rfl fun M' hM' => ?_
    rw [mem_validMatFinset] at hM'
    have hsumj : ∑ k : Fin 4, (M' k j0).1 = 0 := by rw [hM'.2 j0, ← hupd_r, Function.update_self]
    have h0 : (M' i0 j0).1 = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun k => (M' k j0).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)).trans_eq hsumj)
    dsimp only [term]
    have hp := packMat4Fun_set_unit i0 j0 M' h0
    have hf := prod_fact_set_unit i0 j0 M' h0
    exact congrArg₂ (fun a b => matSum fIdx ((wPref * (num0 / a)) * wM1) b cM1 rM1 s) hf (by rw [hp, ← Nat.add_assoc, hsh])
  rw [hstep 0 _ sh0 hsh0, hstep 2 _ sh2 hsh2, hstep 3 _ sh3 hsh3]

private lemma accM0Step3_models (B wPref num0 pmBase r0 r3 c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' : ℕ)
    (hr3 : r3 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1) (hsum : r0 + r3 = c0 + c2 + c3) (hle : c0 ≤ 8)
    (hr2' : r2' ≤ 1) (hr3' : r3' ≤ 1) (hc2' : c2' ≤ 1) (hc3' : c3' ≤ 1)
    (hsum' : r0' + r1' + r2' + r3' = c0' + c1' + c2' + c3') (hle' : r0' + r1' + r2' + r3' ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B (accM0Step3 (mkPow33 B) wPref num0 pmBase r3 c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc)
      (fun s => F s + ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 c3) (vec4 r0 0 0 r3),
        matSum matIdx
          ((wPref * (num0 / (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial))) *
            (r0'.factorial * r1'.factorial * c0'.factorial * c1'.factorial))
          (pmBase + packMat4Fun (fun i j => (M0 i j).1))
          (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') s) := by
  unfold accM0Step3
  by_cases h0 : r3 = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    have hr0_eq : r0 = c0 + c2 + c3 := by omega
    rw [hr0_eq]
    exact accM0Step2_models B wPref num0 pmBase c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3'
      hle hc2 hc3 hr2' hr3' hc2' hc3' hsum' hle' acc F hacc
  · have h1 : r3 = 1 := by omega
    subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    let wM1 := r0'.factorial * r1'.factorial * c0'.factorial * c1'.factorial
    let a0 := if c0 > 0 then accM0Step2 (mkPow33 B) wPref num0 (pmBase + sh30) (c0 - 1) c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc else acc
    let a1 := if c2 > 0 then accM0Step2 (mkPow33 B) wPref num0 (pmBase + sh32) c0 (c2 - 1) c3 r0' r1' r2' r3' c0' c1' c2' c3' a0 else a0
    let a2 := if c3 > 0 then accM0Step2 (mkPow33 B) wPref num0 (pmBase + sh33) c0 c2 (c3 - 1) r0' r1' r2' r3' c0' c1' c2' c3' a1 else a1
    let term (pm : ℕ) (M0 : Fin 4 → Fin 4 → Fin 9) (s : Fin 262) : ℕ :=
      matSum matIdx ((wPref * (num0 / (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial))) * wM1)
        (pm + packMat4Fun (fun i j => (M0 i j).1)) (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') s
    have s0 : Vec8.Models B a0 (fun s => F s + if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) (vec4 r0 0 0 0), term (pmBase + sh30) M0 s else 0) := by
      dsimp only [a0]; by_cases h : 0 < c0
      · simp only [gt_iff_lt, h, ↓reduceIte]
        have hr0_eq : r0 = (c0 - 1) + c2 + c3 := by omega
        rw [hr0_eq]
        exact accM0Step2_models B wPref num0 (pmBase + sh30) (c0 - 1) c2 c3 r0' r1' r2' r3' c0' c1' c2' c3'
          (by omega) hc2 hc3 hr2' hr3' hc2' hc3' hsum' hle' acc F hacc
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact hacc
    have s1 : Vec8.Models B a1 (fun s => (F s + if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) (vec4 r0 0 0 0), term (pmBase + sh30) M0 s else 0) +
        if 0 < c2 then ∑ M0 ∈ validMatFinset (vec4 c0 0 (c2 - 1) c3) (vec4 r0 0 0 0), term (pmBase + sh32) M0 s else 0) := by
      dsimp only [a1]; by_cases h : 0 < c2
      · simp only [gt_iff_lt, h, ↓reduceIte]
        have hr0_eq : c0 + (c2 - 1) + c3 = r0 := by omega
        have hst := accM0Step2_models B wPref num0 (pmBase + sh32) c0 (c2 - 1) c3 r0' r1' r2' r3' c0' c1' c2' c3'
          hle (by omega) hc3 hr2' hr3' hc2' hc3' hsum' hle' a0 _ s0
        rwa [hr0_eq] at hst
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s0
    have s2 : Vec8.Models B a2 (fun s => ((F s + if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) (vec4 r0 0 0 0), term (pmBase + sh30) M0 s else 0) +
        if 0 < c2 then ∑ M0 ∈ validMatFinset (vec4 c0 0 (c2 - 1) c3) (vec4 r0 0 0 0), term (pmBase + sh32) M0 s else 0) +
        if 0 < c3 then ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 (c3 - 1)) (vec4 r0 0 0 0), term (pmBase + sh33) M0 s else 0) := by
      dsimp only [a2]; by_cases h : 0 < c3
      · simp only [gt_iff_lt, h, ↓reduceIte]
        have hr0_eq : c0 + c2 + (c3 - 1) = r0 := by omega
        have hst := accM0Step2_models B wPref num0 (pmBase + sh33) c0 c2 (c3 - 1) r0' r1' r2' r3' c0' c1' c2' c3'
          hle hc2 (by omega) hr2' hr3' hc2' hc3' hsum' hle' a1 _ s1
        rwa [hr0_eq] at hst
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s1
    have heq : (fun s : Fin 262 => ((F s + if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) (vec4 r0 0 0 0), term (pmBase + sh30) M0 s else 0) +
        if 0 < c2 then ∑ M0 ∈ validMatFinset (vec4 c0 0 (c2 - 1) c3) (vec4 r0 0 0 0), term (pmBase + sh32) M0 s else 0) +
        if 0 < c3 then ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 (c3 - 1)) (vec4 r0 0 0 0), term (pmBase + sh33) M0 s else 0) =
      (fun s : Fin 262 => F s + ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 c3) (vec4 r0 0 0 1), term pmBase M0 s) := by
      funext s
      have hsp := m0_split_col_eq matIdx wPref num0 wM1 pmBase c0 c2 c3 sh30 sh32 sh33 (vec4 r0 0 0 1) (vec4 r0 0 0 0)
        (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') 3 rfl (by funext j; fin_cases j <;> rfl)
        (by decide) (by decide) (by decide) s
      change ((F s + _) + _) + _ = F s + _
      rw [Nat.add_assoc (F s), Nat.add_assoc (F s)]
      exact congrArg (F s + ·) hsp
    rw [← heq]; exact s2

theorem accM0M1_models (B wPref pmBase r0 r2 r3 c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' : ℕ)
    (hr2 : r2 ≤ 1) (hr3 : r3 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hsum : r0 + r2 + r3 = c0 + c2 + c3) (hr0 : r0 ≤ 8) (hc0 : c0 ≤ 8)
    (hr2' : r2' ≤ 1) (hr3' : r3' ≤ 1) (hc2' : c2' ≤ 1) (hc3' : c3' ≤ 1)
    (hsum' : r0' + r1' + r2' + r3' = c0' + c1' + c2' + c3') (hle' : r0' + r1' + r2' + r3' ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B (accM0M1 (mkPow33 B) wPref pmBase r0 r2 r3 c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc)
      (fun s => F s + m0m1Sum wPref pmBase (vec4 c0 0 c2 c3) (vec4 r0 0 r2 r3)
        (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') s) := by
  unfold accM0M1 m0m1Sum
  dsimp only
  have hnum0 : fact8 r0 * fact8 c0 = r0.factorial * c0.factorial := by
    rw [fact8_eq r0 (by omega), fact8_eq c0 (by omega)]
  rw [hnum0]
  set num0 := r0.factorial * c0.factorial
  by_cases h0 : r2 = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    exact accM0Step3_models B wPref num0 pmBase r0 r3 c0 c2 c3 r0' r1' r2' r3' c0' c1' c2' c3'
      hr3 hc2 hc3 (by omega) hc0 hr2' hr3' hc2' hc3' hsum' hle' acc F hacc
  · have h1 : r2 = 1 := by omega
    subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    let wM1 := r0'.factorial * r1'.factorial * c0'.factorial * c1'.factorial
    let a0 := if c0 > 0 then accM0Step3 (mkPow33 B) wPref num0 (pmBase + sh20) r3 (c0 - 1) c2 c3 r0' r1' r2' r3' c0' c1' c2' c3' acc else acc
    let a1 := if c2 > 0 then accM0Step3 (mkPow33 B) wPref num0 (pmBase + sh22) r3 c0 (c2 - 1) c3 r0' r1' r2' r3' c0' c1' c2' c3' a0 else a0
    let a2 := if c3 > 0 then accM0Step3 (mkPow33 B) wPref num0 (pmBase + sh23) r3 c0 c2 (c3 - 1) r0' r1' r2' r3' c0' c1' c2' c3' a1 else a1
    let term (pm : ℕ) (M0 : Fin 4 → Fin 4 → Fin 9) (s : Fin 262) : ℕ :=
      matSum matIdx ((wPref * (num0 / (∏ i : Fin 4, ∏ j : Fin 4, (M0 i j).1.factorial))) * wM1)
        (pm + packMat4Fun (fun i j => (M0 i j).1)) (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') s
    have s0 : Vec8.Models B a0 (fun s => F s + if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) (vec4 r0 0 0 r3), term (pmBase + sh20) M0 s else 0) := by
      dsimp only [a0]; by_cases h : 0 < c0
      · simp only [gt_iff_lt, h, ↓reduceIte]
        exact accM0Step3_models B wPref num0 (pmBase + sh20) r0 r3 (c0 - 1) c2 c3 r0' r1' r2' r3' c0' c1' c2' c3'
          hr3 hc2 hc3 (by omega) (by omega) hr2' hr3' hc2' hc3' hsum' hle' acc F hacc
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact hacc
    have s1 : Vec8.Models B a1 (fun s => (F s + if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) (vec4 r0 0 0 r3), term (pmBase + sh20) M0 s else 0) +
        if 0 < c2 then ∑ M0 ∈ validMatFinset (vec4 c0 0 (c2 - 1) c3) (vec4 r0 0 0 r3), term (pmBase + sh22) M0 s else 0) := by
      dsimp only [a1]; by_cases h : 0 < c2
      · simp only [gt_iff_lt, h, ↓reduceIte]
        exact accM0Step3_models B wPref num0 (pmBase + sh22) r0 r3 c0 (c2 - 1) c3 r0' r1' r2' r3' c0' c1' c2' c3'
          hr3 (by omega) hc3 (by omega) hc0 hr2' hr3' hc2' hc3' hsum' hle' a0 _ s0
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s0
    have s2 : Vec8.Models B a2 (fun s => ((F s + if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) (vec4 r0 0 0 r3), term (pmBase + sh20) M0 s else 0) +
        if 0 < c2 then ∑ M0 ∈ validMatFinset (vec4 c0 0 (c2 - 1) c3) (vec4 r0 0 0 r3), term (pmBase + sh22) M0 s else 0) +
        if 0 < c3 then ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 (c3 - 1)) (vec4 r0 0 0 r3), term (pmBase + sh23) M0 s else 0) := by
      dsimp only [a2]; by_cases h : 0 < c3
      · simp only [gt_iff_lt, h, ↓reduceIte]
        exact accM0Step3_models B wPref num0 (pmBase + sh23) r0 r3 c0 c2 (c3 - 1) r0' r1' r2' r3' c0' c1' c2' c3'
          hr3 hc2 (by omega) (by omega) hc0 hr2' hr3' hc2' hc3' hsum' hle' a1 _ s1
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s1
    have heq : (fun s : Fin 262 => ((F s + if 0 < c0 then ∑ M0 ∈ validMatFinset (vec4 (c0 - 1) 0 c2 c3) (vec4 r0 0 0 r3), term (pmBase + sh20) M0 s else 0) +
        if 0 < c2 then ∑ M0 ∈ validMatFinset (vec4 c0 0 (c2 - 1) c3) (vec4 r0 0 0 r3), term (pmBase + sh22) M0 s else 0) +
        if 0 < c3 then ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 (c3 - 1)) (vec4 r0 0 0 r3), term (pmBase + sh23) M0 s else 0) =
      (fun s : Fin 262 => F s + ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 c3) (vec4 r0 0 1 r3), term pmBase M0 s) := by
      funext s
      have hsp := m0_split_col_eq matIdx wPref num0 wM1 pmBase c0 c2 c3 sh20 sh22 sh23 (vec4 r0 0 1 r3) (vec4 r0 0 0 r3)
        (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') 2 rfl (by funext j; fin_cases j <;> rfl)
        (by decide) (by decide) (by decide) s
      change ((F s + _) + _) + _ = F s + _
      rw [Nat.add_assoc (F s), Nat.add_assoc (F s)]
      exact congrArg (F s + ·) hsp
    have hgoal : (fun s => F s + ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 c3) (vec4 r0 0 1 r3), term pmBase M0 s) =
      (fun s => F s + ∑ M0 ∈ validMatFinset (vec4 c0 0 c2 c3) (vec4 r0 0 1 r3),
        matSum matIdx ((wPref * ((vec4 r0 0 1 r3 0).factorial * (vec4 c0 0 c2 c3 0).factorial / ∏ i, ∏ j, (M0 i j).1.factorial)) *
          ((vec4 r0' r1' r2' r3' 0).factorial * (vec4 r0' r1' r2' r3' 1).factorial * (vec4 c0' c1' c2' c3' 0).factorial * (vec4 c0' c1' c2' c3' 1).factorial))
          (pmBase + packMat4Fun (fun i j => (M0 i j).1)) (vec4 c0' c1' c2' c3') (vec4 r0' r1' r2' r3') s) := rfl
    rw [← hgoal, ← heq]; exact s2

/-! ### 2. Layer 3: `mulOneDPQ` & `mulLoopR` Soundness -/

/-- Exact factorial cancellation identity turning `mulLoopR`/`mulOneDPQ`/`accM0M1` weights
into `wLoop * |{p0 : Perm (Fin 8) | cmat f0 g0 p0 = K}|`. -/
lemma weight_K_eq (p q r o0_0 i0_0 dp0 dq0 m00 wLoop cardK : ℕ)
    (hrp : r ≤ p) (hrq : r ≤ q) (hdp : dp0 ≤ o0_0) (hdq : dq0 ≤ i0_0)
    (hm00 : m00 ≤ o0_0 - dp0)
    (hcardK : cardK * (r.factorial * dp0.factorial * dq0.factorial * m00.factorial) =
      o0_0.factorial * q.factorial * i0_0.factorial * p.factorial) :
    (Nat.choose p r * Nat.choose q r * r.factorial * wLoop) *
      ((p - r).factorial * Nat.choose o0_0 dp0) *
      ((q - r).factorial * Nat.choose i0_0 dq0) *
      ((o0_0 - dp0).factorial * (i0_0 - dq0).factorial / m00.factorial) =
    wLoop * cardK := by
  have hdvd : m00.factorial ∣ (o0_0 - dp0).factorial * (i0_0 - dq0).factorial :=
    dvd_mul_of_dvd_left (Nat.factorial_dvd_factorial hm00) _
  have hpos : 0 < r.factorial * dp0.factorial * dq0.factorial * m00.factorial :=
    mul_pos (mul_pos (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hp := Nat.choose_mul_factorial_mul_factorial hrp
  have hq := Nat.choose_mul_factorial_mul_factorial hrq
  have ho := Nat.choose_mul_factorial_mul_factorial hdp
  have hi := Nat.choose_mul_factorial_mul_factorial hdq
  have hdiv := Nat.div_mul_cancel hdvd
  calc
    (Nat.choose p r * Nat.choose q r * r.factorial * wLoop) *
        ((p - r).factorial * Nat.choose o0_0 dp0) *
        ((q - r).factorial * Nat.choose i0_0 dq0) *
        ((o0_0 - dp0).factorial * (i0_0 - dq0).factorial / m00.factorial) *
        (r.factorial * dp0.factorial * dq0.factorial * m00.factorial)
        = wLoop * (Nat.choose p r * r.factorial * (p - r).factorial) *
            (Nat.choose q r * r.factorial * (q - r).factorial) *
            (Nat.choose o0_0 dp0 * dp0.factorial) *
            (Nat.choose i0_0 dq0 * dq0.factorial) *
            ((o0_0 - dp0).factorial * (i0_0 - dq0).factorial / m00.factorial * m00.factorial) := by ring
    _ = wLoop * p.factorial * q.factorial *
          (Nat.choose o0_0 dp0 * dp0.factorial * (o0_0 - dp0).factorial) *
          (Nat.choose i0_0 dq0 * dq0.factorial * (i0_0 - dq0).factorial) := by
          rw [hp, hq, hdiv]; ring
    _ = wLoop * (o0_0.factorial * q.factorial * i0_0.factorial * p.factorial) := by
          rw [ho, hi]; ring
    _ = wLoop * cardK * (r.factorial * dp0.factorial * dq0.factorial * m00.factorial) := by
          rw [← hcardK]; ring

/-- Mathematical specification of one `mulOneDPQ` call. -/
noncomputable def dpqSpec (base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2 dq3 : ℕ) (s : Fin 262) : ℕ :=
  if dp2 ≤ o0_2 ∧ dp3 ≤ o0_3 ∧ dp2 + dp3 ≤ rem_p ∧ rem_p - dp2 - dp3 ≤ o0_0 ∧
     dq2 ≤ i0_2 ∧ dq3 ≤ i0_3 ∧ dq2 + dq3 ≤ rem_q ∧ rem_q - dq2 - dq3 ≤ i0_0 then
    let dp0 := rem_p - dp2 - dp3
    let dq0 := rem_q - dq2 - dq3
    let w_p := rem_p.factorial * Nat.choose o0_0 dp0
    let w_q := rem_q.factorial * Nat.choose i0_0 dq0
    m0m1Sum (w_loop * w_p * w_q) base
      (vec4 (i0_0 - dq0) 0 (i0_2 - dq2) (i0_3 - dq3))
      (vec4 (o0_0 - dp0) 0 (o0_2 - dp2) (o0_3 - dp3))
      (vec4 (i1_0 + dq0) i1_1 (i1_2 + dq2) (i1_3 + dq3))
      (vec4 (o1_0 + dp0) o1_1 (o1_2 + dp2) (o1_3 + dp3)) s
  else 0

private lemma mulOneDPQ_models (B base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2 dq3 : ℕ)
    (ho02 : o0_2 ≤ 1) (ho03 : o0_3 ≤ 1) (hi02 : i0_2 ≤ 1) (hi03 : i0_3 ≤ 1)
    (ho00 : o0_0 ≤ 8) (hi00 : i0_0 ≤ 8) (hrp : rem_p ≤ 8) (hrq : rem_q ≤ 8)
    (hsum0 : o0_0 + o0_2 + o0_3 + rem_q = i0_0 + i0_2 + i0_3 + rem_p)
    (ho12 : o1_2 + o0_2 ≤ 1) (ho13 : o1_3 + o0_3 ≤ 1)
    (hi12 : i1_2 + i0_2 ≤ 1) (hi13 : i1_3 + i0_3 ≤ 1)
    (hsum1 : o1_0 + o1_1 + o1_2 + o1_3 + rem_p = i1_0 + i1_1 + i1_2 + i1_3 + rem_q)
    (hle1 : o1_0 + o1_1 + o1_2 + o1_3 + rem_p ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B (mulOneDPQ (mkPow33 B) base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
      o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2 dq3 acc)
      (fun s => F s + dpqSpec base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
        o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2 dq3 s) := by
  unfold mulOneDPQ dpqSpec
  by_cases h1 : (dp2 > o0_2 || dp3 > o0_3 || dp2 + dp3 > rem_p) = true
  · simp only [h1, ↓reduceIte]
    have hnot : ¬ (dp2 ≤ o0_2 ∧ dp3 ≤ o0_3 ∧ dp2 + dp3 ≤ rem_p ∧ rem_p - dp2 - dp3 ≤ o0_0 ∧
      dq2 ≤ i0_2 ∧ dq3 ≤ i0_3 ∧ dq2 + dq3 ≤ rem_q ∧ rem_q - dq2 - dq3 ≤ i0_0) :=
      fun ⟨a1, a2, a3, _⟩ => by simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega
    simp only [hnot, ↓reduceIte, add_zero]; exact hacc
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h1
    by_cases h2 : rem_p - dp2 - dp3 > o0_0
    · simp only [h2, ↓reduceIte]
      have hnot : ¬ (dp2 ≤ o0_2 ∧ dp3 ≤ o0_3 ∧ dp2 + dp3 ≤ rem_p ∧ rem_p - dp2 - dp3 ≤ o0_0 ∧
        dq2 ≤ i0_2 ∧ dq3 ≤ i0_3 ∧ dq2 + dq3 ≤ rem_q ∧ rem_q - dq2 - dq3 ≤ i0_0) :=
        fun ⟨_, _, _, a4, _⟩ => by omega
      simp only [hnot, ↓reduceIte, add_zero]; exact hacc
    · simp only [h2, ↓reduceIte]
      by_cases h3 : (dq2 > i0_2 || dq3 > i0_3 || dq2 + dq3 > rem_q) = true
      · simp only [h3, ↓reduceIte]
        have hnot : ¬ (dp2 ≤ o0_2 ∧ dp3 ≤ o0_3 ∧ dp2 + dp3 ≤ rem_p ∧ rem_p - dp2 - dp3 ≤ o0_0 ∧
          dq2 ≤ i0_2 ∧ dq3 ≤ i0_3 ∧ dq2 + dq3 ≤ rem_q ∧ rem_q - dq2 - dq3 ≤ i0_0) :=
          fun ⟨_, _, _, _, a5, a6, a7, _⟩ => by simp only [Bool.or_eq_true, decide_eq_true_eq] at h3; omega
        simp only [hnot, ↓reduceIte, add_zero]; exact hacc
      · simp only [h3, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at h3
        by_cases h4 : rem_q - dq2 - dq3 > i0_0
        · simp only [h4, ↓reduceIte]
          have hnot : ¬ (dp2 ≤ o0_2 ∧ dp3 ≤ o0_3 ∧ dp2 + dp3 ≤ rem_p ∧ rem_p - dp2 - dp3 ≤ o0_0 ∧
            dq2 ≤ i0_2 ∧ dq3 ≤ i0_3 ∧ dq2 + dq3 ≤ rem_q ∧ rem_q - dq2 - dq3 ≤ i0_0) :=
            fun ⟨_, _, _, _, _, _, _, a8⟩ => by omega
          simp only [hnot, ↓reduceIte, add_zero]; exact hacc
        · simp only [h4, ↓reduceIte]
          have hok : dp2 ≤ o0_2 ∧ dp3 ≤ o0_3 ∧ dp2 + dp3 ≤ rem_p ∧ rem_p - dp2 - dp3 ≤ o0_0 ∧
              dq2 ≤ i0_2 ∧ dq3 ≤ i0_3 ∧ dq2 + dq3 ≤ rem_q ∧ rem_q - dq2 - dq3 ≤ i0_0 :=
            ⟨h1.1.1, h1.1.2, h1.2, Nat.not_lt.mp h2, h3.1.1, h3.1.2, h3.2, Nat.not_lt.mp h4⟩
          simp only [if_pos hok]
          have hwp : fact8 rem_p * comb8 o0_0 (rem_p - dp2 - dp3) = rem_p.factorial * Nat.choose o0_0 (rem_p - dp2 - dp3) := by
            rw [fact8_eq rem_p (by omega), comb8_eq o0_0 _ (by omega)]
          have hwq : fact8 rem_q * comb8 i0_0 (rem_q - dq2 - dq3) = rem_q.factorial * Nat.choose i0_0 (rem_q - dq2 - dq3) := by
            rw [fact8_eq rem_q (by omega), comb8_eq i0_0 _ (by omega)]
          have hres := accM0M1_models B (w_loop * (rem_p.factorial * Nat.choose o0_0 (rem_p - dp2 - dp3)) * (rem_q.factorial * Nat.choose i0_0 (rem_q - dq2 - dq3)))
            base (o0_0 - (rem_p - dp2 - dp3)) (o0_2 - dp2) (o0_3 - dp3)
            (i0_0 - (rem_q - dq2 - dq3)) (i0_2 - dq2) (i0_3 - dq3)
            (o1_0 + (rem_p - dp2 - dp3)) o1_1 (o1_2 + dp2) (o1_3 + dp3)
            (i1_0 + (rem_q - dq2 - dq3)) i1_1 (i1_2 + dq2) (i1_3 + dq3)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) acc F hacc
          have hw_eq : w_loop * (fact8 rem_p * comb8 o0_0 (rem_p - dp2 - dp3)) * (fact8 rem_q * comb8 i0_0 (rem_q - dq2 - dq3)) =
              w_loop * (rem_p.factorial * Nat.choose o0_0 (rem_p - dp2 - dp3)) * (rem_q.factorial * Nat.choose i0_0 (rem_q - dq2 - dq3)) := by
            rw [hwp, hwq]
          exact Eq.subst
            (motive := fun w => Vec8.Models B (accM0M1 (mkPow33 B) w base (o0_0 - (rem_p - dp2 - dp3)) (o0_2 - dp2) (o0_3 - dp3)
              (i0_0 - (rem_q - dq2 - dq3)) (i0_2 - dq2) (i0_3 - dq3)
              (o1_0 + (rem_p - dp2 - dp3)) o1_1 (o1_2 + dp2) (o1_3 + dp3)
              (i1_0 + (rem_q - dq2 - dq3)) i1_1 (i1_2 + dq2) (i1_3 + dq3) acc) _)
            hw_eq.symm hres

/-- Unfolding `mulLoopR` on `fuel + 1` via `Nat.brecOn.go` (prevents kernel unfolding of `Vec8.addMat`). -/
private lemma mulLoopR_zero (pow : Pow33) (base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 r : ℕ) (acc : Vec8) :
    mulLoopR pow base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 0 r acc = acc := rfl

private def mulFourDQ (f : ℕ → ℕ → ℕ → ℕ → Vec8 → Vec8) (i0_2 i0_3 dp2 dp3 : ℕ) (acc : Vec8) : Vec8 :=
  let a := f dp2 dp3 0 0 acc
  let a := if i0_3 > 0 then f dp2 dp3 0 1 a else a
  let a := if i0_2 > 0 then f dp2 dp3 1 0 a else a
  if i0_2 > 0 && i0_3 > 0 then f dp2 dp3 1 1 a else a

private lemma mulLoopR_succ (pow : Pow33) (base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 fuel r : ℕ) (acc : Vec8) :
    mulLoopR pow base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (fuel + 1) r acc =
    let w_loop := comb8 p r * comb8 q r * fact8 r * LowDimK8.falling (d + k1 - 1) (e + r)
    let rp := p - r; let rq := q - r
    let f := mulOneDPQ pow base w_loop rp rq o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3
    let a0 := mulFourDQ f i0_2 i0_3 0 0 acc
    let a1 := if o0_3 > 0 then mulFourDQ f i0_2 i0_3 0 1 a0 else a0
    let a2 := if o0_2 > 0 then mulFourDQ f i0_2 i0_3 1 0 a1 else a1
    let a3 := if o0_2 > 0 && o0_3 > 0 then mulFourDQ f i0_2 i0_3 1 1 a2 else a2
    mulLoopR pow base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 fuel (r + 1) a3 := by
  have h1 : ∀ (n : ℕ) (F : ∀ t, Nat.below (motive := fun _ => ℕ → Vec8 → Vec8) t → ℕ → Vec8 → Vec8),
      Nat.brecOn (motive := fun _ => ℕ → Vec8 → Vec8) (n + 1) F =
        F (n + 1) ⟨Nat.brecOn n F, (Nat.brecOn.go n F).2⟩ := fun _ _ => rfl
  have hml : ∀ x rr a,
      mulLoopR pow base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 x rr a =
      Nat.brecOn (motive := fun _ => ℕ → Vec8 → Vec8) x
        (mulLoopR._f pow base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3) rr a := by
    intro x rr a; delta mulLoopR; rfl
  rw [hml (fuel + 1), h1]
  have h2 : ∀ (g : ℕ → Vec8 → Vec8) (b : Nat.below (motive := fun _ => ℕ → Vec8 → Vec8) fuel),
      mulLoopR._f pow base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (fuel + 1) ⟨g, b⟩ r acc =
      let w_loop := comb8 p r * comb8 q r * fact8 r * LowDimK8.falling (d + k1 - 1) (e + r)
      let rp := p - r; let rq := q - r
      let f := mulOneDPQ pow base w_loop rp rq o0_0 o0_2 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3
      let a0 := mulFourDQ f i0_2 i0_3 0 0 acc
      let a1 := if o0_3 > 0 then mulFourDQ f i0_2 i0_3 0 1 a0 else a0
      let a2 := if o0_2 > 0 then mulFourDQ f i0_2 i0_3 1 0 a1 else a1
      let a3 := if o0_2 > 0 && o0_3 > 0 then mulFourDQ f i0_2 i0_3 1 1 a2 else a2
      g (r + 1) a3 := fun _ _ => rfl
  rw [h2, ← hml fuel]

private lemma dpqSpec_eq_zero_of_o02 (base w_loop rem_p rem_q o0_0 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp3 dq2 dq3 : ℕ) (s : Fin 262) :
    dpqSpec base w_loop rem_p rem_q o0_0 0 o0_3 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 1 dp3 dq2 dq3 s = 0 := by
  unfold dpqSpec; simp

private lemma dpqSpec_eq_zero_of_o03 (base w_loop rem_p rem_q o0_0 o0_2 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dq2 dq3 : ℕ) (s : Fin 262) :
    dpqSpec base w_loop rem_p rem_q o0_0 o0_2 0 i0_0 i0_2 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 1 dq2 dq3 s = 0 := by
  unfold dpqSpec; simp

private lemma dpqSpec_eq_zero_of_i02 (base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq3 : ℕ) (s : Fin 262) :
    dpqSpec base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 0 i0_3 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 1 dq3 s = 0 := by
  unfold dpqSpec; simp

private lemma dpqSpec_eq_zero_of_i03 (base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2 : ℕ) (s : Fin 262) :
    dpqSpec base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 0 o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2 1 s = 0 := by
  unfold dpqSpec; simp

private lemma mulFourDQ_models (B base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 : ℕ)
    (ho02 : o0_2 ≤ 1) (ho03 : o0_3 ≤ 1) (hi02 : i0_2 ≤ 1) (hi03 : i0_3 ≤ 1)
    (ho00 : o0_0 ≤ 8) (hi00 : i0_0 ≤ 8) (hrp : rem_p ≤ 8) (hrq : rem_q ≤ 8)
    (hsum0 : o0_0 + o0_2 + o0_3 + rem_q = i0_0 + i0_2 + i0_3 + rem_p)
    (ho12 : o1_2 + o0_2 ≤ 1) (ho13 : o1_3 + o0_3 ≤ 1)
    (hi12 : i1_2 + i0_2 ≤ 1) (hi13 : i1_3 + i0_3 ≤ 1)
    (hsum1 : o1_0 + o1_1 + o1_2 + o1_3 + rem_p = i1_0 + i1_1 + i1_2 + i1_3 + rem_q)
    (hle1 : o1_0 + o1_1 + o1_2 + o1_3 + rem_p ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B
      (mulFourDQ (mulOneDPQ (mkPow33 B) base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
          o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3) i0_2 i0_3 dp2 dp3 acc)
      (fun s => F s + ∑ dq2 : Fin 2, ∑ dq3 : Fin 2,
        dpqSpec base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
          o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2.1 dq3.1 s) := by
  unfold mulFourDQ
  set f := mulOneDPQ (mkPow33 B) base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3
  let g (dq2 dq3 : ℕ) (s : Fin 262) :=
    dpqSpec base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
      o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2 dq3 s
  have h0 : Vec8.Models B (f dp2 dp3 0 0 acc) (fun s => F s + g 0 0 s) :=
    mulOneDPQ_models B base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
      o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 0 0
      ho02 ho03 hi02 hi03 ho00 hi00 hrp hrq hsum0 ho12 ho13 hi12 hi13 hsum1 hle1 acc F hacc
  set a0 := f dp2 dp3 0 0 acc
  have h1 : Vec8.Models B (if i0_3 > 0 then f dp2 dp3 0 1 a0 else a0) (fun s => F s + g 0 0 s + g 0 1 s) := by
    by_cases h : i0_3 > 0
    · simp only [h, ↓reduceIte]
      exact mulOneDPQ_models B base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
        o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 0 1
        ho02 ho03 hi02 hi03 ho00 hi00 hrp hrq hsum0 ho12 ho13 hi12 hi13 hsum1 hle1 a0 _ h0
    · simp only [h, ↓reduceIte]
      have hz : i0_3 = 0 := by omega
      have hzero : ∀ s, g 0 1 s = 0 := fun s => by subst hz; exact dpqSpec_eq_zero_of_i03 ..
      simp only [hzero, add_zero]; exact h0
  set a1 := if i0_3 > 0 then f dp2 dp3 0 1 a0 else a0
  have h2 : Vec8.Models B (if i0_2 > 0 then f dp2 dp3 1 0 a1 else a1) (fun s => F s + g 0 0 s + g 0 1 s + g 1 0 s) := by
    by_cases h : i0_2 > 0
    · simp only [h, ↓reduceIte]
      exact mulOneDPQ_models B base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
        o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 1 0
        ho02 ho03 hi02 hi03 ho00 hi00 hrp hrq hsum0 ho12 ho13 hi12 hi13 hsum1 hle1 a1 _ h1
    · simp only [h, ↓reduceIte]
      have hz : i0_2 = 0 := by omega
      have hzero : ∀ s, g 1 0 s = 0 := fun s => by subst hz; exact dpqSpec_eq_zero_of_i02 ..
      simp only [hzero, add_zero]; exact h1
  set a2 := if i0_2 > 0 then f dp2 dp3 1 0 a1 else a1
  have h3 : Vec8.Models B (if i0_2 > 0 && i0_3 > 0 then f dp2 dp3 1 1 a2 else a2)
      (fun s => F s + g 0 0 s + g 0 1 s + g 1 0 s + g 1 1 s) := by
    by_cases h : (i0_2 > 0 && i0_3 > 0) = true
    · simp only [h, ↓reduceIte]
      exact mulOneDPQ_models B base w_loop rem_p rem_q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
        o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 1 1
        ho02 ho03 hi02 hi03 ho00 hi00 hrp hrq hsum0 ho12 ho13 hi12 hi13 hsum1 hle1 a2 _ h2
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h
      have hzero : ∀ s, g 1 1 s = 0 := fun s => by
        by_cases hi2 : i0_2 = 0
        · subst hi2; exact dpqSpec_eq_zero_of_i02 ..
        · have hi3 : i0_3 = 0 := by omega
          subst hi3; exact dpqSpec_eq_zero_of_i03 ..
      simp only [hzero, add_zero]; exact h2
  have heq : (fun s : Fin 262 => F s + g 0 0 s + g 0 1 s + g 1 0 s + g 1 1 s) =
      (fun s : Fin 262 => F s + ∑ dq2 : Fin 2, ∑ dq3 : Fin 2, g dq2.1 dq3.1 s) := by
    funext s; simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one]; omega
  rw [← heq]; exact h3

/-- Specification of one `r`-iteration of `mulLoopR`. -/
noncomputable def mulLoopRStepSpec (base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 r : ℕ) (s : Fin 262) : ℕ :=
  let w_loop := Nat.choose p r * Nat.choose q r * r.factorial * SymPowerComb.falling (d + k1 - 1) (e + r)
  ∑ dp2 : Fin 2, ∑ dp3 : Fin 2, ∑ dq2 : Fin 2, ∑ dq3 : Fin 2,
    dpqSpec base w_loop (p - r) (q - r) o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
      o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2.1 dp3.1 dq2.1 dq3.1 s

theorem mulLoopR_models (B base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 : ℕ)
    (ho02 : o0_2 ≤ 1) (ho03 : o0_3 ≤ 1) (hi02 : i0_2 ≤ 1) (hi03 : i0_3 ≤ 1)
    (ho00 : o0_0 ≤ 8) (hi00 : i0_0 ≤ 8) (hp : p ≤ 8) (hq : q ≤ 8)
    (hsum0 : o0_0 + o0_2 + o0_3 + q = i0_0 + i0_2 + i0_3 + p)
    (ho12 : o1_2 + o0_2 ≤ 1) (ho13 : o1_3 + o0_3 ≤ 1)
    (hi12 : i1_2 + i0_2 ≤ 1) (hi13 : i1_3 + i0_3 ≤ 1)
    (hsum1 : o1_0 + o1_1 + o1_2 + o1_3 + p = i1_0 + i1_1 + i1_2 + i1_3 + q)
    (hle1 : o1_0 + o1_1 + o1_2 + o1_3 + p ≤ 8) :
    ∀ (fuel r0 : ℕ) (_hr : r0 + fuel ≤ Nat.min p q + 1)
      (acc : Vec8) (F : Fin 262 → ℕ),
      Vec8.Models B acc F →
      Vec8.Models B (mulLoopR (mkPow33 B) base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
          o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 fuel r0 acc)
        (fun s => F s + ∑ idx ∈ Finset.range fuel,
          mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
            o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (r0 + idx) s)
  | 0, r0, _, acc, F, hacc => by
    rw [mulLoopR_zero]; simp only [Finset.range_zero, Finset.sum_empty, add_zero]; exact hacc
  | fuel + 1, r0, hr, acc, F, hacc => by
    rw [mulLoopR_succ]
    have hmin : r0 ≤ Nat.min p q := by
      have h1 : r0 + 1 ≤ r0 + (fuel + 1) := by omega
      exact Nat.le_of_succ_le_succ (le_trans h1 hr)
    have hrp : r0 ≤ p := le_trans hmin (Nat.min_le_left p q)
    have hrq : r0 ≤ q := le_trans hmin (Nat.min_le_right p q)
    have hw : comb8 p r0 * comb8 q r0 * fact8 r0 * LowDimK8.falling (d + k1 - 1) (e + r0) =
        Nat.choose p r0 * Nat.choose q r0 * r0.factorial * SymPowerComb.falling (d + k1 - 1) (e + r0) := by
      rw [comb8_eq p r0 (by omega), comb8_eq q r0 (by omega), fact8_eq r0 (by omega), falling_comb_eq]
    dsimp only
    rw [hw]
    set w_loop := Nat.choose p r0 * Nat.choose q r0 * r0.factorial * SymPowerComb.falling (d + k1 - 1) (e + r0)
    set f := mulOneDPQ (mkPow33 B) base w_loop (p - r0) (q - r0) o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
      o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3
    have hsum0' : o0_0 + o0_2 + o0_3 + (q - r0) = i0_0 + i0_2 + i0_3 + (p - r0) := by omega
    have hsum1' : o1_0 + o1_1 + o1_2 + o1_3 + (p - r0) = i1_0 + i1_1 + i1_2 + i1_3 + (q - r0) := by omega
    have hle1' : o1_0 + o1_1 + o1_2 + o1_3 + (p - r0) ≤ 8 := by omega
    let g4 (dp2 dp3 : ℕ) (s : Fin 262) :=
      ∑ dq2 : Fin 2, ∑ dq3 : Fin 2,
        dpqSpec base w_loop (p - r0) (q - r0) o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
          o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 dp2 dp3 dq2.1 dq3.1 s
    have h00 : Vec8.Models B (mulFourDQ f i0_2 i0_3 0 0 acc) (fun s => F s + g4 0 0 s) :=
      mulFourDQ_models B base w_loop (p - r0) (q - r0) o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
        o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 0 0
        ho02 ho03 hi02 hi03 ho00 hi00 (by omega) (by omega) hsum0' ho12 ho13 hi12 hi13 hsum1' hle1' acc F hacc
    set a0 := mulFourDQ f i0_2 i0_3 0 0 acc
    have h01 : Vec8.Models B (if o0_3 > 0 then mulFourDQ f i0_2 i0_3 0 1 a0 else a0)
        (fun s => F s + g4 0 0 s + g4 0 1 s) := by
      by_cases h : o0_3 > 0
      · simp only [h, ↓reduceIte]
        exact mulFourDQ_models B base w_loop (p - r0) (q - r0) o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
          o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 0 1
          ho02 ho03 hi02 hi03 ho00 hi00 (by omega) (by omega) hsum0' ho12 ho13 hi12 hi13 hsum1' hle1' a0 _ h00
      · simp only [h, ↓reduceIte]
        have hz : o0_3 = 0 := by omega
        have hzero : ∀ s, g4 0 1 s = 0 := fun s => by
          dsimp only [g4]; subst hz; simp only [dpqSpec_eq_zero_of_o03, Finset.sum_const_zero]
        simp only [hzero, add_zero]; exact h00
    set a1 := if o0_3 > 0 then mulFourDQ f i0_2 i0_3 0 1 a0 else a0
    have h10 : Vec8.Models B (if o0_2 > 0 then mulFourDQ f i0_2 i0_3 1 0 a1 else a1)
        (fun s => F s + g4 0 0 s + g4 0 1 s + g4 1 0 s) := by
      by_cases h : o0_2 > 0
      · simp only [h, ↓reduceIte]
        exact mulFourDQ_models B base w_loop (p - r0) (q - r0) o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
          o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 1 0
          ho02 ho03 hi02 hi03 ho00 hi00 (by omega) (by omega) hsum0' ho12 ho13 hi12 hi13 hsum1' hle1' a1 _ h01
      · simp only [h, ↓reduceIte]
        have hz : o0_2 = 0 := by omega
        have hzero : ∀ s, g4 1 0 s = 0 := fun s => by
          dsimp only [g4]; subst hz; simp only [dpqSpec_eq_zero_of_o02, Finset.sum_const_zero]
        simp only [hzero, add_zero]; exact h01
    set a2 := if o0_2 > 0 then mulFourDQ f i0_2 i0_3 1 0 a1 else a1
    have h11 : Vec8.Models B (if o0_2 > 0 && o0_3 > 0 then mulFourDQ f i0_2 i0_3 1 1 a2 else a2)
        (fun s => F s + g4 0 0 s + g4 0 1 s + g4 1 0 s + g4 1 1 s) := by
      by_cases h : (o0_2 > 0 && o0_3 > 0) = true
      · simp only [h, ↓reduceIte]
        exact mulFourDQ_models B base w_loop (p - r0) (q - r0) o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
          o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 1 1
          ho02 ho03 hi02 hi03 ho00 hi00 (by omega) (by omega) hsum0' ho12 ho13 hi12 hi13 hsum1' hle1' a2 _ h10
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_lt] at h
        have hzero : ∀ s, g4 1 1 s = 0 := fun s => by
          dsimp only [g4]
          by_cases ho2 : o0_2 = 0
          · subst ho2; simp only [dpqSpec_eq_zero_of_o02, Finset.sum_const_zero]
          · have ho3 : o0_3 = 0 := by omega
            subst ho3; simp only [dpqSpec_eq_zero_of_o03, Finset.sum_const_zero]
        simp only [hzero, add_zero]; exact h10
    set a3 := if o0_2 > 0 && o0_3 > 0 then mulFourDQ f i0_2 i0_3 1 1 a2 else a2
    have hstep : Vec8.Models B a3 (fun s => F s + mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
        o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 r0 s) := by
      have heq : (fun s : Fin 262 => F s + g4 0 0 s + g4 0 1 s + g4 1 0 s + g4 1 1 s) =
          (fun s : Fin 262 => F s + mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
            o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 r0 s) := by
        funext s; unfold mulLoopRStepSpec; dsimp only [g4, w_loop]
        simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.add_assoc]
      rw [← heq]; exact h11
    have ih := mulLoopR_models B base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
      o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3
      ho02 ho03 hi02 hi03 ho00 hi00 hp hq hsum0 ho12 ho13 hi12 hi13 hsum1 hle1
      fuel (r0 + 1) (by omega) a3 _ hstep
    have heq_sum : (fun s : Fin 262 =>
        (F s + mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
          o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 r0 s) +
        ∑ idx ∈ Finset.range fuel,
          mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
            o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (r0 + 1 + idx) s) =
      (fun s : Fin 262 =>
        F s + ∑ idx ∈ Finset.range (fuel + 1),
          mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
            o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (r0 + idx) s) := by
      funext s
      rw [Finset.sum_range_succ']
      have hcomm : (∑ idx ∈ Finset.range fuel,
          mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
            o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (r0 + (idx + 1)) s) =
        ∑ idx ∈ Finset.range fuel,
          mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
            o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (r0 + 1 + idx) s :=
        Finset.sum_congr rfl fun idx _ =>
          congrArg (fun x => mulLoopRStepSpec base d k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
            o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 x s) (by omega)
      rw [hcomm, Nat.add_zero r0, Nat.add_comm (∑ idx ∈ Finset.range fuel, _), ← Nat.add_assoc]
    rw [← heq_sum]; exact ih

end Entanglement.LowDimK8
