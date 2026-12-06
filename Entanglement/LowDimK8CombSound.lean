/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Contract
import Entanglement.LowDimK8Vec8Sound

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

/-!
# Soundness of `mulClosedFormVec` & Multiplication Law Bridge (`d = 4, k = 8`)

Proves that the fast closed-form accumulator `mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4`
in `LowDimK8Comb.lean` models the exact natural-number structure constants `mulClosedFormCoeff a b`
of `T8 a * T8 b`, with every coefficient strictly below `B40 = 2^40`.

Main exports:
1. `T8_mul_eq_closedForm`: exact expansion of `T8 a * T8 b` in terms of `mulClosedFormCoeff a b`.
2. `mulClosedFormCoeff_lt_B40`: universal non-overflow bound `mulClosedFormCoeff a b s < B40`.
3. `mulClosedFormVec_models`: `Vec8.Models B40 (mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4) (mulClosedFormCoeff a b)`.
4. `T8_mul_of_vec8_eq`: lifts any kernel-checked `mulClosedFormVec = unpackToVec8` equality
   directly to the complex matrix multiplication identity for `T8 a * T8 b`.
-/

open scoped Matrix BigOperators

namespace Entanglement.LowDimK8

open Entanglement.SymPower Entanglement.SymPowerComb

/-! ### 1. Basic Arithmetic & `T8_mul_eq_closedForm` -/

lemma fact8_eq (n : ℕ) (hn : n ≤ 9) : fact8 n = n.factorial := by
  interval_cases n <;> decide

lemma comb8_eq (n k : ℕ) (hn : n ≤ 9) : comb8 n k = Nat.choose n k := by
  by_cases hk : k ≤ n
  · interval_cases n <;> interval_cases k <;> decide
  · have hgt : k > n := by omega
    simp [comb8, hgt, Nat.choose_eq_zero_of_lt hgt]

lemma falling_comb_eq (x m : ℕ) : LowDimK8.falling x m = SymPowerComb.falling x m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [LowDimK8.falling, SymPowerComb.falling, ih]

lemma pow16Fast_eq (i j : Fin 4) : pow16Fast (4 * i.1 + j.1) = 16 ^ (4 * i.1 + j.1) := by
  fin_cases i <;> fin_cases j <;> decide

/-- Exact natural-number structure constant of `T8 a * T8 b` on orbit `s : Fin 262`,
before dividing by `(8!)^2`. -/
noncomputable def mulClosedFormCoeff (a b s : Fin 262) : ℕ :=
  ∑ p0 : Equiv.Perm (Fin 8),
    let π₂' := rep8 b * embedH 8 p0 1
    SymPowerComb.falling 11 (bridgeCount 8 (rep8 a) π₂') *
    (Finset.univ.filter fun q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) π₂')) =>
      s.1 = matIdx (packMat4Fun (fun i j => cmat (block4 8) (block4 8) (reducedPerm 8 (rep8 a) π₂' q) j i))).card

/-- **Exact Matrix Multiplication Formula for `T8`**:
`T8 a * T8 b = (1 / (8!)^2) • ∑ s, mulClosedFormCoeff a b s • T8 s`. -/
theorem T8_mul_eq_closedForm (a b : Fin 262) :
    T8 a * T8 b =
    ((((1 : ℚ) / ((Nat.factorial 8 : ℚ) * (Nat.factorial 8 : ℚ))) : ℂ)) •
      ∑ s : Fin 262, ((mulClosedFormCoeff a b s : ℕ) : ℂ) • T8 s := by
  classical
  change symOp 8 4 1 (rep8 a) * symOp 8 4 1 (rep8 b) = _
  rw [symOp_mul_eq_sum_H 8 4 1 1 (rep8 a) (rep8 b)]
  simp only [mul_one]
  have hsc1 : (((1 : ℚ) / ((Nat.factorial 8 : ℚ) * (Nat.factorial 8 : ℚ)) : ℚ) : ℂ) =
      (1 : ℂ) / ((Nat.factorial 8 : ℂ) * (Nat.factorial 8 : ℂ)) := by push_cast; rfl
  have hsc2 : (((1 : ℚ) : ℂ) / ((((Nat.factorial 8 : ℚ) : ℂ)) * (((Nat.factorial 8 : ℚ) : ℂ)))) =
      (1 : ℂ) / ((Nat.factorial 8 : ℂ) * (Nat.factorial 8 : ℂ)) := by push_cast; rfl
  rw [hsc1, hsc2]
  apply congrArg (((1 : ℂ) / ((Nat.factorial 8 : ℂ) * (Nat.factorial 8 : ℂ))) • ·)
  rw [Fintype.sum_prod_type]
  have hinner : ∀ p0 : Equiv.Perm (Fin 8),
      ∑ p1 : Equiv.Perm (Fin 8),
        symProj 8 4 * (wbOp (d := 4) (symDual 8) (rep8 a) *
          (wbOp (d := 4) (symDual 8) (embedH 8 p0 p1) * wbOp (d := 4) (symDual 8) (rep8 b))) *
        symProj 8 4 =
      ∑ s : Fin 262,
        (((SymPowerComb.falling 11 (bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1)) *
          (Finset.univ.filter fun q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1))) =>
            s.1 = matIdx (packMat4Fun (fun i j =>
              cmat (block4 8) (block4 8) (reducedPerm 8 (rep8 a) (rep8 b * embedH 8 p0 1) q) j i))).card : ℕ) : ℂ)) • T8 s := by
    intro p0
    rw [sum_p1_symOp_eq 8 4 (rep8 a) (rep8 b) p0]
    let π₂' := rep8 b * embedH 8 p0 1
    let g : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) π₂')) → Fin 262 :=
      fun q => ⟨matIdx (packMat4Fun (fun i j => cmat (block4 8) (block4 8) (reducedPerm 8 (rep8 a) π₂' q) j i)),
        matIdx_lt_262 _⟩
    have hq_eq : ∀ q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) π₂')),
        symOp 8 4 1 (reducedPerm 8 (rep8 a) π₂' q) = T8 (g q) := fun q =>
      symOp_eq_T8_matIdx (reducedPerm 8 (rep8 a) π₂' q)
    rw [Finset.sum_congr rfl fun q _ => hq_eq q]
    rw [← Finset.sum_fiberwise_of_maps_to (g := g) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _), Finset.smul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hfilt : (Finset.univ.filter fun q => g q = s) =
        (Finset.univ.filter fun q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) π₂')) =>
          s.1 = matIdx (packMat4Fun (fun i j =>
            cmat (block4 8) (block4 8) (reducedPerm 8 (rep8 a) π₂' q) j i))) := by
      ext q; simp [g, Fin.ext_iff, eq_comm]
    have hsum_const : ∑ q ∈ Finset.univ.filter (fun q => g q = s), T8 (g q) =
        ((Finset.univ.filter (fun q => g q = s)).card : ℂ) • T8 s := by
      rw [← Finset.sum_congr rfl (fun q hq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rw [hq])]
      rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum_const, hfilt, smul_smul]
    push_cast; rfl
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  unfold mulClosedFormCoeff
  rw [Nat.cast_sum]

private lemma falling_mul_fact_le (b : ℕ) (hb : b ≤ 8) :
    SymPowerComb.falling 11 b * (8 - b).factorial ≤ 6652800 := by
  interval_cases b <;> decide

/-- Universal `B40 = 2^40` non-overflow bound for every structure constant. -/
theorem mulClosedFormCoeff_lt_B40 (a b s : Fin 262) : mulClosedFormCoeff a b s < B40 := by
  classical
  unfold mulClosedFormCoeff
  have hle : ∀ p0 : Equiv.Perm (Fin 8),
      SymPowerComb.falling 11 (bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1)) *
      (Finset.univ.filter fun q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1))) =>
        s.1 = matIdx (packMat4Fun (fun i j =>
          cmat (block4 8) (block4 8) (reducedPerm 8 (rep8 a) (rep8 b * embedH 8 p0 1) q) j i))).card ≤
      6652800 := by
    intro p0
    let br := bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1)
    have hbr : br ≤ 8 := bridgeCount_le 8 (rep8 a) (rep8 b * embedH 8 p0 1)
    have hcard : (Finset.univ.filter fun q : Equiv.Perm (Fin (8 - br)) =>
        s.1 = matIdx (packMat4Fun (fun i j =>
          cmat (block4 8) (block4 8) (reducedPerm 8 (rep8 a) (rep8 b * embedH 8 p0 1) q) j i))).card ≤
        (8 - br).factorial := by
      calc _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin (8 - br)))).card := Finset.card_filter_le _ _
        _ = Fintype.card (Equiv.Perm (Fin (8 - br))) := rfl
        _ = (8 - br).factorial := by rw [Fintype.card_perm, Fintype.card_fin]
    exact (Nat.mul_le_mul_left _ hcard).trans (falling_mul_fact_le br hbr)
  have hsum : (∑ p0 : Equiv.Perm (Fin 8),
      SymPowerComb.falling 11 (bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1)) *
      (Finset.univ.filter fun q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1))) =>
        s.1 = matIdx (packMat4Fun (fun i j =>
          cmat (block4 8) (block4 8) (reducedPerm 8 (rep8 a) (rep8 b * embedH 8 p0 1) q) j i))).card) ≤
      (8 : ℕ).factorial * 6652800 := by
    calc _ ≤ ∑ _p0 : Equiv.Perm (Fin 8), 6652800 := Finset.sum_le_sum (fun p0 _ => hle p0)
      _ = Fintype.card (Equiv.Perm (Fin 8)) * 6652800 := by simp
      _ = (8 : ℕ).factorial * 6652800 := by rw [Fintype.card_perm, Fintype.card_fin]
  have hlt : (8 : ℕ).factorial * 6652800 < B40 := by decide
  exact lt_of_le_of_lt hsum hlt

/-! ### 2. Exact Contingency-Matrix Fiber Existence & Count -/

/-- Any `4 × 4` matrix `M` with row sums `|f⁻¹ i|` and column sums `|g⁻¹ j|` is realized
by some bijection `e₀ : α ≃ β` (`cmat f g e₀ j i = M i j`). -/
theorem exists_equiv_of_cmat {α β : Type*} [Fintype α] [Fintype β]
    (f : α → Fin 4) (g : β → Fin 4) (M : Fin 4 → Fin 4 → ℕ)
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, M i j = Fintype.card { x : α // f x = i })
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, M i j = Fintype.card { y : β // g y = j }) :
    ∃ e₀ : α ≃ β, ∀ i j : Fin 4, cmat f g e₀ j i = M i j := by
  classical
  let eA_fib : ∀ i : Fin 4, { x : α // f x = i } ≃ Σ j : Fin 4, Fin (M i j) := fun i =>
    Fintype.equivOfCardEq (by simp [hrow i])
  let eB_fib : ∀ j : Fin 4, { y : β // g y = j } ≃ Σ i : Fin 4, Fin (M i j) := fun j =>
    Fintype.equivOfCardEq (by simp [hcol j])
  let eA : α ≃ Σ i : Fin 4, Σ j : Fin 4, Fin (M i j) :=
    (Equiv.sigmaFiberEquiv f).symm.trans (Equiv.sigmaCongrRight eA_fib)
  let eB : β ≃ Σ j : Fin 4, Σ i : Fin 4, Fin (M i j) :=
    (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight eB_fib)
  let eMid : (Σ i : Fin 4, Σ j : Fin 4, Fin (M i j)) ≃ (Σ j : Fin 4, Σ i : Fin 4, Fin (M i j)) :=
    { toFun := fun ⟨i, j, t⟩ => ⟨j, i, t⟩
      invFun := fun ⟨j, i, t⟩ => ⟨i, j, t⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let e₀ : α ≃ β := eA.trans (eMid.trans eB.symm)
  refine ⟨e₀, fun i j => ?_⟩
  have hfe : ∀ x : α, (eA x).1 = f x := fun x => rfl
  have hge : ∀ y : β, (eB y).1 = g y := fun y => rfl
  have hge0 : ∀ x : α, g (e₀ x) = (eA x).2.1 := fun x => by
    have h1 := (hge (e₀ x)).symm
    have h2 : eB (e₀ x) = eMid (eA x) := by simp [e₀]
    rw [h2] at h1; exact h1
  have hsigma : ∀ (z : (a : Fin 4) × (b : Fin 4) × Fin (M a b)) (h1 : z.1 = i) (h2 : z.2.1 = j),
      (⟨i, ⟨j, h2 ▸ h1 ▸ z.2.2⟩⟩ : (a : Fin 4) × (b : Fin 4) × Fin (M a b)) = z := by
    rintro ⟨a, b, t⟩ rfl rfl; rfl
  have hbij : { x : α // f x = i ∧ g (e₀ x) = j } ≃ Fin (M i j) :=
    { toFun := fun ⟨x, hx1, hx2⟩ =>
        have h1 : (eA x).1 = i := (hfe x).trans hx1
        have h2 : (eA x).2.1 = j := (hge0 x).symm.trans hx2
        h2 ▸ h1 ▸ (eA x).2.2
      invFun := fun t =>
        ⟨eA.symm ⟨i, j, t⟩,
          by have := hfe (eA.symm ⟨i, j, t⟩); rw [Equiv.apply_symm_apply] at this; exact this.symm,
          by rw [hge0, Equiv.apply_symm_apply]⟩
      left_inv := fun ⟨x, hx1, hx2⟩ => by
        apply Subtype.ext
        apply eA.injective
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact hsigma (eA x) ((hfe x).trans hx1) ((hge0 x).symm.trans hx2)
      right_inv := fun t => by
        dsimp only
        have hz : eA (eA.symm ⟨i, j, t⟩) = ⟨i, j, t⟩ := Equiv.apply_symm_apply eA ⟨i, j, t⟩
        have h1 : (⟨i, ⟨j, _⟩⟩ : (a : Fin 4) × (b : Fin 4) × Fin (M a b)) = ⟨i, j, t⟩ :=
          (hsigma (eA (eA.symm ⟨i, j, t⟩)) (by rw [hz]) (by rw [hz])).trans hz
        exact eq_of_heq (Sigma.mk.inj_iff.mp (eq_of_heq (Sigma.mk.inj_iff.mp h1).2)).2 }
  unfold cmat
  rw [← Fintype.card_subtype]
  exact (Fintype.card_congr hbij).trans (Fintype.card_fin (M i j))

/-- Exact fiber count for any valid `4 × 4` contingency matrix `M`. -/
theorem card_equiv_cmat_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : α → Fin 4) (g : β → Fin 4) (M : Fin 4 → Fin 4 → ℕ)
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, M i j = Fintype.card { x : α // f x = i })
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, M i j = Fintype.card { y : β // g y = j }) :
    Fintype.card { e : α ≃ β // ∀ i j : Fin 4, cmat f g e j i = M i j } *
      (∏ i : Fin 4, ∏ j : Fin 4, (M i j).factorial) =
    (∏ j : Fin 4, (Fintype.card { y : β // g y = j }).factorial) *
      (∏ i : Fin 4, (Fintype.card { x : α // f x = i }).factorial) := by
  classical
  obtain ⟨e₀, he₀⟩ := exists_equiv_of_cmat f g M hrow hcol
  have hthm := card_equiv_cmat_mul_fact f g e₀
  have hcard : Fintype.card { e : α ≃ β // ∀ i j : Fin 4, cmat f g e j i = M i j } =
      Fintype.card { e : α ≃ β // cmat f g e = cmat f g e₀ } := by
    refine Fintype.card_congr
      { toFun := fun ⟨e, he⟩ => ⟨e, by funext j i; exact (he i j).trans (he₀ i j).symm⟩
        invFun := fun ⟨e, he⟩ => ⟨e, fun i j => by rw [he, he₀]⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  have hprod : (∏ i : Fin 4, ∏ j : Fin 4, (M i j).factorial) =
      (∏ i : Fin 4, ∏ j : Fin 4, (cmat f g e₀ i j).factorial) := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun i _ => ?_
    rw [he₀ i j]
  rw [hcard, hprod]
  exact hthm

/-! ### 3. Layer 1: `accM1` Soundness via `matSum` -/

/-- Valid `4 × 4` matrix predicate on `Fin 4 → Fin 4 → Fin 9` with row sums `c` and column sums `r`. -/
def isValidMat (c r : Fin 4 → ℕ) (M : Fin 4 → Fin 4 → Fin 9) : Prop :=
  (∀ i : Fin 4, ∑ j : Fin 4, (M i j).1 = c i) ∧
  (∀ j : Fin 4, ∑ i : Fin 4, (M i j).1 = r j)

/-- Finset of all valid `4 × 4` matrices with row sums `c` and column sums `r`. -/
noncomputable def validMatFinset (c r : Fin 4 → ℕ) : Finset (Fin 4 → Fin 4 → Fin 9) :=
  @Finset.filter _ (isValidMat c r) (Classical.decPred _) Finset.univ

@[simp] lemma mem_validMatFinset {c r : Fin 4 → ℕ} {M : Fin 4 → Fin 4 → Fin 9} :
    M ∈ validMatFinset c r ↔ isValidMat c r M := by
  simp [validMatFinset]

/-- Weighted sum over all valid `4 × 4` matrices with row sums `c` and column sums `r`. -/
noncomputable def matSum (fIdx : ℕ → ℕ) (wNum pmBase : ℕ) (c r : Fin 4 → ℕ) (s : Fin 262) : ℕ :=
  ∑ M ∈ validMatFinset c r,
    if s.1 = fIdx (pmBase + packMat4Fun (fun i j => (M i j).1)) then
      wNum / (∏ i : Fin 4, ∏ j : Fin 4, (M i j).1.factorial)
    else 0

lemma packMat4Fun_unit (i0 j0 : Fin 4) :
    packMat4Fun (fun i j => if i = i0 ∧ j = j0 then 1 else 0) = 16 ^ (4 * i0.1 + j0.1) := by
  unfold packMat4Fun
  rw [Finset.sum_eq_single i0]
  · rw [Finset.sum_eq_single j0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_univ j0) h
  · intro i _ hi
    exact Finset.sum_eq_zero fun j _ => by simp [hi]
  · intro h; exact absurd (Finset.mem_univ i0) h

private lemma matSum_zero_of_row_gt (fIdx : ℕ → ℕ) (wNum pmBase : ℕ) (c r : Fin 4 → ℕ)
    (h : ∑ i : Fin 4, c i ≠ ∑ j : Fin 4, r j) :
    matSum fIdx wNum pmBase c r = fun _ => 0 := by
  funext s; unfold matSum
  have hempty : validMatFinset c r = ∅ := by
    ext M; simp only [mem_validMatFinset, Finset.notMem_empty, iff_false]
    rintro ⟨hrow, hcol⟩
    apply h
    calc ∑ i : Fin 4, c i = ∑ i : Fin 4, ∑ j : Fin 4, (M i j).1 := Finset.sum_congr rfl fun i _ => (hrow i).symm
      _ = ∑ j : Fin 4, ∑ i : Fin 4, (M i j).1 := Finset.sum_comm
      _ = ∑ j : Fin 4, r j := Finset.sum_congr rfl fun j _ => hcol j
  rw [hempty, Finset.sum_empty]

/-- Helper: splitting `matSum` along a column `j0` with `r j0 = 1`. -/
private lemma matSum_split_col (fIdx : ℕ → ℕ) (wNum pmBase : ℕ) (c r : Fin 4 → ℕ) (j0 : Fin 4)
    (hrj0 : r j0 = 1) :
    matSum fIdx wNum pmBase c r = fun s =>
      ∑ i0 : Fin 4,
        if 0 < c i0 then
          matSum fIdx wNum (pmBase + 16 ^ (4 * i0.1 + j0.1))
            (Function.update c i0 (c i0 - 1)) (Function.update r j0 0) s
        else 0 := by
  classical
  funext s
  unfold matSum
  -- Partition `filter (isValidMat c r)` by the unique row `i0` with `(M i0 j0).1 = 1`
  have huniq : ∀ M : Fin 4 → Fin 4 → Fin 9, isValidMat c r M →
      ∃! i0 : Fin 4, (M i0 j0).1 = 1 := by
    intro M ⟨_, hcol⟩
    have hsum : ∑ i : Fin 4, (M i j0).1 = 1 := (hcol j0).trans hrj0
    have hex : ∃ i0 : Fin 4, (M i0 j0).1 ≠ 0 := by
      by_contra hall; push Not at hall
      simp [hall] at hsum
    obtain ⟨i0, hi0⟩ := hex
    have hle : (M i0 j0).1 ≤ 1 := by
      have := Finset.single_le_sum (f := fun i : Fin 4 => (M i j0).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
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
            Finset.sum_congr rfl fun j hj => by
              have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
              simp [hne]
          rw [hrest]; omega
        · simp only [Function.update_of_ne hi, hi, false_and, ↓reduceIte]
          exact hMval.1 i
      · by_cases hj : j = j0
        · subst j
          simp only [Function.update_self]
          exact Finset.sum_eq_zero fun i _ => by
            by_cases hi : i = i0
            · simp [hi]
            · simp [hi, hzero i hi]
        · simp only [Function.update_of_ne hj, hj, and_false, ↓reduceIte]
          exact hMval.2 j
    · simp only [Finset.mem_filter, mem_validMatFinset] at hM₁ hM₂
      have h1_1 : (M₁ i0 j0).1 = 1 := by rw [← hM₁.2]; exact hrowOf M₁ hM₁.1
      have h1_2 : (M₂ i0 j0).1 = 1 := by rw [← hM₂.2]; exact hrowOf M₂ hM₂.1
      funext i j
      by_cases hij : i = i0 ∧ j = j0
      · rcases hij with ⟨rfl, rfl⟩; exact Fin.ext (h1_1.trans h1_2.symm)
      · have := congr_fun (congr_fun heq i) j
        simpa [hij] using this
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
          · have hsum := hM'.1 i; simp only [Function.update_of_ne hi] at hsum
            simpa [M, hi] using hsum
        · by_cases hj : j = j0
          · subst j
            rw [hrj0, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
            have hrest : ∑ i ∈ Finset.univ.erase i0, (M i j0).1 = 0 :=
              Finset.sum_eq_zero fun i hi => by simp [M, (Finset.mem_erase.mp hi).1, hM'0 i]
            rw [hrest, add_zero]; simp [M]
          · have hsum := hM'.2 j; simp only [Function.update_of_ne hj] at hsum
            simpa [M, hj] using hsum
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
      have hpm : pmBase + packMat4Fun (fun i j => (M i j).1) =
          pmBase + 16 ^ (4 * i0.1 + j0.1) +
          packMat4Fun (fun i j => (if i = i0 ∧ j = j0 then (⟨0, by omega⟩ : Fin 9) else M i j).1) := by
        have hadd : (fun i j : Fin 4 => (M i j).1) =
            (fun i j : Fin 4 => (if i = i0 ∧ j = j0 then 1 else 0) +
              (if i = i0 ∧ j = j0 then (⟨0, by omega⟩ : Fin 9) else M i j).1) := by
          funext i j; by_cases hij : i = i0 ∧ j = j0
          · rcases hij with ⟨rfl, rfl⟩; simp [h1]
          · simp [hij]
        rw [hadd, packMat4Fun_add, packMat4Fun_unit, Nat.add_assoc]
      have hfact : (∏ i : Fin 4, ∏ j : Fin 4, (M i j).1.factorial) =
          (∏ i : Fin 4, ∏ j : Fin 4, (if i = i0 ∧ j = j0 then (⟨0, by omega⟩ : Fin 9) else M i j).1.factorial) := by
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        by_cases hij : i = i0 ∧ j = j0
        · rcases hij with ⟨rfl, rfl⟩; simp [h1]
        · simp [hij]
      rw [hpm, hfact]
  · simp only [hci0, ↓reduceIte]
    have hci0_eq : c i0 = 0 := by omega
    have hempty : (validMatFinset c r).filter (fun M => rowOf M = i0) = ∅ := by
      ext M; simp only [Finset.mem_filter, mem_validMatFinset, Finset.notMem_empty, iff_false]
      rintro ⟨hMval, hrowEq⟩
      have h1 : (M i0 j0).1 = 1 := by rw [← hrowEq]; exact hrowOf M hMval
      have hsum : ∑ j : Fin 4, (M i0 j).1 = 0 := (hMval.1 i0).trans hci0_eq
      have hle := Finset.single_le_sum (f := fun j : Fin 4 => (M i0 j).1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
      omega
    rw [hempty, Finset.sum_empty]

/-- Helper: splitting `matSum` along a row `i0` with `c i0 = 1`. -/
private lemma matSum_split_row (fIdx : ℕ → ℕ) (wNum pmBase : ℕ) (c r : Fin 4 → ℕ) (i0 : Fin 4)
    (hci0 : c i0 = 1) :
    matSum fIdx wNum pmBase c r = fun s =>
      ∑ j0 : Fin 4,
        if 0 < r j0 then
          matSum fIdx wNum (pmBase + 16 ^ (4 * i0.1 + j0.1))
            (Function.update c i0 0) (Function.update r j0 (r j0 - 1)) s
        else 0 := by
  classical
  -- Transpose symmetry: swap `i` and `j`!
  -- Actually direct proof is 40 lines, mirror of `matSum_split_col`, or via transpose!
  have huniq : ∀ M : Fin 4 → Fin 4 → Fin 9, isValidMat c r M →
      ∃! j0 : Fin 4, (M i0 j0).1 = 1 := by
    intro M ⟨hrow, _⟩
    have hsum : ∑ j : Fin 4, (M i0 j).1 = 1 := (hrow i0).trans hci0
    have hex : ∃ j0 : Fin 4, (M i0 j0).1 ≠ 0 := by
      by_contra hall; push Not at hall; simp [hall] at hsum
    obtain ⟨j0, hj0⟩ := hex
    have hle := Finset.single_le_sum (f := fun j : Fin 4 => (M i0 j).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0)
    have heq1 : (M i0 j0).1 = 1 := by omega
    refine ⟨j0, heq1, fun j hj => ?_⟩
    by_contra hne
    have h2 := Finset.add_le_sum (f := fun k : Fin 4 => (M i0 k).1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j) (Finset.mem_univ j0) hne
    omega
  let colOf : (Fin 4 → Fin 4 → Fin 9) → Fin 4 := fun M =>
    if (M i0 0).1 = 1 then 0 else if (M i0 1).1 = 1 then 1 else if (M i0 2).1 = 1 then 2 else 3
  have hcolOf : ∀ M, isValidMat c r M → (M i0 (colOf M)).1 = 1 := by
    intro M hM
    obtain ⟨j0, hj0, huniq'⟩ := huniq M hM
    have hcol_eq : colOf M = j0 := by
      unfold colOf
      by_cases h0 : (M i0 0).1 = 1
      · simp only [h0, ↓reduceIte]; exact huniq' 0 h0
      · by_cases h1 : (M i0 1).1 = 1
        · simp only [h0, h1, ↓reduceIte]; exact huniq' 1 h1
        · by_cases h2 : (M i0 2).1 = 1
          · simp only [h0, h1, h2, ↓reduceIte]; exact huniq' 2 h2
          · simp only [h0, h1, h2, ↓reduceIte]
            have h3 : j0 = 3 := by
              fin_cases j0
              · exact absurd hj0 h0
              · exact absurd hj0 h1
              · exact absurd hj0 h2
              · rfl
            exact h3.symm
    rw [hcol_eq]; exact hj0
  funext s
  unfold matSum
  rw [← Finset.sum_fiberwise_of_maps_to (g := colOf) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j0 _ => ?_
  by_cases hrj0 : 0 < r j0
  · simp only [hrj0, ↓reduceIte]
    refine Finset.sum_bij
      (fun M _ => fun i j => if i = i0 ∧ j = j0 then ⟨0, by omega⟩ else M i j)
      (fun M hM => ?_)
      (fun M₁ hM₁ M₂ hM₂ heq => ?_)
      (fun M' hM' => ?_)
      (fun M hM => ?_)
    · simp only [Finset.mem_filter, mem_validMatFinset] at hM ⊢
      obtain ⟨hMval, hcolEq⟩ := hM
      have h1 : (M i0 j0).1 = 1 := by rw [← hcolEq]; exact hcolOf M hMval
      have hzero : ∀ j : Fin 4, j ≠ j0 → (M i0 j).1 = 0 := by
        intro j hj
        have hsum : ∑ k : Fin 4, (M i0 k).1 = 1 := (hMval.1 i0).trans hci0
        have hle := Finset.add_le_sum (f := fun k : Fin 4 => (M i0 k).1) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j) (Finset.mem_univ j0) hj
        omega
      refine ⟨fun i => ?_, fun j => ?_⟩
      · by_cases hi : i = i0
        · subst i
          simp only [Function.update_self]
          exact Finset.sum_eq_zero fun j _ => by
            by_cases hj : j = j0
            · simp [hj]
            · simp [hj, hzero j hj]
        · simp only [Function.update_of_ne hi, hi, false_and, ↓reduceIte]
          exact hMval.1 i
      · by_cases hj : j = j0
        · subst j
          simp only [Function.update_self]
          have hsum := hMval.2 j0
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum ⊢
          simp only [and_true, ↓reduceIte, zero_add]
          have hrest : ∑ i ∈ Finset.univ.erase i0, ((if i = i0 then (⟨0, by omega⟩ : Fin 9) else M i j0).1) =
              ∑ i ∈ Finset.univ.erase i0, (M i j0).1 :=
            Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [hrest]; omega
        · simp only [Function.update_of_ne hj, hj, and_false, ↓reduceIte]
          exact hMval.2 j
    · simp only [Finset.mem_filter, mem_validMatFinset] at hM₁ hM₂
      have h1_1 : (M₁ i0 j0).1 = 1 := by rw [← hM₁.2]; exact hcolOf M₁ hM₁.1
      have h1_2 : (M₂ i0 j0).1 = 1 := by rw [← hM₂.2]; exact hcolOf M₂ hM₂.1
      funext i j
      by_cases hij : i = i0 ∧ j = j0
      · rcases hij with ⟨rfl, rfl⟩; exact Fin.ext (h1_1.trans h1_2.symm)
      · have := congr_fun (congr_fun heq i) j; simpa [hij] using this
    · simp only [mem_validMatFinset] at hM'
      let M : Fin 4 → Fin 4 → Fin 9 := fun i j => if i = i0 ∧ j = j0 then ⟨1, by omega⟩ else M' i j
      have hM'0 : ∀ j : Fin 4, (M' i0 j).1 = 0 := by
        intro j
        have hsum : ∑ k : Fin 4, (M' i0 k).1 = 0 := by simpa using hM'.1 i0
        exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun k => (M' i0 k).1)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum)
      have hMval : isValidMat c r M := by
        refine ⟨fun i => ?_, fun j => ?_⟩
        · by_cases hi : i = i0
          · subst i
            rw [hci0, ← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
            have hrest : ∑ j ∈ Finset.univ.erase j0, (M i0 j).1 = 0 :=
              Finset.sum_eq_zero fun j hj => by simp [M, (Finset.mem_erase.mp hj).1, hM'0 j]
            rw [hrest, add_zero]; simp [M]
          · have hsum := hM'.1 i; simp only [Function.update_of_ne hi] at hsum
            simpa [M, hi] using hsum
        · by_cases hj : j = j0
          · subst j
            have hsum := hM'.2 j0; simp only [Function.update_self] at hsum
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hsum ⊢
            have hrest : ∑ i ∈ Finset.univ.erase i0, (M i j0).1 = ∑ i ∈ Finset.univ.erase i0, (M' i j0).1 :=
              Finset.sum_congr rfl fun i hi => by simp [M, (Finset.mem_erase.mp hi).1]
            rw [hrest]; simp only [M, and_true, ↓reduceIte]; have := hM'0 j0; omega
          · have hsum := hM'.2 j; simp only [Function.update_of_ne hj] at hsum
            simpa [M, hj] using hsum
      have hcolM : colOf M = j0 := by
        obtain ⟨k, _, huniq'⟩ := huniq M hMval
        have hk : j0 = k := huniq' j0 (by simp [M])
        have hr := hcolOf M hMval
        exact (huniq' (colOf M) hr).trans hk.symm
      refine ⟨M, ?_, ?_⟩
      · simp only [Finset.mem_filter, mem_validMatFinset]; exact ⟨hMval, hcolM⟩
      · funext i j
        by_cases hij : i = i0 ∧ j = j0
        · rcases hij with ⟨hi, hj⟩; subst i; subst j; simp only [and_self, ↓reduceIte]; exact Fin.ext (hM'0 j0).symm
        · simp [M, hij]
    · simp only [Finset.mem_filter, mem_validMatFinset] at hM
      have h1 : (M i0 j0).1 = 1 := by rw [← hM.2]; exact hcolOf M hM.1
      have hpm : pmBase + packMat4Fun (fun i j => (M i j).1) =
          pmBase + 16 ^ (4 * i0.1 + j0.1) +
          packMat4Fun (fun i j => (if i = i0 ∧ j = j0 then (⟨0, by omega⟩ : Fin 9) else M i j).1) := by
        have hadd : (fun i j : Fin 4 => (M i j).1) =
            (fun i j : Fin 4 => (if i = i0 ∧ j = j0 then 1 else 0) +
              (if i = i0 ∧ j = j0 then (⟨0, by omega⟩ : Fin 9) else M i j).1) := by
          funext i j; by_cases hij : i = i0 ∧ j = j0
          · rcases hij with ⟨rfl, rfl⟩; simp [h1]
          · simp [hij]
        rw [hadd, packMat4Fun_add, packMat4Fun_unit, Nat.add_assoc]
      have hfact : (∏ i : Fin 4, ∏ j : Fin 4, (M i j).1.factorial) =
          (∏ i : Fin 4, ∏ j : Fin 4, (if i = i0 ∧ j = j0 then (⟨0, by omega⟩ : Fin 9) else M i j).1.factorial) := by
        refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
        by_cases hij : i = i0 ∧ j = j0
        · rcases hij with ⟨rfl, rfl⟩; simp [h1]
        · simp [hij]
      rw [hpm, hfact]
  · simp only [hrj0, ↓reduceIte]
    have hrj0_eq : r j0 = 0 := by omega
    have hempty : (validMatFinset c r).filter (fun M => colOf M = j0) = ∅ := by
      ext M; simp only [Finset.mem_filter, mem_validMatFinset, Finset.notMem_empty, iff_false]
      rintro ⟨hMval, hcolEq⟩
      have h1 : (M i0 j0).1 = 1 := by rw [← hcolEq]; exact hcolOf M hMval
      have hsum : ∑ i : Fin 4, (M i j0).1 = 0 := (hMval.2 j0).trans hrj0_eq
      have hle := Finset.single_le_sum (f := fun i : Fin 4 => (M i j0).1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      omega
    rw [hempty, Finset.sum_empty]

private def acc2x2Term (wOuter pmBase rr0 rr1 cc0 t : ℕ) (s : Fin 262) : ℕ :=
  if s.1 = matIdx (pmBase + t * sh00 + (rr0 - t) * sh01 + (cc0 - t) * sh10 + (rr1 - (cc0 - t)) * sh11)
  then wOuter / (fact8 t * fact8 (rr0 - t) * fact8 (cc0 - t) * fact8 (rr1 - (cc0 - t)))
  else 0

private lemma acc2x2_zero (pow : Pow33) (wOuter pmBase rr0 rr1 cc0 cc1 m00 : ℕ) (acc : Vec8) :
    acc2x2 pow wOuter pmBase rr0 rr1 cc0 cc1 0 m00 acc = acc := rfl

private lemma acc2x2_succ (pow : Pow33) (wOuter pmBase rr0 rr1 cc0 cc1 fuel m00 : ℕ) (acc : Vec8) :
    acc2x2 pow wOuter pmBase rr0 rr1 cc0 cc1 (fuel + 1) m00 acc =
    acc2x2 pow wOuter pmBase rr0 rr1 cc0 cc1 fuel (m00 + 1)
      (acc.addMat pow
        (pmBase + m00 * sh00 + (rr0 - m00) * sh01 + (cc0 - m00) * sh10 + (rr1 - (cc0 - m00)) * sh11)
        (wOuter / (fact8 m00 * fact8 (rr0 - m00) * fact8 (cc0 - m00) * fact8 (rr1 - (cc0 - m00))))) := by
  have h1 : ∀ (n : ℕ) (F : ∀ t, Nat.below (motive := fun _ => ℕ → Vec8 → Vec8) t → ℕ → Vec8 → Vec8),
      Nat.brecOn (motive := fun _ => ℕ → Vec8 → Vec8) (n + 1) F =
        F (n + 1) ⟨Nat.brecOn n F, (Nat.brecOn.go n F).2⟩ := fun _ _ => rfl
  have hacc : ∀ x m a, acc2x2 pow wOuter pmBase rr0 rr1 cc0 cc1 x m a =
      Nat.brecOn (motive := fun _ => ℕ → Vec8 → Vec8) x
        (acc2x2._f pow wOuter pmBase rr0 rr1 cc0 cc1) m a := by
    intro x m a; delta acc2x2; rfl
  rw [hacc (fuel + 1), h1]
  have h2 : ∀ (f : ℕ → Vec8 → Vec8) (b : Nat.below (motive := fun _ => ℕ → Vec8 → Vec8) fuel),
      acc2x2._f pow wOuter pmBase rr0 rr1 cc0 cc1 (fuel + 1) ⟨f, b⟩ m00 acc =
      f (m00 + 1) (acc.addMat pow
        (pmBase + m00 * sh00 + (rr0 - m00) * sh01 + (cc0 - m00) * sh10 + (rr1 - (cc0 - m00)) * sh11)
        (wOuter / (fact8 m00 * fact8 (rr0 - m00) * fact8 (cc0 - m00) * fact8 (rr1 - (cc0 - m00))))) :=
    fun _ _ => rfl
  rw [h2, ← hacc fuel]

private lemma acc2x2_models (B wOuter pmBase rr0 rr1 cc0 cc1 : ℕ) :
    ∀ (fuel m00 : ℕ) (acc : Vec8) (F : Fin 262 → ℕ),
      Vec8.Models B acc F →
      Vec8.Models B (acc2x2 (mkPow33 B) wOuter pmBase rr0 rr1 cc0 cc1 fuel m00 acc)
        (fun s => F s + ∑ t ∈ Finset.Ico m00 (m00 + fuel), acc2x2Term wOuter pmBase rr0 rr1 cc0 t s) := by
  intro fuel
  induction fuel with
  | zero =>
    intro m00 acc F hacc
    rw [acc2x2_zero]
    have h0 : (fun s : Fin 262 => F s + ∑ t ∈ Finset.Ico m00 (m00 + 0), acc2x2Term wOuter pmBase rr0 rr1 cc0 t s) = F := by
      funext s; simp
    rw [h0]; exact hacc
  | succ fuel ih =>
    intro m00 acc F hacc
    rw [acc2x2_succ]
    let pm0 := pmBase + m00 * sh00 + (rr0 - m00) * sh01 + (cc0 - m00) * sh10 + (rr1 - (cc0 - m00)) * sh11
    let w0 := wOuter / (fact8 m00 * fact8 (rr0 - m00) * fact8 (cc0 - m00) * fact8 (rr1 - (cc0 - m00)))
    let acc' := acc.addMat (mkPow33 B) pm0 w0
    have hstep : Vec8.Models B acc' (fun s => F s + acc2x2Term wOuter pmBase rr0 rr1 cc0 m00 s) :=
      Vec8.addMat_models B acc F pm0 w0 hacc
    have hih := ih (m00 + 1) acc' _ hstep
    have hico : Finset.Ico m00 (m00 + (fuel + 1)) = insert m00 (Finset.Ico (m00 + 1) (m00 + 1 + fuel)) := by
      ext t; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have heq : (fun s : Fin 262 => (F s + acc2x2Term wOuter pmBase rr0 rr1 cc0 m00 s) +
        ∑ t ∈ Finset.Ico (m00 + 1) (m00 + 1 + fuel), acc2x2Term wOuter pmBase rr0 rr1 cc0 t s) =
      (fun s : Fin 262 => F s + ∑ t ∈ Finset.Ico m00 (m00 + (fuel + 1)), acc2x2Term wOuter pmBase rr0 rr1 cc0 t s) := by
      funext s
      rw [hico, Finset.sum_insert (by simp), Nat.add_assoc]
    rw [← heq]
    exact hih

def vec4 (x0 x1 x2 x3 : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2 | ⟨3, _⟩ => x3

private lemma sum2x2_eq_matSum (fIdx : ℕ → ℕ) (wOuter pm rr0 rr1 cc0 cc1 : ℕ)
    (hsum : rr0 + rr1 = cc0 + cc1) (hle : rr0 + rr1 ≤ 8) (s : Fin 262) :
    let lo := if rr0 > cc1 then rr0 - cc1 else 0
    let hi := Nat.min rr0 cc0
    (∑ t ∈ Finset.Ico lo (lo + (hi - lo + 1)),
      let m01 := rr0 - t
      let m10 := cc0 - t
      let m11 := rr1 - m10
      let den := fact8 t * fact8 m01 * fact8 m10 * fact8 m11
      let pm' := pm + t * sh00 + m01 * sh01 + m10 * sh10 + m11 * sh11
      if s.1 = fIdx pm' then wOuter / den else 0) =
    matSum fIdx wOuter pm (vec4 cc0 cc1 0 0) (vec4 rr0 rr1 0 0) s := by
  intro lo hi
  have hlo_le_hi : lo ≤ hi := by simp only [lo, hi, Nat.min_def]; split_ifs <;> omega
  unfold matSum
  symm
  refine Finset.sum_bij (fun M _ => (M 0 0).1) (fun M hM => ?_) (fun M₁ hM₁ M₂ hM₂ heq => ?_)
    (fun t ht => ?_) (fun M hM => ?_)
  · rw [mem_validMatFinset] at hM
    have hr0 := hM.1 0; have hr1 := hM.1 1; have hr2 := hM.1 2; have hr3 := hM.1 3
    have hc0 := hM.2 0
    simp only [Fin.sum_univ_four, vec4] at hr0 hr1 hr2 hr3 hc0
    have h00_le_r0 : (M 0 0).1 ≤ rr0 := by linarith
    have h00_le_c0 : (M 0 0).1 ≤ cc0 := by linarith
    have h10_le_c1 : (M 1 0).1 ≤ cc1 := by linarith
    have h20 : (M 2 0).1 = 0 := by linarith
    have h30 : (M 3 0).1 = 0 := by linarith
    have hlo_le : lo ≤ (M 0 0).1 := by
      dsimp only [lo]; split_ifs
      · exact Nat.sub_le_of_le_add (by linarith)
      · exact Nat.zero_le _
    have hhi_ge : (M 0 0).1 ≤ hi := Nat.le_min.mpr ⟨h00_le_r0, h00_le_c0⟩
    rw [Finset.mem_Ico]
    have hhi_lt : hi < lo + (hi - lo + 1) := by
      rw [← Nat.add_assoc, Nat.add_sub_of_le hlo_le_hi]; exact Nat.lt_succ_self hi
    exact ⟨hlo_le, lt_of_le_of_lt hhi_ge hhi_lt⟩
  · rw [mem_validMatFinset] at hM₁ hM₂
    have hr0_1 := hM₁.1 0; have hr1_1 := hM₁.1 1; have hr2_1 := hM₁.1 2; have hr3_1 := hM₁.1 3
    have hc0_1 := hM₁.2 0; have hc1_1 := hM₁.2 1; have hc2_1 := hM₁.2 2; have hc3_1 := hM₁.2 3
    have hr0_2 := hM₂.1 0; have hr1_2 := hM₂.1 1; have hr2_2 := hM₂.1 2; have hr3_2 := hM₂.1 3
    have hc0_2 := hM₂.2 0; have hc1_2 := hM₂.2 1; have hc2_2 := hM₂.2 2; have hc3_2 := hM₂.2 3
    simp only [Fin.sum_univ_four, vec4] at hr0_1 hr1_1 hr2_1 hr3_1 hc0_1 hc1_1 hc2_1 hc3_1 hr0_2 hr1_2 hr2_2 hr3_2 hc0_2 hc1_2 hc2_2 hc3_2
    have h0 : (⟨0, by decide⟩ : Fin 4) = 0 := rfl
    have h1 : (⟨1, by decide⟩ : Fin 4) = 1 := rfl
    have h2 : (⟨2, by decide⟩ : Fin 4) = 2 := rfl
    have h3 : (⟨3, by decide⟩ : Fin 4) = 3 := rfl
    funext i j; apply Fin.ext
    fin_cases i <;> fin_cases j <;> simp only [h0, h1, h2, h3] <;> linarith
  · rw [Finset.mem_Ico] at ht
    have hlo' : rr0 - cc1 ≤ t := by have h1 := ht.1; dsimp only [lo] at h1; split_ifs at h1 <;> omega
    have hhi1 : t ≤ rr0 := le_trans (by omega : t ≤ hi) (Nat.min_le_left rr0 cc0)
    have hhi2 : t ≤ cc0 := le_trans (by omega : t ≤ hi) (Nat.min_le_right rr0 cc0)
    let M : Fin 4 → Fin 4 → Fin 9 := fun i j =>
      match i.1, j.1 with
      | 0, 0 => ⟨t, by omega⟩
      | 0, 1 => ⟨cc0 - t, by omega⟩
      | 1, 0 => ⟨rr0 - t, by omega⟩
      | 1, 1 => ⟨rr1 - (cc0 - t), by omega⟩
      | _, _ => ⟨0, by omega⟩
    refine ⟨M, ?_, rfl⟩
    rw [mem_validMatFinset]
    refine ⟨fun i => ?_, fun j => ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_four, M, vec4] <;> omega
    · fin_cases j <;> simp [Fin.sum_univ_four, M, vec4] <;> omega
  · rw [mem_validMatFinset] at hM
    have hr0 := hM.1 0; have hr1 := hM.1 1; have hr2 := hM.1 2; have hr3 := hM.1 3
    have hc0 := hM.2 0; have hc1 := hM.2 1; have hc2 := hM.2 2; have hc3 := hM.2 3
    simp only [Fin.sum_univ_four, vec4] at hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3
    have hz02 : (M 0 2).1 = 0 := by linarith
    have hz03 : (M 0 3).1 = 0 := by linarith
    have hz12 : (M 1 2).1 = 0 := by linarith
    have hz13 : (M 1 3).1 = 0 := by linarith
    have hz20 : (M 2 0).1 = 0 := by linarith
    have hz21 : (M 2 1).1 = 0 := by linarith
    have hz22 : (M 2 2).1 = 0 := by linarith
    have hz23 : (M 2 3).1 = 0 := by linarith
    have hz30 : (M 3 0).1 = 0 := by linarith
    have hz31 : (M 3 1).1 = 0 := by linarith
    have hz32 : (M 3 2).1 = 0 := by linarith
    have hz33 : (M 3 3).1 = 0 := by linarith
    have hm10 : (M 1 0).1 = rr0 - (M 0 0).1 := Nat.eq_sub_of_add_eq' (by linarith)
    have hm01 : (M 0 1).1 = cc0 - (M 0 0).1 := Nat.eq_sub_of_add_eq' (by linarith)
    have hm11 : (M 1 1).1 = rr1 - (cc0 - (M 0 0).1) := by
      rw [← hm01]; exact Nat.eq_sub_of_add_eq' (by linarith)
    have hf00 : fact8 (M 0 0).1 = (M 0 0).1.factorial := fact8_eq _ (le_of_lt (M 0 0).2)
    have hf10 : fact8 (rr0 - (M 0 0).1) = (rr0 - (M 0 0).1).factorial := fact8_eq _ (by rw [← hm10]; exact le_of_lt (M 1 0).2)
    have hf01 : fact8 (cc0 - (M 0 0).1) = (cc0 - (M 0 0).1).factorial := fact8_eq _ (by rw [← hm01]; exact le_of_lt (M 0 1).2)
    have hf11 : fact8 (rr1 - (cc0 - (M 0 0).1)) = (rr1 - (cc0 - (M 0 0).1)).factorial := fact8_eq _ (by rw [← hm11]; exact le_of_lt (M 1 1).2)
    have hpm_eq : pm + packMat4Fun (fun i j => (M i j).1) =
        pm + (M 0 0).1 * sh00 + (rr0 - (M 0 0).1) * sh01 + (cc0 - (M 0 0).1) * sh10 +
        (rr1 - (cc0 - (M 0 0).1)) * sh11 := by
      simp only [packMat4Fun, Fin.sum_univ_four, Fin.val_zero, Fin.val_one,
        hz02, hz03, hz12, hz13, hz20, hz21, hz22, hz23, hz30, hz31, hz32, hz33,
        zero_mul, add_zero, hm10, hm01, hm11, sh00, sh01, sh10, sh11]
      ring
    have hfact_eq : (∏ i : Fin 4, ∏ j : Fin 4, (M i j).1.factorial) =
        fact8 (M 0 0).1 * fact8 (rr0 - (M 0 0).1) * fact8 (cc0 - (M 0 0).1) *
        fact8 (rr1 - (cc0 - (M 0 0).1)) := by
      simp only [Fin.prod_univ_four, hz02, hz03, hz12, hz13, hz20, hz21, hz22, hz23, hz30, hz31, hz32, hz33,
        hm10, hm01, hm11, Nat.factorial_zero, mul_one, hf00, hf10, hf01, hf11]
      ring
    rw [hpm_eq, hfact_eq]

private lemma accM1Finish_models (B wOuter pm rr0 rr1 cc0 cc1 : ℕ)
    (hsum : rr0 + rr1 = cc0 + cc1) (hle : rr0 + rr1 ≤ 8) (acc : Vec8) (F : Fin 262 → ℕ)
    (hacc : Vec8.Models B acc F) :
    Vec8.Models B (accM1Finish (mkPow33 B) wOuter pm rr0 rr1 cc0 cc1 acc)
      (fun s => F s + matSum matIdx wOuter pm (vec4 cc0 cc1 0 0) (vec4 rr0 rr1 0 0) s) := by
  unfold accM1Finish
  dsimp only
  set lo := if rr0 > cc1 then rr0 - cc1 else 0
  set hi := Nat.min rr0 cc0
  have hlo_le_hi : lo ≤ hi := by simp only [lo, hi, Nat.min_def]; split_ifs <;> omega
  have hnot_gt : ¬ (lo > hi) := by omega
  simp only [hnot_gt, ↓reduceIte]
  have h2x2 := acc2x2_models B wOuter pm rr0 rr1 cc0 cc1 (hi - lo + 1) lo acc F hacc
  have heq : (fun s : Fin 262 => F s + ∑ t ∈ Finset.Ico lo (lo + (hi - lo + 1)), acc2x2Term wOuter pm rr0 rr1 cc0 t s) =
    (fun s : Fin 262 => F s + matSum matIdx wOuter pm (vec4 cc0 cc1 0 0) (vec4 rr0 rr1 0 0) s) := by
    funext s; exact congrArg (F s + ·) (sum2x2_eq_matSum matIdx wOuter pm rr0 rr1 cc0 cc1 hsum hle s)
  rw [← heq]
  exact h2x2

private lemma accM1C3_models (B wOuter pm rr0 rr1 cc0 cc1 c3 : ℕ)
    (hc3 : c3 ≤ 1) (hsum : rr0 + rr1 = cc0 + cc1 + c3) (hle : rr0 + rr1 ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B (accM1C3 (mkPow33 B) wOuter pm rr0 rr1 cc0 cc1 c3 acc)
      (fun s => F s + matSum matIdx wOuter pm (vec4 cc0 cc1 0 c3) (vec4 rr0 rr1 0 0) s) := by
  unfold accM1C3
  by_cases h0 : c3 = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    exact accM1Finish_models B wOuter pm rr0 rr1 cc0 cc1 (by omega) hle acc F hacc
  · have h1 : c3 = 1 := by omega
    subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hsplit := matSum_split_row matIdx wOuter pm (vec4 cc0 cc1 0 1) (vec4 rr0 rr1 0 0) 3 rfl
    have hupd_c : Function.update (vec4 cc0 cc1 0 1) 3 0 = vec4 cc0 cc1 0 0 := by
      funext i; fin_cases i <;> rfl
    have hupd_r0 : Function.update (vec4 rr0 rr1 0 0) 0 (rr0 - 1) = vec4 (rr0 - 1) rr1 0 0 := by
      funext j; fin_cases j <;> rfl
    have hupd_r1 : Function.update (vec4 rr0 rr1 0 0) 1 (rr1 - 1) = vec4 rr0 (rr1 - 1) 0 0 := by
      funext j; fin_cases j <;> rfl
    have hstep0 : Vec8.Models B
        (if rr0 > 0 then accM1Finish (mkPow33 B) wOuter (pm + sh03) (rr0 - 1) rr1 cc0 cc1 acc else acc)
        (fun s => F s + if 0 < rr0 then matSum matIdx wOuter (pm + sh03) (vec4 cc0 cc1 0 0) (vec4 (rr0 - 1) rr1 0 0) s else 0) := by
      by_cases hr0 : 0 < rr0
      · simp only [gt_iff_lt, hr0, ↓reduceIte]
        exact accM1Finish_models B wOuter (pm + sh03) (rr0 - 1) rr1 cc0 cc1 (by omega) (by omega) acc F hacc
      · simp only [gt_iff_lt, hr0, ↓reduceIte, add_zero]; exact hacc
    have hstep1 : Vec8.Models B
        (if rr1 > 0 then accM1Finish (mkPow33 B) wOuter (pm + sh13) rr0 (rr1 - 1) cc0 cc1
          (if rr0 > 0 then accM1Finish (mkPow33 B) wOuter (pm + sh03) (rr0 - 1) rr1 cc0 cc1 acc else acc)
        else (if rr0 > 0 then accM1Finish (mkPow33 B) wOuter (pm + sh03) (rr0 - 1) rr1 cc0 cc1 acc else acc))
        (fun s => (F s + if 0 < rr0 then matSum matIdx wOuter (pm + sh03) (vec4 cc0 cc1 0 0) (vec4 (rr0 - 1) rr1 0 0) s else 0) +
          if 0 < rr1 then matSum matIdx wOuter (pm + sh13) (vec4 cc0 cc1 0 0) (vec4 rr0 (rr1 - 1) 0 0) s else 0) := by
      by_cases hr1 : 0 < rr1
      · simp only [gt_iff_lt, hr1, ↓reduceIte]
        exact accM1Finish_models B wOuter (pm + sh13) rr0 (rr1 - 1) cc0 cc1 (by omega) (by omega) _ _ hstep0
      · simp only [gt_iff_lt, hr1, ↓reduceIte, add_zero]; exact hstep0
    have heq : (fun s : Fin 262 =>
        (F s + if 0 < rr0 then matSum matIdx wOuter (pm + sh03) (vec4 cc0 cc1 0 0) (vec4 (rr0 - 1) rr1 0 0) s else 0) +
        if 0 < rr1 then matSum matIdx wOuter (pm + sh13) (vec4 cc0 cc1 0 0) (vec4 rr0 (rr1 - 1) 0 0) s else 0) =
      (fun s : Fin 262 => F s + matSum matIdx wOuter pm (vec4 cc0 cc1 0 1) (vec4 rr0 rr1 0 0) s) := by
      funext s; rw [hsplit]; dsimp only; rw [Fin.sum_univ_four]
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [vec4, Fin.val_zero, Fin.val_one, h3, lt_self_iff_false, ↓reduceIte, add_zero,
        hupd_c, hupd_r0, hupd_r1]
      have hsh03 : (16 : ℕ) ^ (4 * 3 + 0) = sh03 := by decide
      have hsh13 : (16 : ℕ) ^ (4 * 3 + 1) = sh13 := by decide
      rw [hsh03, hsh13, Nat.add_assoc]
    exact heq ▸ hstep1

private lemma accM1C2_models (B wOuter pm rr0 rr1 cc0 cc1 c2 c3 : ℕ)
    (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1) (hsum : rr0 + rr1 = cc0 + cc1 + c2 + c3) (hle : rr0 + rr1 ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B (accM1C2 (mkPow33 B) wOuter pm rr0 rr1 cc0 cc1 c2 c3 acc)
      (fun s => F s + matSum matIdx wOuter pm (vec4 cc0 cc1 c2 c3) (vec4 rr0 rr1 0 0) s) := by
  unfold accM1C2
  by_cases h0 : c2 = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    exact accM1C3_models B wOuter pm rr0 rr1 cc0 cc1 c3 hc3 (by omega) hle acc F hacc
  · have h1 : c2 = 1 := by omega
    subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hsplit := matSum_split_row matIdx wOuter pm (vec4 cc0 cc1 1 c3) (vec4 rr0 rr1 0 0) 2 rfl
    have hupd_c : Function.update (vec4 cc0 cc1 1 c3) 2 0 = vec4 cc0 cc1 0 c3 := by
      funext i; fin_cases i <;> rfl
    have hupd_r0 : Function.update (vec4 rr0 rr1 0 0) 0 (rr0 - 1) = vec4 (rr0 - 1) rr1 0 0 := by
      funext j; fin_cases j <;> rfl
    have hupd_r1 : Function.update (vec4 rr0 rr1 0 0) 1 (rr1 - 1) = vec4 rr0 (rr1 - 1) 0 0 := by
      funext j; fin_cases j <;> rfl
    have hstep0 : Vec8.Models B
        (if rr0 > 0 then accM1C3 (mkPow33 B) wOuter (pm + sh02) (rr0 - 1) rr1 cc0 cc1 c3 acc else acc)
        (fun s => F s + if 0 < rr0 then matSum matIdx wOuter (pm + sh02) (vec4 cc0 cc1 0 c3) (vec4 (rr0 - 1) rr1 0 0) s else 0) := by
      by_cases hr0 : 0 < rr0
      · simp only [gt_iff_lt, hr0, ↓reduceIte]
        exact accM1C3_models B wOuter (pm + sh02) (rr0 - 1) rr1 cc0 cc1 c3 hc3 (by omega) (by omega) acc F hacc
      · simp only [gt_iff_lt, hr0, ↓reduceIte, add_zero]; exact hacc
    let a0 := if rr0 > 0 then accM1C3 (mkPow33 B) wOuter (pm + sh02) (rr0 - 1) rr1 cc0 cc1 c3 acc else acc
    have hstep1 : Vec8.Models B
        (if rr1 > 0 then accM1C3 (mkPow33 B) wOuter (pm + sh12) rr0 (rr1 - 1) cc0 cc1 c3 a0 else a0)
        (fun s => (F s + if 0 < rr0 then matSum matIdx wOuter (pm + sh02) (vec4 cc0 cc1 0 c3) (vec4 (rr0 - 1) rr1 0 0) s else 0) +
          if 0 < rr1 then matSum matIdx wOuter (pm + sh12) (vec4 cc0 cc1 0 c3) (vec4 rr0 (rr1 - 1) 0 0) s else 0) := by
      by_cases hr1 : 0 < rr1
      · simp only [gt_iff_lt, hr1, ↓reduceIte]
        exact accM1C3_models B wOuter (pm + sh12) rr0 (rr1 - 1) cc0 cc1 c3 hc3 (by omega) (by omega) _ _ hstep0
      · simp only [gt_iff_lt, hr1, ↓reduceIte, add_zero]; exact hstep0
    have heq : (fun s : Fin 262 =>
        (F s + if 0 < rr0 then matSum matIdx wOuter (pm + sh02) (vec4 cc0 cc1 0 c3) (vec4 (rr0 - 1) rr1 0 0) s else 0) +
        if 0 < rr1 then matSum matIdx wOuter (pm + sh12) (vec4 cc0 cc1 0 c3) (vec4 rr0 (rr1 - 1) 0 0) s else 0) =
      (fun s : Fin 262 => F s + matSum matIdx wOuter pm (vec4 cc0 cc1 1 c3) (vec4 rr0 rr1 0 0) s) := by
      funext s; rw [hsplit]; dsimp only; rw [Fin.sum_univ_four]
      simp only [vec4, Fin.val_zero, Fin.val_one, Fin.val_two, lt_self_iff_false, ↓reduceIte, add_zero,
        hupd_c, hupd_r0, hupd_r1]
      have hsh02 : (16 : ℕ) ^ (4 * 2 + 0) = sh02 := by decide
      have hsh12 : (16 : ℕ) ^ (4 * 2 + 1) = sh12 := by decide
      rw [hsh02, hsh12, Nat.add_assoc]
    exact heq ▸ hstep1

private lemma accM1R3_models (B wOuter pm r0 r1 r3 c0 c1 c2 c3 : ℕ)
    (hr3 : r3 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hsum : r0 + r1 + r3 = c0 + c1 + c2 + c3) (hle : r0 + r1 + r3 ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B (accM1R3 (mkPow33 B) wOuter pm r0 r1 r3 c0 c1 c2 c3 acc)
      (fun s => F s + matSum matIdx wOuter pm (vec4 c0 c1 c2 c3) (vec4 r0 r1 0 r3) s) := by
  unfold accM1R3
  by_cases h0 : r3 = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    exact accM1C2_models B wOuter pm r0 r1 c0 c1 c2 c3 hc2 hc3 (by omega) (by omega) acc F hacc
  · have h1 : r3 = 1 := by omega
    subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hsplit := matSum_split_col matIdx wOuter pm (vec4 c0 c1 c2 c3) (vec4 r0 r1 0 1) 3 rfl
    have hupd_r : Function.update (vec4 r0 r1 0 1) 3 0 = vec4 r0 r1 0 0 := by funext j; fin_cases j <;> rfl
    have hupd_c0 : Function.update (vec4 c0 c1 c2 c3) 0 (c0 - 1) = vec4 (c0 - 1) c1 c2 c3 := by funext i; fin_cases i <;> rfl
    have hupd_c1 : Function.update (vec4 c0 c1 c2 c3) 1 (c1 - 1) = vec4 c0 (c1 - 1) c2 c3 := by funext i; fin_cases i <;> rfl
    have hupd_c2 : Function.update (vec4 c0 c1 c2 c3) 2 (c2 - 1) = vec4 c0 c1 (c2 - 1) c3 := by funext i; fin_cases i <;> rfl
    have hupd_c3 : Function.update (vec4 c0 c1 c2 c3) 3 (c3 - 1) = vec4 c0 c1 c2 (c3 - 1) := by funext i; fin_cases i <;> rfl
    let a0 := if c0 > 0 then accM1C2 (mkPow33 B) wOuter (pm + sh30) r0 r1 (c0 - 1) c1 c2 c3 acc else acc
    let a1 := if c1 > 0 then accM1C2 (mkPow33 B) wOuter (pm + sh31) r0 r1 c0 (c1 - 1) c2 c3 a0 else a0
    let a2 := if c2 > 0 then accM1C2 (mkPow33 B) wOuter (pm + sh32) r0 r1 c0 c1 (c2 - 1) c3 a1 else a1
    let a3 := if c3 > 0 then accM1C2 (mkPow33 B) wOuter (pm + sh33) r0 r1 c0 c1 c2 (c3 - 1) a2 else a2
    have s0 : Vec8.Models B a0 (fun s => F s + if 0 < c0 then matSum matIdx wOuter (pm + sh30) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 0) s else 0) := by
      dsimp only [a0]; by_cases h : 0 < c0
      · simp only [gt_iff_lt, h, ↓reduceIte]; exact accM1C2_models B wOuter (pm + sh30) r0 r1 (c0 - 1) c1 c2 c3 hc2 hc3 (by omega) (by omega) acc F hacc
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact hacc
    have s1 : Vec8.Models B a1 (fun s => (F s + if 0 < c0 then matSum matIdx wOuter (pm + sh30) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 0) s else 0) +
        if 0 < c1 then matSum matIdx wOuter (pm + sh31) (vec4 c0 (c1 - 1) c2 c3) (vec4 r0 r1 0 0) s else 0) := by
      dsimp only [a1]; by_cases h : 0 < c1
      · simp only [gt_iff_lt, h, ↓reduceIte]; exact accM1C2_models B wOuter (pm + sh31) r0 r1 c0 (c1 - 1) c2 c3 hc2 hc3 (by omega) (by omega) a0 _ s0
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s0
    have s2 : Vec8.Models B a2 (fun s => ((F s + if 0 < c0 then matSum matIdx wOuter (pm + sh30) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 0) s else 0) +
        if 0 < c1 then matSum matIdx wOuter (pm + sh31) (vec4 c0 (c1 - 1) c2 c3) (vec4 r0 r1 0 0) s else 0) +
        if 0 < c2 then matSum matIdx wOuter (pm + sh32) (vec4 c0 c1 (c2 - 1) c3) (vec4 r0 r1 0 0) s else 0) := by
      dsimp only [a2]; by_cases h : 0 < c2
      · simp only [gt_iff_lt, h, ↓reduceIte]; exact accM1C2_models B wOuter (pm + sh32) r0 r1 c0 c1 (c2 - 1) c3 (by omega) hc3 (by omega) (by omega) a1 _ s1
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s1
    have s3 : Vec8.Models B a3 (fun s => (((F s + if 0 < c0 then matSum matIdx wOuter (pm + sh30) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 0) s else 0) +
        if 0 < c1 then matSum matIdx wOuter (pm + sh31) (vec4 c0 (c1 - 1) c2 c3) (vec4 r0 r1 0 0) s else 0) +
        if 0 < c2 then matSum matIdx wOuter (pm + sh32) (vec4 c0 c1 (c2 - 1) c3) (vec4 r0 r1 0 0) s else 0) +
        if 0 < c3 then matSum matIdx wOuter (pm + sh33) (vec4 c0 c1 c2 (c3 - 1)) (vec4 r0 r1 0 0) s else 0) := by
      dsimp only [a3]; by_cases h : 0 < c3
      · simp only [gt_iff_lt, h, ↓reduceIte]; exact accM1C2_models B wOuter (pm + sh33) r0 r1 c0 c1 c2 (c3 - 1) hc2 (by omega) (by omega) (by omega) a2 _ s2
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s2
    have heq : (fun s : Fin 262 =>
        (((F s + if 0 < c0 then matSum matIdx wOuter (pm + sh30) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 0) s else 0) +
          if 0 < c1 then matSum matIdx wOuter (pm + sh31) (vec4 c0 (c1 - 1) c2 c3) (vec4 r0 r1 0 0) s else 0) +
          if 0 < c2 then matSum matIdx wOuter (pm + sh32) (vec4 c0 c1 (c2 - 1) c3) (vec4 r0 r1 0 0) s else 0) +
          if 0 < c3 then matSum matIdx wOuter (pm + sh33) (vec4 c0 c1 c2 (c3 - 1)) (vec4 r0 r1 0 0) s else 0) =
      (fun s : Fin 262 => F s + matSum matIdx wOuter pm (vec4 c0 c1 c2 c3) (vec4 r0 r1 0 1) s) := by
      funext s; rw [hsplit]; dsimp only; rw [Fin.sum_univ_four]
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [vec4, Fin.val_zero, Fin.val_one, Fin.val_two, h3, hupd_r, hupd_c0, hupd_c1, hupd_c2, hupd_c3]
      have e0 : (16 : ℕ) ^ (4 * 0 + 3) = sh30 := by decide
      have e1 : (16 : ℕ) ^ (4 * 1 + 3) = sh31 := by decide
      have e2 : (16 : ℕ) ^ (4 * 2 + 3) = sh32 := by decide
      have e3 : (16 : ℕ) ^ (4 * 3 + 3) = sh33 := by decide
      rw [e0, e1, e2, e3]; omega
    exact heq ▸ s3

theorem accM1_models (B wOuter pm r0 r1 r2 r3 c0 c1 c2 c3 : ℕ)
    (hr2 : r2 ≤ 1) (hr3 : r3 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hsum : r0 + r1 + r2 + r3 = c0 + c1 + c2 + c3) (hle : r0 + r1 + r2 + r3 ≤ 8)
    (acc : Vec8) (F : Fin 262 → ℕ) (hacc : Vec8.Models B acc F) :
    Vec8.Models B (accM1 (mkPow33 B) wOuter pm r0 r1 r2 r3 c0 c1 c2 c3 acc)
      (fun s => F s + matSum matIdx (wOuter * (r0.factorial * r1.factorial * c0.factorial * c1.factorial))
        pm (vec4 c0 c1 c2 c3) (vec4 r0 r1 r2 r3) s) := by
  unfold accM1
  have hwnum : wOuter * (fact8 r0 * fact8 r1 * fact8 c0 * fact8 c1) =
      wOuter * (r0.factorial * r1.factorial * c0.factorial * c1.factorial) := by
    rw [fact8_eq r0 (by omega), fact8_eq r1 (by omega), fact8_eq c0 (by omega), fact8_eq c1 (by omega)]
  dsimp only
  rw [hwnum]
  set wNum := wOuter * (r0.factorial * r1.factorial * c0.factorial * c1.factorial)
  by_cases h0 : r2 = 0
  · subst h0; simp only [beq_self_eq_true, ↓reduceIte]
    exact accM1R3_models B wNum pm r0 r1 r3 c0 c1 c2 c3 hr3 hc2 hc3 (by omega) (by omega) acc F hacc
  · have h1 : r2 = 1 := by omega
    subst h1; simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    have hsplit := matSum_split_col matIdx wNum pm (vec4 c0 c1 c2 c3) (vec4 r0 r1 1 r3) 2 rfl
    have hupd_r : Function.update (vec4 r0 r1 1 r3) 2 0 = vec4 r0 r1 0 r3 := by funext j; fin_cases j <;> rfl
    have hupd_c0 : Function.update (vec4 c0 c1 c2 c3) 0 (c0 - 1) = vec4 (c0 - 1) c1 c2 c3 := by funext i; fin_cases i <;> rfl
    have hupd_c1 : Function.update (vec4 c0 c1 c2 c3) 1 (c1 - 1) = vec4 c0 (c1 - 1) c2 c3 := by funext i; fin_cases i <;> rfl
    have hupd_c2 : Function.update (vec4 c0 c1 c2 c3) 2 (c2 - 1) = vec4 c0 c1 (c2 - 1) c3 := by funext i; fin_cases i <;> rfl
    have hupd_c3 : Function.update (vec4 c0 c1 c2 c3) 3 (c3 - 1) = vec4 c0 c1 c2 (c3 - 1) := by funext i; fin_cases i <;> rfl
    let a0 := if c0 > 0 then accM1R3 (mkPow33 B) wNum (pm + sh20) r0 r1 r3 (c0 - 1) c1 c2 c3 acc else acc
    let a1 := if c1 > 0 then accM1R3 (mkPow33 B) wNum (pm + sh21) r0 r1 r3 c0 (c1 - 1) c2 c3 a0 else a0
    let a2 := if c2 > 0 then accM1R3 (mkPow33 B) wNum (pm + sh22) r0 r1 r3 c0 c1 (c2 - 1) c3 a1 else a1
    let a3 := if c3 > 0 then accM1R3 (mkPow33 B) wNum (pm + sh23) r0 r1 r3 c0 c1 c2 (c3 - 1) a2 else a2
    have s0 : Vec8.Models B a0 (fun s => F s + if 0 < c0 then matSum matIdx wNum (pm + sh20) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 r3) s else 0) := by
      dsimp only [a0]; by_cases h : 0 < c0
      · simp only [gt_iff_lt, h, ↓reduceIte]; exact accM1R3_models B wNum (pm + sh20) r0 r1 r3 (c0 - 1) c1 c2 c3 hr3 hc2 hc3 (by omega) (by omega) acc F hacc
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact hacc
    have s1 : Vec8.Models B a1 (fun s => (F s + if 0 < c0 then matSum matIdx wNum (pm + sh20) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 r3) s else 0) +
        if 0 < c1 then matSum matIdx wNum (pm + sh21) (vec4 c0 (c1 - 1) c2 c3) (vec4 r0 r1 0 r3) s else 0) := by
      dsimp only [a1]; by_cases h : 0 < c1
      · simp only [gt_iff_lt, h, ↓reduceIte]; exact accM1R3_models B wNum (pm + sh21) r0 r1 r3 c0 (c1 - 1) c2 c3 hr3 hc2 hc3 (by omega) (by omega) a0 _ s0
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s0
    have s2 : Vec8.Models B a2 (fun s => ((F s + if 0 < c0 then matSum matIdx wNum (pm + sh20) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 r3) s else 0) +
        if 0 < c1 then matSum matIdx wNum (pm + sh21) (vec4 c0 (c1 - 1) c2 c3) (vec4 r0 r1 0 r3) s else 0) +
        if 0 < c2 then matSum matIdx wNum (pm + sh22) (vec4 c0 c1 (c2 - 1) c3) (vec4 r0 r1 0 r3) s else 0) := by
      dsimp only [a2]; by_cases h : 0 < c2
      · simp only [gt_iff_lt, h, ↓reduceIte]; exact accM1R3_models B wNum (pm + sh22) r0 r1 r3 c0 c1 (c2 - 1) c3 hr3 (by omega) hc3 (by omega) (by omega) a1 _ s1
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s1
    have s3 : Vec8.Models B a3 (fun s => (((F s + if 0 < c0 then matSum matIdx wNum (pm + sh20) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 r3) s else 0) +
        if 0 < c1 then matSum matIdx wNum (pm + sh21) (vec4 c0 (c1 - 1) c2 c3) (vec4 r0 r1 0 r3) s else 0) +
        if 0 < c2 then matSum matIdx wNum (pm + sh22) (vec4 c0 c1 (c2 - 1) c3) (vec4 r0 r1 0 r3) s else 0) +
        if 0 < c3 then matSum matIdx wNum (pm + sh23) (vec4 c0 c1 c2 (c3 - 1)) (vec4 r0 r1 0 r3) s else 0) := by
      dsimp only [a3]; by_cases h : 0 < c3
      · simp only [gt_iff_lt, h, ↓reduceIte]; exact accM1R3_models B wNum (pm + sh23) r0 r1 r3 c0 c1 c2 (c3 - 1) hr3 hc2 (by omega) (by omega) (by omega) a2 _ s2
      · simp only [gt_iff_lt, h, ↓reduceIte, add_zero]; exact s2
    have heq : (fun s : Fin 262 =>
        (((F s + if 0 < c0 then matSum matIdx wNum (pm + sh20) (vec4 (c0 - 1) c1 c2 c3) (vec4 r0 r1 0 r3) s else 0) +
          if 0 < c1 then matSum matIdx wNum (pm + sh21) (vec4 c0 (c1 - 1) c2 c3) (vec4 r0 r1 0 r3) s else 0) +
          if 0 < c2 then matSum matIdx wNum (pm + sh22) (vec4 c0 c1 (c2 - 1) c3) (vec4 r0 r1 0 r3) s else 0) +
          if 0 < c3 then matSum matIdx wNum (pm + sh23) (vec4 c0 c1 c2 (c3 - 1)) (vec4 r0 r1 0 r3) s else 0) =
      (fun s : Fin 262 => F s + matSum matIdx wNum pm (vec4 c0 c1 c2 c3) (vec4 r0 r1 1 r3) s) := by
      funext s; rw [hsplit]; dsimp only; rw [Fin.sum_univ_four]
      have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
      simp only [vec4, Fin.val_zero, Fin.val_one, Fin.val_two, h3, hupd_r, hupd_c0, hupd_c1, hupd_c2, hupd_c3]
      have e0 : (16 : ℕ) ^ (4 * 0 + 2) = sh20 := by decide
      have e1 : (16 : ℕ) ^ (4 * 1 + 2) = sh21 := by decide
      have e2 : (16 : ℕ) ^ (4 * 2 + 2) = sh22 := by decide
      have e3 : (16 : ℕ) ^ (4 * 3 + 2) = sh23 := by decide
      rw [e0, e1, e2, e3]; omega
    exact heq ▸ s3

/-- Connects `matSum` directly to the exact fiber count over all bijections `e : α ≃ β`. -/
theorem matSum_eq_sum_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (fIdx : ℕ → ℕ) (f : α → Fin 4) (g : β → Fin 4) (wOuter pmBase : ℕ) (c r : Fin 4 → ℕ)
    (hc : ∀ i, Fintype.card { x : α // f x = i } = c i)
    (hr : ∀ j, Fintype.card { y : β // g y = j } = r j)
    (hcard : Fintype.card α ≤ 8)
    (hc2 : c 2 ≤ 1) (hc3 : c 3 ≤ 1) (hr2 : r 2 ≤ 1) (hr3 : r 3 ≤ 1) :
    matSum fIdx (wOuter * ((r 0).factorial * (r 1).factorial * (c 0).factorial * (c 1).factorial)) pmBase c r =
    fun s => wOuter * (Finset.univ.filter fun e : α ≃ β =>
      s.1 = fIdx (pmBase + packMat4Fun (fun i j => cmat f g e j i))).card := by
  funext s
  let mOf : (α ≃ β) → (Fin 4 → Fin 4 → Fin 9) := fun e i j =>
    ⟨cmat f g e j i, by
      have hle : cmat f g e j i ≤ Fintype.card α := by
        unfold cmat; exact (Finset.card_filter_le _ _).trans_eq rfl
      omega⟩
  have hmOf_valid : ∀ e : α ≃ β, isValidMat c r (mOf e) := by
    intro e
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hsum : ∑ j : Fin 4, (Finset.univ.filter fun x : α => f x = i ∧ g (e x) = j).card =
          (Finset.univ.filter fun x : α => f x = i).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx1 hx2; simp only [Finset.mem_filter] at hx1 hx2; exact hne (hx1.2.2.symm.trans hx2.2.2)
      change ∑ j : Fin 4, (Finset.univ.filter fun x : α => f x = i ∧ g (e x) = j).card = c i
      rw [hsum, ← Fintype.card_subtype, hc i]
    · have hsum : ∑ i : Fin 4, (Finset.univ.filter fun x : α => f x = i ∧ g (e x) = j).card =
          (Finset.univ.filter fun x : α => g (e x) = j).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext x; simp
        · intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro x hx1 hx2; simp only [Finset.mem_filter] at hx1 hx2; exact hne (hx1.2.1.symm.trans hx2.2.1)
      change ∑ i : Fin 4, (Finset.univ.filter fun x : α => f x = i ∧ g (e x) = j).card = r j
      rw [hsum, ← Fintype.card_subtype]
      have hbij : Fintype.card { x : α // g (e x) = j } = Fintype.card { y : β // g y = j } :=
        Fintype.card_congr
          { toFun := fun x => ⟨e x.1, x.2⟩
            invFun := fun y => ⟨e.symm y.1, by simp [y.2]⟩
            left_inv := fun x => by ext; simp
            right_inv := fun y => by ext; simp }
      rw [hbij, hr j]
  unfold matSum
  have hcard_split :
      (Finset.univ.filter fun e : α ≃ β =>
        s.1 = fIdx (pmBase + packMat4Fun (fun i j => cmat f g e j i))).card =
      ∑ M ∈ validMatFinset c r,
        if s.1 = fIdx (pmBase + packMat4Fun (fun i j => (M i j).1)) then
          Fintype.card { e : α ≃ β // ∀ i j, cmat f g e j i = (M i j).1 }
        else 0 := by
    rw [Finset.card_filter]
    have hfib :
        ∑ M ∈ validMatFinset c r,
          ∑ e ∈ Finset.univ.filter (fun e : α ≃ β => mOf e = M),
            (if s.1 = fIdx (pmBase + packMat4Fun (fun i j => cmat f g e j i)) then 1 else 0) =
        ∑ e : α ≃ β,
          if s.1 = fIdx (pmBase + packMat4Fun (fun i j => cmat f g e j i)) then 1 else 0 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_eq_single (mOf e)]
      · simp
      · intro M _ hne; simp [hne.symm]
      · intro h; rw [mem_validMatFinset] at h; exact (h (hmOf_valid e)).elim
    rw [← hfib]
    refine Finset.sum_congr rfl fun M _ => ?_
    have hcongr : ∀ e ∈ Finset.univ.filter (fun e : α ≃ β => mOf e = M),
        (if s.1 = fIdx (pmBase + packMat4Fun (fun i j => cmat f g e j i)) then 1 else 0) =
        (if s.1 = fIdx (pmBase + packMat4Fun (fun i j => (M i j).1)) then 1 else 0) := by
      intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      have hme : (fun i j => cmat f g e j i) = (fun i j => (M i j).1) := by
        funext i j; exact congr_arg Fin.val (congr_fun (congr_fun he i) j)
      rw [hme]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    have hfilt_eq : (Finset.univ.filter fun e : α ≃ β => mOf e = M).card =
        Fintype.card { e : α ≃ β // ∀ i j, cmat f g e j i = (M i j).1 } := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨e, he⟩ => ⟨e, fun i j => congr_arg Fin.val (congr_fun (congr_fun he i) j)⟩
          invFun := fun ⟨e, he⟩ => ⟨e, by funext i j; exact Fin.ext (he i j)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [hfilt_eq]
    split_ifs <;> simp
  rw [hcard_split, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  simp only [mem_validMatFinset] at hM
  split_ifs
  · have hcf := card_equiv_cmat_eq f g (fun i j => (M i j).1)
      (fun i => (hM.1 i).trans (hc i).symm) (fun j => (hM.2 j).trans (hr j).symm)
    simp only [hc, hr] at hcf
    conv at hcf => rhs; rw [Fin.prod_univ_four, Fin.prod_univ_four]
    have hf_le1 : ∀ n, n ≤ 1 → n.factorial = 1 := fun n hn => by interval_cases n <;> rfl
    simp only [hf_le1 (r 2) hr2, hf_le1 (r 3) hr3, hf_le1 (c 2) hc2, hf_le1 (c 3) hc3, mul_one] at hcf
    have hpos : 0 < ∏ i : Fin 4, ∏ j : Fin 4, (M i j).1.factorial :=
      Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => Nat.factorial_pos _
    have hmul : wOuter * ((r 0).factorial * (r 1).factorial * (c 0).factorial * (c 1).factorial) =
        wOuter * Fintype.card { e : α ≃ β // ∀ i j, cmat f g e j i = (M i j).1 } *
        (∏ i : Fin 4, ∏ j : Fin 4, (M i j).1.factorial) := by
      have hring : (r 0).factorial * (r 1).factorial * (c 0).factorial * (c 1).factorial =
          ((r 0).factorial * (r 1).factorial) * ((c 0).factorial * (c 1).factorial) := by ring
      rw [hring, ← hcf, mul_assoc]
    rw [hmul, Nat.mul_div_cancel _ hpos]
  · simp

end Entanglement.LowDimK8
