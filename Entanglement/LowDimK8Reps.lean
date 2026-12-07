/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerAlgebra
import Entanglement.LowDimK8DoubleCoset
import Entanglement.LowDimK8Comb

set_option maxRecDepth 32000

/-!
# Canonical Double-Coset Basis `T8 : Fin 262 → Matrix (Fin 18 → Fin 4) (Fin 18 → Fin 4) ℂ`

Constructs the canonical `S_8 × S_8`-averaged basis `T8` for `d = 4, k = 8` directly from the
262 valid 4×4 contingency matrices `mats8` using the `LowDimK8Comb` convention
`(mat8 c)_{i, j} = |{ m : Fin 18 | block4 8 m = i ∧ block4 8 (rep8 c m) = j }|`, and proves:
1. `symOp_eq_of_cmat_eq`: universal double-coset invariance of `symOp k d` from equal 4×4 `cmat`.
2. `exists_perm_with_cmat`: every 4×4 matrix with row/col sums `(k, k, 1, 1)` is realized as
   `cmat (block4 k) (block4 k) π` for some `π : Equiv.Perm (Fin (2 * k + 2))`.
3. `T8_adj`: `(T8 c)ᴴ = T8 (adj8 c)` for all `c : Fin 262`.
4. `T8_ptSwap`: input-subsystem transpose conjugated by `swapInEquiv 8 4` maps `T8 c` to `T8 (ptSwap8 c)`.
5. `T8_canonical_4`: exact identification of `id` (`261`), `swap23` (`260`), `swap01` (`24`),
   and `swap01_23` (`23`).
-/

open scoped Matrix BigOperators

noncomputable section

namespace Entanglement.LowDimK8

open Entanglement.SymPower Entanglement.SymPowerComb

/-! ### 1. Universal `symOp` Double-Coset Invariance from Contingency Matrices -/

lemma embedBlock_eq_embedH (k : ℕ) (p0 p1 : Equiv.Perm (Fin k)) :
    embedBlock k p0 p1 = embedH k p0 p1 := by
  ext m; rfl

theorem symOp_eq_of_cmat_eq (k d : ℕ) (s : ℚ) (π₁ π₂ : Equiv.Perm (Fin (2 * k + 2)))
    (h : cmat (block4 k) (block4 k) π₁ = cmat (block4 k) (block4 k) π₂) :
    symOp k d s π₁ = symOp k d s π₂ := by
  obtain ⟨p0, p1, q0, q1, rfl⟩ := exists_embedBlock_of_cmat_eq k π₁ π₂ h
  simp only [symOp, embedBlock_eq_embedH]
  rw [symProj_wbOp_double_coset]

/-! ### 2. Realizing Any `(k, k, 1, 1)` Contingency Matrix as a Permutation -/

/-- Block sizes `(k, k, 1, 1)` of `block4 k` on `Fin (2 * k + 2)`. -/
def blockSize (k : ℕ) : Fin 4 → ℕ
  | ⟨0, _⟩ => k
  | ⟨1, _⟩ => k
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 1

lemma card_block4_fiber (k : ℕ) (b : Fin 4) :
    Fintype.card { x : Fin (2 * k + 2) // block4 k x = b } = blockSize k b := by
  fin_cases b
  · refine (Fintype.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨x.1, by
          unfold block4 at hx; split_ifs at hx <;> simp_all⟩
        invFun := fun i => ⟨⟨i.1, by omega⟩, by unfold block4; simp [i.2]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (Fin.ext rfl)
        right_inv := fun i => Fin.ext rfl }).trans (Fintype.card_fin k)
  · let e : { x : Fin (2 * k + 2) // block4 k x = 1 } ≃ Fin k :=
      { toFun := fun ⟨x, hx⟩ => ⟨x.1 - k, by
          unfold block4 at hx; split_ifs at hx <;> simp_all; omega⟩
        invFun := fun i => ⟨⟨k + i.1, by omega⟩, by
          unfold block4
          have h1 : ¬ (k + i.1 < k) := by omega
          have h2 : k + i.1 < 2 * k := by omega
          simp [h1, h2]⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (Fin.ext (by
          dsimp only; unfold block4 at hx; split_ifs at hx <;> simp_all))
        right_inv := fun i => Fin.ext (by dsimp only; omega) }
    exact (Fintype.card_congr e).trans (Fintype.card_fin k)
  · refine (Fintype.card_congr
      { toFun := fun _ => (0 : Fin 1)
        invFun := fun _ => ⟨⟨2 * k, by omega⟩, by
          unfold block4
          have h1 : ¬ (2 * k < k) := by omega
          have h2 : ¬ (2 * k < 2 * k) := by omega
          simp [h1, h2]⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (Fin.ext (by
          dsimp only; unfold block4 at hx; split_ifs at hx <;> simp_all))
        right_inv := fun i => (Fin.eq_zero i).symm }).trans (Fintype.card_fin 1)
  · refine (Fintype.card_congr
      { toFun := fun _ => (0 : Fin 1)
        invFun := fun _ => ⟨⟨2 * k + 1, by omega⟩, by
          unfold block4
          have h1 : ¬ (2 * k + 1 < k) := by omega
          have h2 : ¬ (2 * k + 1 < 2 * k) := by omega
          simp [h1, h2]⟩
        left_inv := fun ⟨x, hx⟩ => Subtype.ext (Fin.ext (by
          dsimp only; unfold block4 at hx; split_ifs at hx <;> simp_all; omega))
        right_inv := fun i => (Fin.eq_zero i).symm }).trans (Fintype.card_fin 1)

theorem exists_perm_with_cmat (k : ℕ) (M : Fin 4 → Fin 4 → ℕ)
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, M i j = blockSize k i)
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, M i j = blockSize k j) :
    ∃ π : Equiv.Perm (Fin (2 * k + 2)), cmat (block4 k) (block4 k) π = M := by
  classical
  let φIn : ∀ j : Fin 4, { x : Fin (2 * k + 2) // block4 k x = j } ≃ Σ i : Fin 4, Fin (M i j) :=
    fun j => Fintype.equivOfCardEq (by
      rw [card_block4_fiber, Fintype.card_sigma]
      simp only [Fintype.card_fin, hcol j])
  let φOut : ∀ i : Fin 4, (Σ j : Fin 4, Fin (M i j)) ≃ { y : Fin (2 * k + 2) // block4 k y = i } :=
    fun i => Fintype.equivOfCardEq (by
      rw [card_block4_fiber, Fintype.card_sigma]
      simp only [Fintype.card_fin, hrow i])
  let e1 : Fin (2 * k + 2) ≃ Σ j : Fin 4, { x : Fin (2 * k + 2) // block4 k x = j } :=
    (Equiv.sigmaFiberEquiv (block4 k)).symm
  let e2 : (Σ j : Fin 4, { x : Fin (2 * k + 2) // block4 k x = j }) ≃
      Σ j : Fin 4, Σ i : Fin 4, Fin (M i j) :=
    Equiv.sigmaCongrRight φIn
  let e3 : (Σ j : Fin 4, Σ i : Fin 4, Fin (M i j)) ≃
      Σ i : Fin 4, Σ j : Fin 4, Fin (M i j) :=
    { toFun := fun ⟨j, i, r⟩ => ⟨i, j, r⟩
      invFun := fun ⟨i, j, r⟩ => ⟨j, i, r⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e4 : (Σ i : Fin 4, Σ j : Fin 4, Fin (M i j)) ≃
      Σ i : Fin 4, { y : Fin (2 * k + 2) // block4 k y = i } :=
    Equiv.sigmaCongrRight φOut
  let e5 : (Σ i : Fin 4, { y : Fin (2 * k + 2) // block4 k y = i }) ≃ Fin (2 * k + 2) :=
    Equiv.sigmaFiberEquiv (block4 k)
  let π : Equiv.Perm (Fin (2 * k + 2)) := e1.trans (e2.trans (e3.trans (e4.trans e5)))
  refine ⟨π, ?_⟩
  funext i j
  unfold cmat
  have hmem : ∀ x : Fin (2 * k + 2),
      (block4 k x = j ∧ block4 k (π x) = i) ↔
      ∃ r : Fin (M i j), e2 (e1 x) = ⟨j, ⟨i, r⟩⟩ := by
    intro x
    constructor
    · rintro ⟨hxj, hpi⟩
      have hp : block4 k (π x) = (e3 (e2 (e1 x))).1 := by
        simp only [π, Equiv.trans_apply, e5, Equiv.sigmaFiberEquiv_apply, e4, Equiv.sigmaCongrRight_apply]
        exact (φOut (e3 (e2 (e1 x))).1 (e3 (e2 (e1 x))).2).2
      have hfst0 : (e2 (e1 x)).1 = j := hxj
      rcases hval : e2 (e1 x) with ⟨j', ⟨i', r⟩⟩
      have hfst : j' = j := by simpa [hval] using hfst0
      have hsnd : i' = i := by
        have : (e3 ⟨j', ⟨i', r⟩⟩).1 = i := by rw [← hval, ← hp, hpi]
        exact this
      subst hfst; subst hsnd
      exact ⟨r, rfl⟩
    · rintro ⟨r, hr⟩
      have hxj : block4 k x = j := by
        have := congrArg Sigma.fst hr
        simpa [e2, e1] using this
      have hpi : block4 k (π x) = i := by
        simp only [π, Equiv.trans_apply, hr, e3, Equiv.coe_fn_mk, e4,
          Equiv.sigmaCongrRight_apply, e5, Equiv.sigmaFiberEquiv_apply]
        exact (φOut i ⟨j, r⟩).2
      exact ⟨hxj, hpi⟩
  have hcard : (Finset.univ.filter fun x : Fin (2 * k + 2) => block4 k x = j ∧ block4 k (π x) = i).card =
      Fintype.card (Fin (M i j)) := by
    refine Finset.card_bij (fun x hx => (Classical.choose ((hmem x).mp (Finset.mem_filter.mp hx).2))) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := Classical.choose_spec ((hmem x₁).mp (Finset.mem_filter.mp hx₁).2)
      have h2 := Classical.choose_spec ((hmem x₂).mp (Finset.mem_filter.mp hx₂).2)
      rw [heq] at h1
      exact e1.injective (e2.injective (h1.trans h2.symm))
    · intro r _
      let x := e1.symm (e2.symm ⟨j, ⟨i, r⟩⟩)
      have hx : e2 (e1 x) = ⟨j, ⟨i, r⟩⟩ := by simp [x]
      have hfilt : x ∈ Finset.univ.filter (fun x => block4 k x = j ∧ block4 k (π x) = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem x).mpr ⟨r, hx⟩⟩
      refine ⟨x, hfilt, ?_⟩
      have hspec := Classical.choose_spec ((hmem x).mp (Finset.mem_filter.mp hfilt).2)
      have heq := hspec.symm.trans hx
      simpa using heq
  simpa [Fintype.card_fin] using hcard

/-! ### 3. The 262 Canonical Basis Matrices `T8` for `d = 4, k = 8` -/

/-- Convert a `Mat4` record into a `Fin 4 → Fin 4 → ℕ` function. -/
def mat4ToFun (M : Mat4) (i j : Fin 4) : ℕ :=
  match i.1, j.1 with
  | 0, 0 => M.m00 | 0, 1 => M.m01 | 0, 2 => M.m02 | 0, 3 => M.m03
  | 1, 0 => M.m10 | 1, 1 => M.m11 | 1, 2 => M.m12 | 1, 3 => M.m13
  | 2, 0 => M.m20 | 2, 1 => M.m21 | 2, 2 => M.m22 | 2, 3 => M.m23
  | _, 0 => M.m30 | _, 1 => M.m31 | _, 2 => M.m32 | _, _ => M.m33

lemma mats8_length : mats8.length = 262 := by decide +kernel

/-- The `c`-th contingency matrix in `mats8` as a `Mat4`. -/
def mat8 (c : Fin 262) : Mat4 :=
  mats8[c.1]'(by rw [mats8_length]; exact c.2)

private def mat4Valid8 (M : Mat4) : Bool :=
  (M.m00 + M.m01 + M.m02 + M.m03 == 8) &&
  (M.m10 + M.m11 + M.m12 + M.m13 == 8) &&
  (M.m20 + M.m21 + M.m22 + M.m23 == 1) &&
  (M.m30 + M.m31 + M.m32 + M.m33 == 1) &&
  (M.m00 + M.m10 + M.m20 + M.m30 == 8) &&
  (M.m01 + M.m11 + M.m21 + M.m31 == 8) &&
  (M.m02 + M.m12 + M.m22 + M.m32 == 1) &&
  (M.m03 + M.m13 + M.m23 + M.m33 == 1)

private lemma mats8_all_valid : mats8.all mat4Valid8 = true := by decide +kernel

lemma mat8_row_sum (c : Fin 262) (i : Fin 4) :
    ∑ j : Fin 4, mat4ToFun (mat8 c) i j = blockSize 8 i := by
  have hv : mat4Valid8 (mat8 c) = true :=
    List.all_eq_true.mp mats8_all_valid (mat8 c) (List.getElem_mem _)
  simp only [mat4Valid8, Bool.and_eq_true, beq_iff_eq] at hv
  fin_cases i <;> simp [Fin.sum_univ_four, mat4ToFun, blockSize] <;> omega

lemma mat8_col_sum (c : Fin 262) (j : Fin 4) :
    ∑ i : Fin 4, mat4ToFun (mat8 c) i j = blockSize 8 j := by
  have hv : mat4Valid8 (mat8 c) = true :=
    List.all_eq_true.mp mats8_all_valid (mat8 c) (List.getElem_mem _)
  simp only [mat4Valid8, Bool.and_eq_true, beq_iff_eq] at hv
  fin_cases j <;> simp [Fin.sum_univ_four, mat4ToFun, blockSize] <;> omega

/-- Canonical representative permutation for orbit `c : Fin 262`, oriented so that
`|{ m | block4 8 m = i ∧ block4 8 (rep8 c m) = j }| = mat4ToFun (mat8 c) i j`,
matching the `LowDimK8Comb` multiplication convention. -/
def rep8 (c : Fin 262) : Equiv.Perm (Fin 18) :=
  (Classical.choose (exists_perm_with_cmat 8 (mat4ToFun (mat8 c)) (mat8_row_sum c) (mat8_col_sum c)))⁻¹

lemma cmat_rep8_inv (c : Fin 262) :
    cmat (block4 8) (block4 8) (rep8 c)⁻¹ = mat4ToFun (mat8 c) := by
  simp only [rep8, inv_inv]
  exact Classical.choose_spec (exists_perm_with_cmat 8 (mat4ToFun (mat8 c)) (mat8_row_sum c) (mat8_col_sum c))

lemma cmat_rep8 (c : Fin 262) (i j : Fin 4) :
    cmat (block4 8) (block4 8) (rep8 c) i j = mat4ToFun (mat8 c) j i := by
  have h := congr_fun (congr_fun (cmat_rep8_inv c) j) i
  rw [cmat_inv] at h
  exact h

/-- Direct block-transition count of `rep8 c`:
`|{ m | block4 8 m = i ∧ block4 8 (rep8 c m) = j }| = mat4ToFun (mat8 c) i j`. -/
lemma card_rep8_block (c : Fin 262) (i j : Fin 4) :
    (Finset.univ.filter fun m : Fin 18 => block4 8 m = i ∧ block4 8 (rep8 c m) = j).card =
    mat4ToFun (mat8 c) i j :=
  cmat_rep8 c j i

/-- The 262 canonical `S_8 × S_8`-averaged walled-Brauer basis matrices for `d = 4, k = 8`. -/
def T8 (c : Fin 262) : Matrix (Fin 18 → Fin 4) (Fin 18 → Fin 4) ℂ :=
  symOp 8 4 1 (rep8 c)

/-- Adjoint involution on `Fin 262` matching `adj8Nat`. -/
private lemma adj8Nat_lt : ∀ c : Fin 262, adj8Nat c.1 < 262 := by decide +kernel
def adj8 (c : Fin 262) : Fin 262 := ⟨adj8Nat c.1, adj8Nat_lt c⟩

lemma adj8_inv : ∀ c : Fin 262, adj8 (adj8 c) = c := by decide +kernel

/-- Partial-transpose swap involution on `Fin 262` matching `ptSwap8Nat`. -/
private lemma ptSwap8Nat_lt : ∀ c : Fin 262, ptSwap8Nat c.1 < 262 := by decide +kernel
def ptSwap8 (c : Fin 262) : Fin 262 := ⟨ptSwap8Nat c.1, ptSwap8Nat_lt c⟩

lemma ptSwap8_inv : ∀ c : Fin 262, ptSwap8 (ptSwap8 c) = c := by decide +kernel

private def mat4EqB (A B : Mat4) : Bool :=
  (A.m00 == B.m00) && (A.m01 == B.m01) && (A.m02 == B.m02) && (A.m03 == B.m03) &&
  (A.m10 == B.m10) && (A.m11 == B.m11) && (A.m12 == B.m12) && (A.m13 == B.m13) &&
  (A.m20 == B.m20) && (A.m21 == B.m21) && (A.m22 == B.m22) && (A.m23 == B.m23) &&
  (A.m30 == B.m30) && (A.m31 == B.m31) && (A.m32 == B.m32) && (A.m33 == B.m33)

private lemma mat4_eq_of_eqB {A B : Mat4} (h : mat4EqB A B = true) : A = B := by
  cases A; cases B
  simp only [mat4EqB, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9; subst h10; subst h11; subst h12; subst h13; subst h14; subst h15
  rfl

private def mat4Trans (M : Mat4) : Mat4 :=
  ⟨M.m00, M.m10, M.m20, M.m30,
   M.m01, M.m11, M.m21, M.m31,
   M.m02, M.m12, M.m22, M.m32,
   M.m03, M.m13, M.m23, M.m33⟩

private def mat4Swap01 (M : Mat4) : Mat4 :=
  ⟨M.m11, M.m10, M.m12, M.m13,
   M.m01, M.m00, M.m02, M.m03,
   M.m21, M.m20, M.m22, M.m23,
   M.m31, M.m30, M.m32, M.m33⟩

private lemma mat8_adj8_eqB :
    ∀ c : Fin 262, mat4EqB (mat8 (adj8 c)) (mat4Trans (mat8 c)) = true := by decide +kernel

private lemma mat8_ptSwap8_eqB :
    ∀ c : Fin 262, mat4EqB (mat8 (ptSwap8 c)) (mat4Swap01 (mat8 c)) = true := by decide +kernel

/-- **`T8_adj`**: `(T8 c)ᴴ = T8 (adj8 c)` for all `c : Fin 262`. -/
theorem T8_adj (c : Fin 262) : (T8 c)ᴴ = T8 (adj8 c) := by
  simp only [T8, symOp_conjTranspose]
  apply symOp_eq_of_cmat_eq
  funext i j
  rw [cmat_inv, cmat_rep8, cmat_rep8, mat4_eq_of_eqB (mat8_adj8_eqB c)]
  fin_cases i <;> fin_cases j <;> rfl

/-- **`T8_ptSwap`**: partial transpose conjugated by `swapInEquiv 8 4` maps `T8 c` to `T8 (ptSwap8 c)`. -/
theorem T8_ptSwap (c : Fin 262) :
    (partialTransposeIn ((T8 c).submatrix (eKFin 8 4) (eKFin 8 4))).submatrix
      (swapInEquiv 8 4) (swapInEquiv 8 4) =
    (T8 (ptSwap8 c)).submatrix (eKFin 8 4) (eKFin 8 4) := by
  have h1 : (partialTransposeIn ((symOp 8 4 1 (rep8 c)).submatrix (eKFin 8 4) (eKFin 8 4))).submatrix
      (swapInEquiv 8 4) (swapInEquiv 8 4) =
      (symOp 8 4 1 (swap01Perm 8 * rep8 c * swap01Perm 8)).submatrix (eKFin 8 4) (eKFin 8 4) :=
    partialTransposeIn_conj_symOp 8 4 1 (rep8 c)
  have h2 : symOp 8 4 1 (swap01Perm 8 * rep8 c * swap01Perm 8) = symOp 8 4 1 (rep8 (ptSwap8 c)) := by
    apply symOp_eq_of_cmat_eq
    let σ01 : Equiv.Perm (Fin 4) :=
      { toFun := fun i => if i = 0 then 1 else if i = 1 then 0 else i
        invFun := fun i => if i = 0 then 1 else if i = 1 then 0 else i
        left_inv := fun i => by fin_cases i <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    have hσ_sq : ∀ i : Fin 4, σ01 (σ01 i) = i := fun i => by fin_cases i <;> rfl
    have hτ_sq : ∀ x : Fin 18, swap01Perm 8 (swap01Perm 8 x) = x := swap01Perm_sq 8
    have hτf : ∀ x : Fin 18, block4 8 (swap01Perm 8 x) = σ01 (block4 8 x) := by
      intro x
      unfold swap01Perm block4
      by_cases h0 : x.1 < 8
      · simp [h0, σ01]; intro h; omega
      · by_cases h1 : x.1 < 16
        · have h2 : x.1 - 8 < 8 := by omega
          simp [h0, h1, h2, σ01]
        · by_cases h2 : x.1 = 16 <;> simp [h0, h1, h2, σ01]
    funext i j
    rw [cmat_conj_blockInvolution (block4 8) (swap01Perm 8) σ01 hτ_sq hσ_sq hτf (rep8 c) i j]
    rw [cmat_rep8, cmat_rep8, mat4_eq_of_eqB (mat8_ptSwap8_eqB c)]
    fin_cases i <;> fin_cases j <;> rfl
  show (partialTransposeIn ((symOp 8 4 1 (rep8 c)).submatrix (eKFin 8 4) (eKFin 8 4))).submatrix (swapInEquiv 8 4) (swapInEquiv 8 4) = (symOp 8 4 1 (rep8 (ptSwap8 c))).submatrix (eKFin 8 4) (eKFin 8 4)
  rw [h1, h2]

/-- **`T8_canonical_4`**: exact identification of the 4 canonical basis elements
`261` (`id`), `260` (`swap23`), `24` (`swap01`), `23` (`swap01 * swap23`). -/
private lemma cmat_eq_countP (π : Equiv.Perm (Fin 18)) (f : Fin 18 → Fin 18)
    (hf : ∀ x, π x = f x) (i j : Fin 4) :
    cmat (block4 8) (block4 8) π i j =
    (List.finRange 18).countP (fun x => (block4 8 x == j) && (block4 8 (f x) == i)) := by
  unfold cmat
  have hfilt : (Finset.univ.filter fun x : Fin 18 => block4 8 x = j ∧ block4 8 (π x) = i) =
      ((List.finRange 18).filter fun x => (block4 8 x == j) && (block4 8 (f x) == i)).toFinset := by
    ext x; simp [hf x]
  rw [hfilt, List.toFinset_card_of_nodup ((List.nodup_finRange 18).filter _), List.countP_eq_length_filter]

theorem T8_canonical_4 :
    symOp 8 4 1 1 = T8 ⟨261, by omega⟩ ∧
    symOp 8 4 1 (Equiv.swap ⟨16, by omega⟩ ⟨17, by omega⟩) = T8 ⟨260, by omega⟩ ∧
    symOp 8 4 1 (swap01Perm 8) = T8 ⟨24, by omega⟩ ∧
    symOp 8 4 1 (swap01Perm 8 * Equiv.swap ⟨16, by omega⟩ ⟨17, by omega⟩) = T8 ⟨23, by omega⟩ := by
  let f23 : Fin 18 → Fin 18 := fun x =>
    if x.1 = 16 then ⟨17, by omega⟩ else if x.1 = 17 then ⟨16, by omega⟩ else x
  let f01 : Fin 18 → Fin 18 := fun x =>
    if h0 : x.1 < 8 then ⟨x.1 + 8, by omega⟩ else if h1 : x.1 < 16 then ⟨x.1 - 8, by omega⟩ else x
  have hf23 : ∀ x : Fin 18, (Equiv.swap (⟨16, by omega⟩ : Fin 18) ⟨17, by omega⟩) x = f23 x := by
    intro x; fin_cases x <;> decide
  have hf01 : ∀ x : Fin 18, swap01Perm 8 x = f01 x := fun x => by fin_cases x <;> decide
  have hf0123 : ∀ x : Fin 18,
      (swap01Perm 8 * Equiv.swap (⟨16, by omega⟩ : Fin 18) ⟨17, by omega⟩) x = f01 (f23 x) := by
    intro x; rw [Equiv.Perm.mul_apply, hf23 x, hf01]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply symOp_eq_of_cmat_eq
    funext i j
    rw [cmat_rep8, cmat_eq_countP 1 id (fun _ => rfl) i j]
    revert i j; decide +kernel
  · apply symOp_eq_of_cmat_eq
    funext i j
    rw [cmat_rep8, cmat_eq_countP _ f23 hf23 i j]
    revert i j; decide +kernel
  · apply symOp_eq_of_cmat_eq
    funext i j
    rw [cmat_rep8, cmat_eq_countP _ f01 hf01 i j]
    revert i j; decide +kernel
  · apply symOp_eq_of_cmat_eq
    funext i j
    rw [cmat_rep8, cmat_eq_countP _ (fun x => f01 (f23 x)) hf0123 i j]
    revert i j; decide +kernel

end Entanglement.LowDimK8
