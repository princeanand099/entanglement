/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Section 2.1–2.2: Werner States, Partial Transposition, and Local Depolarizing Monotonicity

This module proves:
- Elementary Cholesky factorization `exists_conjTranspose_mul_self` for PSD complex matrices;
- Kronecker-product identities (`kronMat_mul`, `kronMat_conjTranspose`, `kronMat_trace`,
  `kronMat_one`, `kronMat_posSemidef`);
- Basic spectral properties of Werner states `ρ(d, α)` (Definition 2.3);
- Lemma 2.4 (Local Depolarizing Monotonicity).
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

/-- `kronMat` is bilinear in multiplication: `(A ⊗ B) * (C ⊗ D) = (A * C) ⊗ (B * D)`. -/
lemma kronMat_mul {m₁ k₁ n₁ m₂ k₂ n₂ : Type*} [Fintype k₁] [Fintype k₂]
    (A : Matrix m₁ k₁ ℂ) (B : Matrix m₂ k₂ ℂ)
    (C : Matrix k₁ n₁ ℂ) (D : Matrix k₂ n₂ ℂ) :
    kronMat A B * kronMat C D = kronMat (A * C) (B * D) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    ∑ a : k₁, ∑ b : k₂, (A i₁ a * B i₂ b) * (C a j₁ * D b j₂)
        = ∑ a : k₁, ∑ b : k₂, (A i₁ a * C a j₁) * (B i₂ b * D b j₂) := by
          congr 1; ext a; congr 1; ext b; ring
    _ = (∑ a : k₁, A i₁ a * C a j₁) * (∑ b : k₂, B i₂ b * D b j₂) := by
          rw [Finset.sum_mul]
          congr 1; ext a
          rw [Finset.mul_sum]

/-- Conjugate transpose of a Kronecker product: `(A ⊗ B)ᴴ = Aᴴ ⊗ Bᴴ`. -/
lemma kronMat_conjTranspose {m₁ n₁ m₂ n₂ : Type*}
    (A : Matrix m₁ n₁ ℂ) (B : Matrix m₂ n₂ ℂ) :
    (kronMat A B)ᴴ = kronMat Aᴴ Bᴴ := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [kronMat, Matrix.conjTranspose_apply, mul_comm]

/-- Trace of a Kronecker product: `Tr(A ⊗ B) = Tr(A) * Tr(B)`. -/
lemma kronMat_trace {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    (A : Matrix m₁ m₁ ℂ) (B : Matrix m₂ m₂ ℂ) :
    (kronMat A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, kronMat, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  congr 1; ext i
  rw [Finset.mul_sum]

/-- Kronecker product of identities is the identity. -/
lemma kronMat_one {m₁ m₂ : Type*} [DecidableEq m₁] [DecidableEq m₂] :
    kronMat (1 : Matrix m₁ m₁ ℂ) (1 : Matrix m₂ m₂ ℂ) = 1 := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;>
    simp [kronMat, Matrix.one_apply, h1, h2]

/-- Construct `Matrix.PosSemidef` from Hermitianness and `0 ≤ star x ⬝ᵥ M.mulVec x` for all `x`. -/
lemma posSemidef_of_dotProduct_mulVec {m : Type*} [Fintype m] [DecidableEq m]
    {M : Matrix m m ℂ} (hH : M.IsHermitian)
    (hnonneg : ∀ x : m → ℂ, (0 : ℂ) ≤ star x ⬝ᵥ M.mulVec x) :
    M.PosSemidef := by
  refine ⟨hH, fun x => ?_⟩
  have hx := hnonneg (fun i => x i)
  have heq : (x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj) =
      star (fun i => x i) ⬝ᵥ M.mulVec (fun i => x i) := by
    rw [Finsupp.sum_fintype _ _ (by intro; simp)]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    congr 1; ext i
    rw [Finsupp.sum_fintype _ _ (by intro; simp), Finset.mul_sum]
    congr 1; ext j; ring
  rwa [heq]

/-- Elementary Cholesky factorization on `Fin n`: every PSD complex matrix factors as `Rᴴ * R`. -/
lemma exists_conjTranspose_mul_self_fin :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.PosSemidef →
      ∃ R : Matrix (Fin n) (Fin n) ℂ, A = Rᴴ * R
  | 0, A, _ => ⟨0, by ext i; exact i.elim0⟩
  | n + 1, A, hA => by
    have hAh : A.IsHermitian := hA.1
    have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
      rw [Complex.star_def, Complex.conj_ofReal]
    have hherm_ij : ∀ a b : Fin (n + 1), A b a = star (A a b) := by
      intro a b
      have := congr_fun (congr_fun hAh.eq b) a
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hdiag_nonneg : ∀ k : Fin (n + 1), (0 : ℂ) ≤ A k k := by
      intro k
      let ek : Fin (n + 1) → ℂ := fun i => if i = k then 1 else 0
      have h0 := hA.dotProduct_mulVec_nonneg ek
      have hev : star ek ⬝ᵥ A.mulVec ek = A k k := by
        simp [dotProduct, Matrix.mulVec, ek]
      rwa [hev] at h0
    have ha_re : 0 ≤ (A 0 0).re := (Complex.le_def.mp (hdiag_nonneg 0)).1
    have ha_im : (A 0 0).im = 0 := (Complex.le_def.mp (hdiag_nonneg 0)).2.symm
    have ha_real : ((A 0 0).re : ℂ) = A 0 0 := Complex.ext rfl (by simp [ha_im])
    by_cases ha0 : (A 0 0).re = 0
    · have hA00 : A 0 0 = 0 := by rw [← ha_real, ha0]; simp
      have hrow0 : ∀ j : Fin n, A 0 j.succ = 0 := by
        intro j
        by_contra hne
        have hpos : (0 : ℝ) < Complex.normSq (A 0 j.succ) := Complex.normSq_pos.mpr hne
        set t : ℝ := ((A j.succ j.succ).re + 1) / Complex.normSq (A 0 j.succ)
        let v : Fin (n + 1) → ℂ := fun i =>
          if i = 0 then -((t : ℂ) * A 0 j.succ)
          else if i = j.succ then 1 else 0
        have h0re : 0 ≤ (star v ⬝ᵥ A.mulVec v).re :=
          (Complex.le_def.mp (hA.dotProduct_mulVec_nonneg v)).1
        have hev : star v ⬝ᵥ A.mulVec v =
            star (v 0) * A 0 j.succ + A j.succ 0 * v 0 + A j.succ j.succ := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_succ]
          have hsum_j : ∀ (f : Fin n → ℂ), (∑ x : Fin n, f x * v x.succ) = f j := by
            intro f
            rw [Finset.sum_eq_single j]
            · simp [v, Fin.succ_ne_zero]
            · intro x _ hxj; simp [v, Fin.succ_ne_zero, Fin.succ_inj.ne.mpr hxj]
            · intro h; exact absurd (Finset.mem_univ _) h
          have hsum_j' : ∀ (f : Fin n → ℂ), (∑ x : Fin n, star (v x.succ) * f x) = f j := by
            intro f
            rw [Finset.sum_eq_single j]
            · simp [v, Fin.succ_ne_zero]
            · intro x _ hxj; simp [v, Fin.succ_ne_zero, Fin.succ_inj.ne.mpr hxj]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hsum_j, hsum_j']
          rw [hA00]; ring
        have hv0 : v 0 = -((t : ℂ) * A 0 j.succ) := by simp [v]
        have hstar_mul : star (A 0 j.succ) * A 0 j.succ = ((Complex.normSq (A 0 j.succ) : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj]
        have hterm1 : star (v 0) * A 0 j.succ = -(((A j.succ j.succ).re + 1 : ℝ) : ℂ) := by
          rw [hv0, star_neg, star_mul', hstar_real]
          calc
            -((t : ℂ) * star (A 0 j.succ)) * A 0 j.succ
                = -(t : ℂ) * (star (A 0 j.succ) * A 0 j.succ) := by ring
            _ = -((t * Complex.normSq (A 0 j.succ) : ℝ) : ℂ) := by rw [hstar_mul]; push_cast; ring
            _ = -(((A j.succ j.succ).re + 1 : ℝ) : ℂ) := by
                congr 2; exact div_mul_cancel₀ _ hpos.ne'
        have hterm2 : A j.succ 0 * v 0 = -(((A j.succ j.succ).re + 1 : ℝ) : ℂ) := by
          rw [hherm_ij 0 j.succ, hv0]
          calc
            star (A 0 j.succ) * -((t : ℂ) * A 0 j.succ)
                = -(t : ℂ) * (star (A 0 j.succ) * A 0 j.succ) := by ring
            _ = -((t * Complex.normSq (A 0 j.succ) : ℝ) : ℂ) := by rw [hstar_mul]; push_cast; ring
            _ = -(((A j.succ j.succ).re + 1 : ℝ) : ℂ) := by
                congr 2; exact div_mul_cancel₀ _ hpos.ne'
        rw [hev, hterm1, hterm2] at h0re
        simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at h0re
        have hjj : 0 ≤ (A j.succ j.succ).re := (Complex.le_def.mp (hdiag_nonneg j.succ)).1
        linarith
      let A' : Matrix (Fin n) (Fin n) ℂ := A.submatrix Fin.succ Fin.succ
      have hA' : A'.PosSemidef := hA.submatrix Fin.succ
      obtain ⟨R', hR'⟩ := exists_conjTranspose_mul_self_fin n A' hA'
      let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a b =>
        Fin.cases 0 (fun i => Fin.cases 0 (fun j => R' i j) b) a
      refine ⟨R, ?_⟩
      ext a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, R, hA00]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, R, hrow0 j]
      · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, R,
          hherm_ij 0 i.succ, hrow0 i]
      · have h1 := congr_fun (congr_fun hR' i) j
        simp only [A', Matrix.submatrix, Matrix.of_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply] at h1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, R,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, star_zero, zero_mul, zero_add]
        exact h1
    · have ha_pos : 0 < (A 0 0).re := lt_of_le_of_ne ha_re (Ne.symm ha0)
      set sa : ℝ := Real.sqrt (A 0 0).re
      have hsa_pos : 0 < sa := Real.sqrt_pos.mpr ha_pos
      have hsa_ne : (sa : ℂ) ≠ 0 := by exact_mod_cast hsa_pos.ne'
      have hsa_sq : (sa : ℂ) * (sa : ℂ) = A 0 0 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha_re, ha_real]
      have hA00_ne : A 0 0 ≠ 0 := by rw [← hsa_sq]; exact mul_ne_zero hsa_ne hsa_ne
      let r0 : Fin (n + 1) → ℂ := Fin.cons (sa : ℂ) (fun j => A 0 j.succ / (sa : ℂ))
      let S' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
        A i.succ j.succ - star (r0 i.succ) * r0 j.succ
      have hS'_herm : S'.IsHermitian := by
        ext i j
        simp only [S', Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul', star_star]
        rw [hherm_ij j.succ i.succ, mul_comm]
      have hS'_psd : S'.PosSemidef := by
        refine posSemidef_of_dotProduct_mulVec hS'_herm fun x => ?_
        let c : ℂ := -(∑ j : Fin n, A 0 j.succ * x j) / A 0 0
        let y : Fin (n + 1) → ℂ := Fin.cons c x
        have hy := hA.dotProduct_mulVec_nonneg y
        have hzero : A 0 0 * c + ∑ j : Fin n, A 0 j.succ * x j = 0 := by
          simp only [c]; rw [mul_div_cancel₀ _ hA00_ne]; ring
        have heq : star y ⬝ᵥ A.mulVec y = star x ⬝ᵥ S'.mulVec x := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_succ, y,
            Fin.cons_zero, Fin.cons_succ]
          rw [hzero, mul_zero, zero_add]
          have hSsum :
              ∑ i : Fin n, star (x i) * ∑ j : Fin n, S' i j * x j =
              (∑ i : Fin n, star (x i) * ∑ j : Fin n, A i.succ j.succ * x j) -
              (∑ i : Fin n, star (x i) * star (r0 i.succ)) * (∑ j : Fin n, r0 j.succ * x j) := by
            simp only [S', Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_sub]
            congr 1
            rw [Finset.sum_mul]
            congr 1; ext i
            rw [Finset.mul_sum, Finset.mul_sum]
            congr 1; ext j; ring
          have hcross :
              ∑ i : Fin n, star (x i) * (A i.succ 0 * c) =
              -((∑ i : Fin n, star (x i) * star (r0 i.succ)) * (∑ j : Fin n, r0 j.succ * x j)) := by
            have h1 : ∑ i : Fin n, star (x i) * star (r0 i.succ) =
                (∑ i : Fin n, star (x i) * A i.succ 0) / (sa : ℂ) := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              congr 1; ext i
              simp only [r0, Fin.cons_succ, div_eq_mul_inv, star_mul, star_inv₀, hstar_real,
                ← hherm_ij 0 i.succ]
              ring
            have h2 : ∑ j : Fin n, r0 j.succ * x j =
                (∑ j : Fin n, A 0 j.succ * x j) / (sa : ℂ) := by
              rw [div_eq_mul_inv, Finset.sum_mul]
              congr 1; ext j
              simp only [r0, Fin.cons_succ, div_eq_mul_inv]; ring
            rw [h1, h2]
            have hL : ∑ i : Fin n, star (x i) * (A i.succ 0 * c) =
                (∑ i : Fin n, star (x i) * A i.succ 0) * c := by
              rw [Finset.sum_mul]; congr 1; ext i; ring
            rw [hL]
            simp only [c]
            rw [div_mul_div_comm, hsa_sq]
            ring
          rw [hSsum]
          have hsplit :
              ∑ i : Fin n, star (x i) * (A i.succ 0 * c + ∑ j : Fin n, A i.succ j.succ * x j) =
              (∑ i : Fin n, star (x i) * (A i.succ 0 * c)) +
              (∑ i : Fin n, star (x i) * ∑ j : Fin n, A i.succ j.succ * x j) := by
            simp_rw [mul_add]; exact Finset.sum_add_distrib
          rw [hsplit, hcross]; ring
        rwa [heq] at hy
      obtain ⟨R', hR'⟩ := exists_conjTranspose_mul_self_fin n S' hS'_psd
      let R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of fun a b =>
        Fin.cases (r0 b) (fun i => Fin.cases 0 (fun j => R' i j) b) a
      refine ⟨R, ?_⟩
      ext a b
      refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun j => ?_) b
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, R,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, r0, Fin.cons_zero, star_zero, zero_mul,
          Finset.sum_const_zero, add_zero, hstar_real]
        exact hsa_sq.symm
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, R,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, r0, Fin.cons_zero, Fin.cons_succ,
          star_zero, zero_mul, Finset.sum_const_zero, add_zero, hstar_real]
        exact (mul_div_cancel₀ _ hsa_ne).symm
      · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, R,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, r0, Fin.cons_zero, Fin.cons_succ,
          mul_zero, Finset.sum_const_zero, add_zero, star_div₀, hstar_real]
        rw [div_mul_cancel₀ _ hsa_ne, hherm_ij 0 i.succ]
      · have h1 := congr_fun (congr_fun hR' i) j
        simp only [S', Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at h1
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, R,
          Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
        rw [← h1]; ring

/-- Every positive semidefinite complex matrix factors as `Rᴴ * R`. -/
lemma exists_conjTranspose_mul_self {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.PosSemidef) :
    ∃ R : Matrix m m ℂ, A = Rᴴ * R := by
  let e := Fintype.equivFin m
  have hA' : (A.submatrix e.symm e.symm).PosSemidef := hA.submatrix e.symm
  obtain ⟨R', hR'⟩ := exists_conjTranspose_mul_self_fin (Fintype.card m) _ hA'
  refine ⟨R'.submatrix e e, ?_⟩
  ext i j
  have h1 := congr_fun (congr_fun hR' (e i)) (e j)
  simp only [Matrix.submatrix, Matrix.of_apply, Equiv.symm_apply_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply] at h1 ⊢
  rw [h1]
  exact (Fintype.sum_equiv e (fun x => star (R' (e x) (e i)) * R' (e x) (e j))
    (fun k => star (R' k (e i)) * R' k (e j)) (fun _ => rfl)).symm

/-- Kronecker product of positive semidefinite matrices is positive semidefinite. -/
lemma kronMat_posSemidef {m₁ m₂ : Type*} [Fintype m₁] [Fintype m₂]
    [DecidableEq m₁] [DecidableEq m₂]
    {A : Matrix m₁ m₁ ℂ} {B : Matrix m₂ m₂ ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (kronMat A B).PosSemidef := by
  obtain ⟨RA, hRA⟩ := exists_conjTranspose_mul_self hA
  obtain ⟨RB, hRB⟩ := exists_conjTranspose_mul_self hB
  have h : kronMat A B = (kronMat RA RB)ᴴ * kronMat RA RB := by
    rw [kronMat_conjTranspose, kronMat_mul, ← hRA, ← hRB]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `swapMatrix d` is Hermitian. -/
lemma swapMatrix_isHermitian (d : ℕ) : (swapMatrix d).IsHermitian := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [swapMatrix, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : i' = j ∧ j' = i
  · have h' : i = j' ∧ j = i' := ⟨h.2.symm, h.1.symm⟩
    rw [if_pos h, if_pos h', star_one]
  · have h' : ¬(i = j' ∧ j = i') := fun ⟨h1, h2⟩ => h ⟨h2.symm, h1.symm⟩
    rw [if_neg h, if_neg h', star_zero]

/-- `swapMatrix d` squares to the identity. -/
lemma swapMatrix_sq (d : ℕ) : swapMatrix d * swapMatrix d = 1 := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
  rw [Finset.sum_eq_single (j, i)]
  · simp [eq_comm, and_comm]
  · intro ⟨a, b⟩ _ hab
    have h1 : ¬(i = b ∧ j = a) := fun ⟨h1, h2⟩ => hab (Prod.ext h2.symm h1.symm)
    simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Trace of `swapMatrix d` equals `d`. -/
lemma swapMatrix_trace (d : ℕ) : (swapMatrix d).trace = (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, swapMatrix, Matrix.of_apply]
  have h1 : ∑ x : Fin d × Fin d, (if x.1 = x.2 ∧ x.2 = x.1 then (1 : ℂ) else 0) =
      ∑ i : Fin d, ∑ j : Fin d, (if i = j then (1 : ℂ) else 0) := by
    rw [Fintype.sum_prod_type]
    congr 1; ext i; congr 1; ext j
    simp [eq_comm]
  rw [h1]
  simp

/-- Trace of `wernerState d α` equals `1` for `d ≥ 2` and `α ≥ -1`. -/
lemma wernerState_trace (d : ℕ) (hd : 2 ≤ d) (α : ℝ) (hα_lo : -1 ≤ α) :
    (wernerState d α).trace = 1 := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_real : (0 : ℝ) < (d : ℝ) ^ 2 + α * (d : ℝ) := by nlinarith
  have hden : (d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ) ≠ 0 := by
    exact_mod_cast hden_real.ne'
  simp only [wernerState, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one,
    Fintype.card_prod, Fintype.card_fin, swapMatrix_trace, smul_eq_mul]
  have hcard : ((d * d : ℕ) : ℂ) = (d : ℂ) ^ 2 := by push_cast; ring
  rw [hcard]
  exact inv_mul_cancel₀ hden

/-- `wernerState d α` is positive semidefinite for `d ≥ 2` and `α ∈ [-1, 1]`. -/
lemma wernerState_posSemidef (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (hα_lo : -1 ≤ α) (hα_hi : α ≤ 1) :
    (wernerState d α).PosSemidef := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_pos : (0 : ℝ) < (d : ℝ) ^ 2 + α * (d : ℝ) := by nlinarith
  have hS_herm : (swapMatrix d).IsHermitian := swapMatrix_isHermitian d
  have hS_sq : swapMatrix d * swapMatrix d = 1 := swapMatrix_sq d
  set P := (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + swapMatrix d
  set Q := (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) - swapMatrix d
  have hP : Pᴴ * P = (2 : ℂ) • P := by
    have hPh : Pᴴ = P := by
      simp [P, Matrix.conjTranspose_add, hS_herm.eq]
    rw [hPh]
    simp only [P, add_mul, mul_add, one_mul, mul_one, hS_sq]
    ext a b; simp [two_mul]; ring
  have hQ : Qᴴ * Q = (2 : ℂ) • Q := by
    have hQh : Qᴴ = Q := by
      simp [Q, Matrix.conjTranspose_sub, hS_herm.eq]
    rw [hQh]
    simp only [Q, sub_mul, mul_sub, one_mul, mul_one, hS_sq]
    ext a b; simp [two_mul]; ring
  have hdecomp :
      (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • swapMatrix d =
        (((1 + α) / 4 : ℝ) : ℂ) • (Pᴴ * P) + (((1 - α) / 4 : ℝ) : ℂ) • (Qᴴ * Q) := by
    rw [hP, hQ]
    ext a b
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  have h1 : ((((1 + α) / 4 : ℝ) : ℂ) • (Pᴴ * P)).PosSemidef := by
    rw [show (((1 + α) / 4 : ℝ) : ℂ) • (Pᴴ * P) = ((1 + α) / 4 : ℝ) • (Pᴴ * P) from rfl]
    exact (Matrix.posSemidef_conjTranspose_mul_self P).smul (by linarith)
  have h2 : ((((1 - α) / 4 : ℝ) : ℂ) • (Qᴴ * Q)).PosSemidef := by
    rw [show (((1 - α) / 4 : ℝ) : ℂ) • (Qᴴ * Q) = ((1 - α) / 4 : ℝ) • (Qᴴ * Q) from rfl]
    exact (Matrix.posSemidef_conjTranspose_mul_self Q).smul (by linarith)
  have hsum : ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • swapMatrix d).PosSemidef := by
    rw [hdecomp]; exact h1.add h2
  have hscale :
      wernerState d α = (((d : ℝ) ^ 2 + α * (d : ℝ))⁻¹ : ℝ) •
        ((1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) + (α : ℂ) • swapMatrix d) := by
    unfold wernerState
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    rfl
  rw [hscale]
  exact hsum.smul (inv_nonneg.mpr hden_pos.le)

/-- `wernerState d α` is strictly NPT whenever `d ≥ 2` and `-1 ≤ α < -1/d`. -/
lemma wernerState_isNPT (d : ℕ) (hd : 2 ≤ d) (α : ℝ)
    (hα_lo : -1 ≤ α) (hα_hi : α < -(1 : ℝ) / (d : ℝ)) :
    IsNPT (wernerState d α) := by
  intro hpsd
  let u : Fin d × Fin d → ℂ := fun (i, j) => if i = j then 1 else 0
  have hnonneg : 0 ≤ (star u ⬝ᵥ (partialTransposeB (wernerState d α)).mulVec u).re := by
    have h0 := hpsd.dotProduct_mulVec_nonneg u
    exact (Complex.le_def.mp h0).1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hden_pos : (0 : ℝ) < (d : ℝ) ^ 2 + α * (d : ℝ) := by nlinarith
  have h1ad_neg : 1 + α * (d : ℝ) < 0 := by
    have hmul := mul_lt_mul_of_pos_right hα_hi hd_pos
    rw [div_mul_cancel₀ _ hd_pos.ne'] at hmul
    linarith
  have heval : (star u ⬝ᵥ (partialTransposeB (wernerState d α)).mulVec u) =
      (((d : ℝ) * (1 + α * (d : ℝ)) / ((d : ℝ) ^ 2 + α * (d : ℝ)) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, partialTransposeB, wernerState, swapMatrix,
      Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      u, Pi.star_apply]
    have hsum :
        ∑ x : Fin d × Fin d,
          star (if x.1 = x.2 then (1 : ℂ) else 0) *
            ∑ y : Fin d × Fin d,
              (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹ *
                ((if (x.1, y.2) = (y.1, x.2) then (1 : ℂ) else 0) +
                  (α : ℂ) * (if x.1 = x.2 ∧ y.2 = y.1 then 1 else 0))) *
                (if y.1 = y.2 then 1 else 0) =
        (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹) * ((d : ℂ) + (α : ℂ) * (d : ℂ) ^ 2) := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ i : Fin d,
          ∑ j : Fin d, star (if i = j then (1 : ℂ) else 0) *
            ∑ y : Fin d × Fin d,
              (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹ *
                ((if (i, y.2) = (y.1, j) then (1 : ℂ) else 0) +
                  (α : ℂ) * (if i = j ∧ y.2 = y.1 then 1 else 0))) *
                (if y.1 = y.2 then 1 else 0) =
          (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹) * (1 + (α : ℂ) * (d : ℂ)) := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp only [↓reduceIte, star_one, one_mul, true_and, Fintype.sum_prod_type]
          have hy : ∀ a : Fin d,
              ∑ b : Fin d,
                (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹ *
                  ((if (i, b) = (a, i) then (1 : ℂ) else 0) +
                    (α : ℂ) * (if b = a then 1 else 0))) *
                  (if a = b then 1 else 0) =
              (((d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ))⁻¹) * ((if i = a then 1 else 0) + (α : ℂ)) := by
            intro a
            rw [Finset.sum_eq_single a]
            · simp [Prod.mk.injEq, eq_comm]
            · intro b _ hba; simp [Ne.symm hba]
            · intro h; exact absurd (Finset.mem_univ _) h
          simp_rw [hy]
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
          simp [mul_comm]
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum]
    push_cast
    ring
  rw [heval, Complex.ofReal_re] at hnonneg
  have hneg : (d : ℝ) * (1 + α * (d : ℝ)) / ((d : ℝ) ^ 2 + α * (d : ℝ)) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hd_pos h1ad_neg) hden_pos
  linarith

/-- Convex combination identity in Lemma 2.4: mixing `ρ(d, α_*)` with `I_{d²}/d²`
using weight `t = α (d + α_*) / (α_* (d + α))` reproduces `ρ(d, α)`. -/
lemma wernerState_depolarize_eq (d : ℕ) (hd : 2 ≤ d) (αstar α : ℝ)
    (hlo : -1 ≤ αstar) (hstar_neg : αstar < 0)
    (hα_lo : αstar ≤ α) (hα_hi : α ≤ 0) :
    let t : ℝ := α * ((d : ℝ) + αstar) / (αstar * ((d : ℝ) + α))
    0 ≤ t ∧ t ≤ 1 ∧
    wernerState d α =
      (t : ℂ) • wernerState d αstar +
      (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hda : (0 : ℝ) < (d : ℝ) + α := by linarith
  have hds : (0 : ℝ) < (d : ℝ) + αstar := by linarith
  have hden_neg : αstar * ((d : ℝ) + α) < 0 := mul_neg_of_neg_of_pos hstar_neg hda
  set t : ℝ := α * ((d : ℝ) + αstar) / (αstar * ((d : ℝ) + α))
  have ht0 : 0 ≤ t := by
    apply div_nonneg_of_nonpos
    · exact mul_nonpos_of_nonpos_of_nonneg hα_hi hds.le
    · exact hden_neg.le
  have ht1 : t ≤ 1 := by
    rw [div_le_iff_of_neg hden_neg]
    nlinarith
  refine ⟨ht0, ht1, ?_⟩
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < d).ne'
  have hda_ne : (d : ℂ) + (α : ℂ) ≠ 0 := by exact_mod_cast hda.ne'
  have hds_ne : (d : ℂ) + (αstar : ℂ) ≠ 0 := by exact_mod_cast hds.ne'
  have hstar_ne : (αstar : ℂ) ≠ 0 := by exact_mod_cast hstar_neg.ne
  have hd2a_ne : (d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ) ≠ 0 := by
    have : (d : ℂ) ^ 2 + (α : ℂ) * (d : ℂ) = (d : ℂ) * ((d : ℂ) + (α : ℂ)) := by ring
    rw [this]; exact mul_ne_zero hd_ne hda_ne
  have hd2s_ne : (d : ℂ) ^ 2 + (αstar : ℂ) * (d : ℂ) ≠ 0 := by
    have : (d : ℂ) ^ 2 + (αstar : ℂ) * (d : ℂ) = (d : ℂ) * ((d : ℂ) + (αstar : ℂ)) := by ring
    rw [this]; exact mul_ne_zero hd_ne hds_ne
  ext i j
  simp only [wernerState, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, t]
  push_cast
  field_simp [hd_ne, hda_ne, hds_ne, hstar_ne, hd2a_ne, hd2s_ne]
  ring

/-- Single-copy local depolarizing Kraus operator on Alice's side, indexed by
`Option (Fin d × Fin d × Fin d × Fin d)`. -/
def depolA (d : ℕ) (t : ℝ) :
    Option (Fin d × Fin d × Fin d × Fin d) → Matrix (Fin d) (Fin d) ℂ
  | none => ((Real.sqrt t : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)
  | some (i, a, _, _) =>
      ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) •
        Matrix.of fun r c => if r = i ∧ c = a then 1 else 0

/-- Single-copy local depolarizing Kraus operator on Bob's side. -/
def depolB (d : ℕ) :
    Option (Fin d × Fin d × Fin d × Fin d) → Matrix (Fin d) (Fin d) ℂ
  | none => (1 : Matrix (Fin d) (Fin d) ℂ)
  | some (_, _, j, b) => Matrix.of fun r c => if r = j ∧ c = b then 1 else 0

/-- Single-copy depolarizing Kraus operators are trace-preserving. -/
lemma depol_tp (d : ℕ) (hd : 1 ≤ d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∑ s : Option (Fin d × Fin d × Fin d × Fin d),
      kronMat ((depolA d t s)ᴴ * depolA d t s) ((depolB d s)ᴴ * depolB d s) = 1 := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hd_ne : (d : ℂ) ≠ 0 := by exact_mod_cast hd_pos.ne'
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
    rw [Complex.star_def, Complex.conj_ofReal]
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  rw [Fintype.sum_option]
  simp only [Matrix.add_apply, Matrix.sum_apply, kronMat, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, depolA, depolB, Matrix.one_apply,
    Prod.mk.injEq, star_mul, hstar_real]
  have hnone :
      (∑ x : Fin d, star (if x = r1 then (1 : ℂ) else 0) * ((Real.sqrt t : ℝ) : ℂ) *
        (((Real.sqrt t : ℝ) : ℂ) * (if x = c1 then 1 else 0))) *
      (∑ x : Fin d, star (if x = r2 then (1 : ℂ) else 0) * (if x = c2 then 1 else 0)) =
      (t : ℂ) * (if r1 = c1 ∧ r2 = c2 then 1 else 0) := by
    have h1 : ∑ x : Fin d, star (if x = r1 then (1 : ℂ) else 0) * ((Real.sqrt t : ℝ) : ℂ) *
        (((Real.sqrt t : ℝ) : ℂ) * (if x = c1 then 1 else 0)) =
        (t : ℂ) * (if r1 = c1 then 1 else 0) := by
      rw [Finset.sum_eq_single r1]
      · simp only [↓reduceIte, star_one, one_mul]
        by_cases h : r1 = c1
        · simp only [h, ↓reduceIte, mul_one]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]
        · simp [h]
      · intro x _ hxr; simp [hxr]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ x : Fin d, star (if x = r2 then (1 : ℂ) else 0) * (if x = c2 then 1 else 0) =
        if r2 = c2 then 1 else 0 := by
      rw [Finset.sum_eq_single r2]
      · by_cases h : r2 = c2 <;> simp [h]
      · intro x _ hxr; simp [hxr]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h1, h2]
    by_cases h1c : r1 = c1 <;> by_cases h2c : r2 = c2 <;> simp [h1c, h2c]
  have hsome :
      ∑ p : Fin d × Fin d × Fin d × Fin d,
        (∑ x : Fin d,
          star (if x = p.1 ∧ r1 = p.2.1 then (1 : ℂ) else 0) *
            ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
              (if x = p.1 ∧ c1 = p.2.1 then 1 else 0))) *
        (∑ x : Fin d,
          star (if x = p.2.2.1 ∧ r2 = p.2.2.2 then (1 : ℂ) else 0) *
            (if x = p.2.2.1 ∧ c2 = p.2.2.2 then 1 else 0)) =
      (1 - (t : ℂ)) * (if r1 = c1 ∧ r2 = c2 then 1 else 0) := by
    have hterm : ∀ p : Fin d × Fin d × Fin d × Fin d,
        (∑ x : Fin d,
          star (if x = p.1 ∧ r1 = p.2.1 then (1 : ℂ) else 0) *
            ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
              (if x = p.1 ∧ c1 = p.2.1 then 1 else 0))) *
        (∑ x : Fin d,
          star (if x = p.2.2.1 ∧ r2 = p.2.2.2 then (1 : ℂ) else 0) *
            (if x = p.2.2.1 ∧ c2 = p.2.2.2 then 1 else 0)) =
        (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) *
          (if r1 = p.2.1 ∧ c1 = p.2.1 ∧ r2 = p.2.2.2 ∧ c2 = p.2.2.2 then 1 else 0) := by
      rintro ⟨i, a, j, b⟩
      have hA : ∑ x : Fin d,
          star (if x = i ∧ r1 = a then (1 : ℂ) else 0) *
            ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
            (((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
              (if x = i ∧ c1 = a then 1 else 0)) =
          (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) * (if r1 = a ∧ c1 = a then 1 else 0) := by
        rw [Finset.sum_eq_single i]
        · simp only [true_and]
          by_cases h1 : r1 = a <;> by_cases h2 : c1 = a
          · simp only [h1, h2, ↓reduceIte, star_one, one_mul, mul_one, and_self]
            rw [← Complex.ofReal_mul]; congr 1
            rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith), sq]
          · simp [h1, h2]
          · simp [h1, h2]
          · simp [h1, h2]
        · intro x _ hxi; simp [hxi]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hB : ∑ x : Fin d,
          star (if x = j ∧ r2 = b then (1 : ℂ) else 0) *
            (if x = j ∧ c2 = b then 1 else 0) =
          if r2 = b ∧ c2 = b then 1 else 0 := by
        rw [Finset.sum_eq_single j]
        · simp only [true_and]
          by_cases h1 : r2 = b <;> by_cases h2 : c2 = b <;> simp [h1, h2]
        · intro x _ hxj; simp [hxj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hA, hB]
      by_cases h1 : r1 = a ∧ c1 = a <;> by_cases h2 : r2 = b ∧ c2 = b <;>
        simp [h1, h2, and_assoc]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    simp only [Fintype.sum_prod_type]
    have hcnt : ∑ _i : Fin d, ∑ a : Fin d, ∑ _j : Fin d, ∑ b : Fin d,
        (if r1 = a ∧ c1 = a ∧ r2 = b ∧ c2 = b then (1 : ℂ) else 0) =
        (d : ℂ) ^ 2 * (if r1 = c1 ∧ r2 = c2 then 1 else 0) := by
      have hinner : ∀ a : Fin d, ∑ _j : Fin d, ∑ b : Fin d,
          (if r1 = a ∧ c1 = a ∧ r2 = b ∧ c2 = b then (1 : ℂ) else 0) =
          (d : ℂ) * (if r1 = a ∧ c1 = a ∧ r2 = c2 then 1 else 0) := by
        intro a
        have hb : ∑ b : Fin d, (if r1 = a ∧ c1 = a ∧ r2 = b ∧ c2 = b then (1 : ℂ) else 0) =
            if r1 = a ∧ c1 = a ∧ r2 = c2 then 1 else 0 := by
          rw [Finset.sum_eq_single r2]
          · by_cases h : r1 = a ∧ c1 = a ∧ r2 = c2
            · rcases h with ⟨h1, h2, h3⟩
              simp only [h1, h2, h3, ↓reduceIte, and_self]
            · simp only [h, ↓reduceIte]
              split_ifs with h'
              · exfalso; exact h ⟨h'.1, h'.2.1, h'.2.2.2.symm⟩
              · rfl
          · intro b _ hbr; simp [Ne.symm hbr]
          · intro h; exact absurd (Finset.mem_univ _) h
        simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp_rw [hinner]
      have ha : ∑ a : Fin d, (d : ℂ) * (if r1 = a ∧ c1 = a ∧ r2 = c2 then (1 : ℂ) else 0) =
          (d : ℂ) * (if r1 = c1 ∧ r2 = c2 then 1 else 0) := by
        rw [← Finset.mul_sum, Finset.sum_eq_single r1]
        · by_cases h : r1 = c1 ∧ r2 = c2
          · rcases h with ⟨h1, h2⟩
            simp only [h1, h2, ↓reduceIte, and_self]
          · simp only [h, ↓reduceIte]
            split_ifs with h'
            · exfalso; exact h ⟨h'.2.1.symm, h'.2.2⟩
            · rfl
        · intro a _ har; simp [Ne.symm har]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hcnt]
    push_cast
    field_simp [hd_ne]
  rw [hnone, hsome]
  ring

/-- Single-copy depolarizing channel maps any unit-trace matrix `X` to `t X + ((1-t)/d²) I_{d²}`. -/
lemma depol_apply (d : ℕ) (hd : 1 ≤ d) (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (X : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (hX : X.trace = 1) :
    ∑ s : Option (Fin d × Fin d × Fin d × Fin d),
      kronMat (depolA d t s) (depolB d s) * X * (kronMat (depolA d t s) (depolB d s))ᴴ =
      (t : ℂ) • X + (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) • 1 := by
  have hstar_real : ∀ r : ℝ, star (r : ℂ) = (r : ℂ) := fun r => by
    rw [Complex.star_def, Complex.conj_ofReal]
  ext ⟨r1, r2⟩ ⟨c1, c2⟩
  rw [Fintype.sum_option]
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, kronMat, Matrix.of_apply, depolA, depolB,
    Matrix.one_apply, Prod.mk.injEq, star_mul, hstar_real]
  have hnone :
      ∑ x : Fin d × Fin d,
        (∑ y : Fin d × Fin d,
          (((Real.sqrt t : ℝ) : ℂ) * (if r1 = y.1 then 1 else 0) *
            (if r2 = y.2 then 1 else 0)) * X y x) *
        (star (if c2 = x.2 then (1 : ℂ) else 0) *
          (star (if c1 = x.1 then (1 : ℂ) else 0) * ((Real.sqrt t : ℝ) : ℂ))) =
      (t : ℂ) * X (r1, r2) (c1, c2) := by
    rw [Finset.sum_eq_single (c1, c2)]
    · rw [Finset.sum_eq_single (r1, r2)]
      · simp only [↓reduceIte, mul_one, star_one, one_mul]
        have hsq : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht0]
        calc
          ((Real.sqrt t : ℝ) : ℂ) * X (r1, r2) (c1, c2) * ((Real.sqrt t : ℝ) : ℂ)
              = (((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ)) * X (r1, r2) (c1, c2) := by ring
          _ = (t : ℂ) * X (r1, r2) (c1, c2) := by rw [hsq]
      · intro ⟨y1, y2⟩ _ hy
        by_cases h1 : r1 = y1
        · have h2 : r2 ≠ y2 := fun h2 => hy (Prod.ext h1.symm h2.symm)
          simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro ⟨x1, x2⟩ _ hx
      by_cases h1 : c1 = x1
      · have h2 : c2 ≠ x2 := fun h2 => hx (Prod.ext h1.symm h2.symm)
        simp [h2]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsome :
      ∑ p : Fin d × Fin d × Fin d × Fin d,
        ∑ x : Fin d × Fin d,
          (∑ y : Fin d × Fin d,
            (((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
              (if r1 = p.1 ∧ y.1 = p.2.1 then 1 else 0) *
              (if r2 = p.2.2.1 ∧ y.2 = p.2.2.2 then 1 else 0)) * X y x) *
          (star (if c2 = p.2.2.1 ∧ x.2 = p.2.2.2 then (1 : ℂ) else 0) *
            (star (if c1 = p.1 ∧ x.1 = p.2.1 then (1 : ℂ) else 0) *
              ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ))) =
      (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) * (if r1 = c1 ∧ r2 = c2 then 1 else 0) := by
    have hterm : ∀ p : Fin d × Fin d × Fin d × Fin d,
        ∑ x : Fin d × Fin d,
          (∑ y : Fin d × Fin d,
            (((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
              (if r1 = p.1 ∧ y.1 = p.2.1 then 1 else 0) *
              (if r2 = p.2.2.1 ∧ y.2 = p.2.2.2 then 1 else 0)) * X y x) *
          (star (if c2 = p.2.2.1 ∧ x.2 = p.2.2.2 then (1 : ℂ) else 0) *
            (star (if c1 = p.1 ∧ x.1 = p.2.1 then (1 : ℂ) else 0) *
              ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ))) =
        (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) *
          (if r1 = p.1 ∧ c1 = p.1 ∧ r2 = p.2.2.1 ∧ c2 = p.2.2.1
            then X (p.2.1, p.2.2.2) (p.2.1, p.2.2.2) else 0) := by
      rintro ⟨i, a, j, b⟩
      rw [Finset.sum_eq_single (a, b)]
      · rw [Finset.sum_eq_single (a, b)]
        · simp only [and_true]
          have hsq : ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
              ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) =
              (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul]; congr 1
            rw [div_mul_div_comm, Real.mul_self_sqrt (by linarith), sq]
          by_cases h : r1 = i ∧ c1 = i ∧ r2 = j ∧ c2 = j
          · rcases h with ⟨h1, h2, h3, h4⟩
            simp only [h1, h2, h3, h4, ↓reduceIte, mul_one, one_mul, star_one, and_self]
            calc
              ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) * X (a, b) (a, b) *
                  ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ)
                  = (((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ) *
                      ((Real.sqrt (1 - t) / (d : ℝ) : ℝ) : ℂ)) * X (a, b) (a, b) := by ring
              _ = (((1 - t) / (d : ℝ) ^ 2 : ℝ) : ℂ) * X (a, b) (a, b) := by rw [hsq]
          · simp only [h, ↓reduceIte, mul_zero]
            by_cases h1 : r1 = i
            · by_cases h2 : c1 = i
              · by_cases h3 : r2 = j
                · have h4 : c2 ≠ j := fun h4 => h ⟨h1, h2, h3, h4⟩
                  simp [h4]
                · simp [h3]
              · simp [h2]
            · simp [h1]
        · intro ⟨y1, y2⟩ _ hy
          by_cases h1 : y1 = a
          · have h2 : y2 ≠ b := fun h2 => hy (Prod.ext h1 h2)
            simp [h2]
          · simp [h1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro ⟨x1, x2⟩ _ hx
        by_cases h1 : x1 = a
        · have h2 : x2 ≠ b := fun h2 => hx (Prod.ext h1 h2)
          simp [h2]
        · simp [h1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single r1]
    · simp only [true_and]
      have htr : ∑ a : Fin d, ∑ j : Fin d, ∑ b : Fin d,
          (if c1 = r1 ∧ r2 = j ∧ c2 = j then X (a, b) (a, b) else 0) =
          if r1 = c1 ∧ r2 = c2 then X.trace else 0 := by
        by_cases h : r1 = c1 ∧ r2 = c2
        · rcases h with ⟨h1, h2⟩
          subst h1; subst h2
          simp only [↓reduceIte, true_and, and_self]
          have hinner : ∀ a : Fin d, ∑ j : Fin d, ∑ b : Fin d,
              (if r2 = j then X (a, b) (a, b) else 0) =
              ∑ b : Fin d, X (a, b) (a, b) := by
            intro a
            rw [Finset.sum_eq_single r2]
            · simp
            · intro j _ hj; simp [Ne.symm hj]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          simp_rw [hinner]
          exact (Fintype.sum_prod_type (fun p : Fin d × Fin d => X p p)).symm
        · simp only [h, ↓reduceIte]
          apply Finset.sum_eq_zero; intro a _
          apply Finset.sum_eq_zero; intro j _
          apply Finset.sum_eq_zero; intro b _
          split_ifs with h'
          · exfalso; exact h ⟨h'.1.symm, h'.2.1.trans h'.2.2.symm⟩
          · rfl
      rw [htr, hX]
    · intro i _ hi
      apply Finset.sum_eq_zero; intro a _
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro b _
      simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hnone, hsome]

/-- **Lemma 2.4 (Local Depolarizing Monotonicity)**.
If `ρ(d, α_*)` satisfies a universal separable Bell-fidelity bound `c` for all `n ≥ 1`,
then `ρ(d, α)` satisfies the exact same bound `c` for every `α ∈ [α_*, 0]`. -/
lemma lemma_2_4_depolarizing_monotonicity (d : ℕ) (hd : 2 ≤ d) (αstar α c : ℝ)
    (hlo : -1 ≤ αstar) (hstar_neg : αstar < 0)
    (hα_lo : αstar ≤ α) (hα_hi : α ≤ 0)
    (hbound : ∀ (n : ℕ), 1 ≤ n → ∀ (E : SeparableOp d n),
      0 < (applySeparableOp E (tensorPower n (wernerState d αstar))).trace.re →
      ∀ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ →
        bellFidelity ψ
          (((applySeparableOp E (tensorPower n (wernerState d αstar))).trace)⁻¹ •
            applySeparableOp E (tensorPower n (wernerState d αstar))) ≤ c) :
    ∀ (n : ℕ), 1 ≤ n → ∀ (E : SeparableOp d n),
      0 < (applySeparableOp E (tensorPower n (wernerState d α))).trace.re →
      ∀ (ψ : Fin 2 × Fin 2 → ℂ), IsMaxEntangledTwoQubit ψ →
        bellFidelity ψ
          (((applySeparableOp E (tensorPower n (wernerState d α))).trace)⁻¹ •
            applySeparableOp E (tensorPower n (wernerState d α))) ≤ c := by
  have ⟨ht0, ht1, hmix⟩ := wernerState_depolarize_eq d hd αstar α hlo hstar_neg hα_lo hα_hi
  set t : ℝ := α * ((d : ℝ) + αstar) / (αstar * ((d : ℝ) + α))
  intro n hn E htr ψ hψ
  let S := Fin n → Option (Fin d × Fin d × Fin d × Fin d)
  let LA (s : S) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    Matrix.of fun a a' => ∏ k : Fin n, depolA d t (s k) (a k) (a' k)
  let LB (s : S) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
    Matrix.of fun b b' => ∏ k : Fin n, depolB d (s k) (b k) (b' k)
  have htp_n : ∑ s : S, kronMat ((LA s)ᴴ * LA s) ((LB s)ᴴ * LB s) = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sum_apply, kronMat, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, LA, LB]
    have hprod_eq : ∀ s : S,
        (∑ x : Fin n → Fin d, star (∏ k : Fin n, depolA d t (s k) (x k) (a k)) *
          ∏ k : Fin n, depolA d t (s k) (x k) (a' k)) *
        (∑ y : Fin n → Fin d, star (∏ k : Fin n, depolB d (s k) (y k) (b k)) *
          ∏ k : Fin n, depolB d (s k) (y k) (b' k)) =
        ∏ k : Fin n,
          (kronMat ((depolA d t (s k))ᴴ * depolA d t (s k))
                   ((depolB d (s k))ᴴ * depolB d (s k))) (a k, b k) (a' k, b' k) := by
      intro s
      have hA : ∑ x : Fin n → Fin d, star (∏ k : Fin n, depolA d t (s k) (x k) (a k)) *
          ∏ k : Fin n, depolA d t (s k) (x k) (a' k) =
          ∏ k : Fin n, ∑ x : Fin d, star (depolA d t (s k) x (a k)) * depolA d t (s k) x (a' k) := by
        simp_rw [star_prod, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun k x => star (depolA d t (s k) x (a k)) *
          depolA d t (s k) x (a' k))).symm
      have hB : ∑ y : Fin n → Fin d, star (∏ k : Fin n, depolB d (s k) (y k) (b k)) *
          ∏ k : Fin n, depolB d (s k) (y k) (b' k) =
          ∏ k : Fin n, ∑ y : Fin d, star (depolB d (s k) y (b k)) * depolB d (s k) y (b' k) := by
        simp_rw [star_prod, ← Finset.prod_mul_distrib]
        exact (Fintype.prod_sum (fun k y => star (depolB d (s k) y (b k)) *
          depolB d (s k) y (b' k))).symm
      rw [hA, hB, ← Finset.prod_mul_distrib]
      rfl
    simp_rw [hprod_eq]
    have hps : ∑ s : S, ∏ k : Fin n,
        (kronMat ((depolA d t (s k))ᴴ * depolA d t (s k))
                 ((depolB d (s k))ᴴ * depolB d (s k))) (a k, b k) (a' k, b' k) =
        ∏ k : Fin n, ∑ u : Option (Fin d × Fin d × Fin d × Fin d),
          (kronMat ((depolA d t u)ᴴ * depolA d t u)
                   ((depolB d u)ᴴ * depolB d u)) (a k, b k) (a' k, b' k) :=
      (Fintype.prod_sum (fun k u =>
        (kronMat ((depolA d t u)ᴴ * depolA d t u)
                 ((depolB d u)ᴴ * depolB d u)) (a k, b k) (a' k, b' k))).symm
    rw [hps]
    have h1 := depol_tp d (by omega) t ht0 ht1
    have hfactor : ∀ k : Fin n,
        ∑ u : Option (Fin d × Fin d × Fin d × Fin d),
          (kronMat ((depolA d t u)ᴴ * depolA d t u) ((depolB d u)ᴴ * depolB d u))
            (a k, b k) (a' k, b' k) =
        if a k = a' k ∧ b k = b' k then 1 else 0 := by
      intro k
      have hk := congr_fun (congr_fun h1 (a k, b k)) (a' k, b' k)
      simpa [Matrix.sum_apply, Matrix.one_apply, Prod.mk.injEq] using hk
    simp_rw [hfactor]
    by_cases hab : a = a' ∧ b = b'
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      have hex : ∃ k : Fin n, ¬(a k = a' k ∧ b k = b' k) := by
        by_contra hall
        apply hab
        exact ⟨funext fun k => (not_not.mp fun h => hall ⟨k, fun h2 => h h2.1⟩),
               funext fun k => (not_not.mp fun h => hall ⟨k, fun h2 => h h2.2⟩)⟩
      rcases hex with ⟨k, hk⟩
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])
  have happly_n :
      ∑ s : S, kronMat (LA s) (LB s) * tensorPower n (wernerState d αstar) *
        (kronMat (LA s) (LB s))ᴴ = tensorPower n (wernerState d α) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, kronMat,
      Matrix.of_apply, tensorPower, LA, LB]
    have hterm : ∀ s : S,
        ∑ x : (Fin n → Fin d) × (Fin n → Fin d),
          (∑ y : (Fin n → Fin d) × (Fin n → Fin d),
            ((∏ k, depolA d t (s k) (a k) (y.1 k)) * (∏ k, depolB d (s k) (b k) (y.2 k))) *
              ∏ k, wernerState d αstar (y.1 k, y.2 k) (x.1 k, x.2 k)) *
          star ((∏ k, depolA d t (s k) (a' k) (x.1 k)) * (∏ k, depolB d (s k) (b' k) (x.2 k))) =
        ∏ k : Fin n,
          (kronMat (depolA d t (s k)) (depolB d (s k)) * wernerState d αstar *
            (kronMat (depolA d t (s k)) (depolB d (s k)))ᴴ) (a k, b k) (a' k, b' k) := by
      intro s
      let e : ((Fin n → Fin d) × (Fin n → Fin d)) ≃ (Fin n → Fin d × Fin d) :=
        { toFun := fun p k => (p.1 k, p.2 k)
          invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have heq_y : ∀ x : (Fin n → Fin d) × (Fin n → Fin d),
          ∑ y : (Fin n → Fin d) × (Fin n → Fin d),
            ((∏ k, depolA d t (s k) (a k) (y.1 k)) * (∏ k, depolB d (s k) (b k) (y.2 k))) *
              ∏ k, wernerState d αstar (y.1 k, y.2 k) (x.1 k, x.2 k) =
          ∏ k : Fin n, ∑ yk : Fin d × Fin d,
            depolA d t (s k) (a k) yk.1 * depolB d (s k) (b k) yk.2 *
              wernerState d αstar yk (x.1 k, x.2 k) := by
        intro x
        have h1 :
            ∑ y : (Fin n → Fin d) × (Fin n → Fin d),
              ((∏ k, depolA d t (s k) (a k) (y.1 k)) * (∏ k, depolB d (s k) (b k) (y.2 k))) *
                ∏ k, wernerState d αstar (y.1 k, y.2 k) (x.1 k, x.2 k) =
            ∑ f : Fin n → Fin d × Fin d,
              ∏ k : Fin n,
                depolA d t (s k) (a k) (f k).1 * depolB d (s k) (b k) (f k).2 *
                  wernerState d αstar (f k) (x.1 k, x.2 k) := by
          refine Fintype.sum_equiv e _ _ fun y => ?_
          simp only [← Finset.prod_mul_distrib, e, Equiv.coe_fn_mk]
        rw [h1]
        exact (Fintype.prod_sum (fun k (yk : Fin d × Fin d) =>
          depolA d t (s k) (a k) yk.1 * depolB d (s k) (b k) yk.2 *
            wernerState d αstar yk (x.1 k, x.2 k))).symm
      simp_rw [heq_y]
      have h2 :
          ∑ x : (Fin n → Fin d) × (Fin n → Fin d),
            (∏ k : Fin n, ∑ yk : Fin d × Fin d,
              depolA d t (s k) (a k) yk.1 * depolB d (s k) (b k) yk.2 *
                wernerState d αstar yk (x.1 k, x.2 k)) *
            star ((∏ k, depolA d t (s k) (a' k) (x.1 k)) *
                  (∏ k, depolB d (s k) (b' k) (x.2 k))) =
          ∑ f : Fin n → Fin d × Fin d,
            ∏ k : Fin n,
              (∑ yk : Fin d × Fin d,
                depolA d t (s k) (a k) yk.1 * depolB d (s k) (b k) yk.2 *
                  wernerState d αstar yk (f k)) *
              (star (depolB d (s k) (b' k) (f k).2) * star (depolA d t (s k) (a' k) (f k).1)) := by
        refine Fintype.sum_equiv e _ _ fun x => ?_
        simp only [star_mul, star_prod, ← Finset.prod_mul_distrib, e, Equiv.coe_fn_mk]
      rw [h2]
      have hpsx :
          ∑ f : Fin n → Fin d × Fin d,
            ∏ k : Fin n,
              (∑ yk : Fin d × Fin d,
                depolA d t (s k) (a k) yk.1 * depolB d (s k) (b k) yk.2 *
                  wernerState d αstar yk (f k)) *
              (star (depolB d (s k) (b' k) (f k).2) * star (depolA d t (s k) (a' k) (f k).1)) =
          ∏ k : Fin n, ∑ xk : Fin d × Fin d,
            (∑ yk : Fin d × Fin d,
              depolA d t (s k) (a k) yk.1 * depolB d (s k) (b k) yk.2 *
                wernerState d αstar yk xk) *
            (star (depolB d (s k) (b' k) xk.2) * star (depolA d t (s k) (a' k) xk.1)) :=
        (Fintype.prod_sum (fun k (xk : Fin d × Fin d) =>
          (∑ yk : Fin d × Fin d,
            depolA d t (s k) (a k) yk.1 * depolB d (s k) (b k) yk.2 *
              wernerState d αstar yk xk) *
          (star (depolB d (s k) (b' k) xk.2) * star (depolA d t (s k) (a' k) xk.1)))).symm
      rw [hpsx]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kronMat, Matrix.of_apply, star_mul]
    simp_rw [hterm]
    have hps2 :
        ∑ s : S, ∏ k : Fin n,
          (kronMat (depolA d t (s k)) (depolB d (s k)) * wernerState d αstar *
            (kronMat (depolA d t (s k)) (depolB d (s k)))ᴴ) (a k, b k) (a' k, b' k) =
        ∏ k : Fin n, ∑ u : Option (Fin d × Fin d × Fin d × Fin d),
          (kronMat (depolA d t u) (depolB d u) * wernerState d αstar *
            (kronMat (depolA d t u) (depolB d u))ᴴ) (a k, b k) (a' k, b' k) :=
      (Fintype.prod_sum (fun k u =>
        (kronMat (depolA d t u) (depolB d u) * wernerState d αstar *
          (kronMat (depolA d t u) (depolB d u))ᴴ) (a k, b k) (a' k, b' k))).symm
    rw [hps2]
    have h1 := depol_apply d (by omega) t ht0 ht1 (wernerState d αstar)
      (wernerState_trace d hd αstar hlo)
    rw [← hmix] at h1
    refine Finset.prod_congr rfl fun k _ => ?_
    have hk := congr_fun (congr_fun h1 (a k, b k)) (a' k, b' k)
    simpa [Matrix.sum_apply] using hk
  let eIdx := Fintype.equivFin (Fin E.m × S)
  let E' : SeparableOp d n :=
    { m := Fintype.card (Fin E.m × S)
      A := fun i => E.A (eIdx.symm i).1 * LA (eIdx.symm i).2
      B := fun i => E.B (eIdx.symm i).1 * LB (eIdx.symm i).2
      traceNonIncreasing := by
        have hsum_eq :
            ∑ i : Fin (Fintype.card (Fin E.m × S)),
              kronMat ((E.A (eIdx.symm i).1 * LA (eIdx.symm i).2)ᴴ *
                        (E.A (eIdx.symm i).1 * LA (eIdx.symm i).2))
                      ((E.B (eIdx.symm i).1 * LB (eIdx.symm i).2)ᴴ *
                        (E.B (eIdx.symm i).1 * LB (eIdx.symm i).2)) =
            ∑ s : S, (kronMat (LA s) (LB s))ᴴ *
              (∑ r : Fin E.m, kronMat ((E.A r)ᴴ * E.A r) ((E.B r)ᴴ * E.B r)) *
              kronMat (LA s) (LB s) := by
          rw [Fintype.sum_equiv eIdx.symm _ (fun p : Fin E.m × S =>
            kronMat ((E.A p.1 * LA p.2)ᴴ * (E.A p.1 * LA p.2))
                    ((E.B p.1 * LB p.2)ᴴ * (E.B p.1 * LB p.2))) (fun _ => rfl)]
          rw [Fintype.sum_prod_type_right]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [Matrix.conjTranspose_mul, kronMat_conjTranspose, kronMat_mul, Matrix.mul_assoc]
        have hdiff :
            (1 : Matrix ((Fin n → Fin d) × (Fin n → Fin d))
                        ((Fin n → Fin d) × (Fin n → Fin d)) ℂ) -
              ∑ i : Fin (Fintype.card (Fin E.m × S)),
                kronMat ((E.A (eIdx.symm i).1 * LA (eIdx.symm i).2)ᴴ *
                          (E.A (eIdx.symm i).1 * LA (eIdx.symm i).2))
                        ((E.B (eIdx.symm i).1 * LB (eIdx.symm i).2)ᴴ *
                          (E.B (eIdx.symm i).1 * LB (eIdx.symm i).2)) =
            ∑ s : S, (kronMat (LA s) (LB s))ᴴ *
              ((1 : Matrix _ _ ℂ) -
                ∑ r : Fin E.m, kronMat ((E.A r)ᴴ * E.A r) ((E.B r)ᴴ * E.B r)) *
              kronMat (LA s) (LB s) := by
          rw [hsum_eq]
          conv_lhs => rw [← htp_n]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [mul_sub, sub_mul, mul_one, kronMat_conjTranspose, kronMat_mul]
        rw [hdiff]
        refine Finset.sum_induction _ (fun M : Matrix _ _ ℂ => M.PosSemidef)
          (fun _ _ ha hb => ha.add hb) Matrix.PosSemidef.zero (fun s _ => ?_)
        simpa [Matrix.mul_assoc] using E.traceNonIncreasing.conjTranspose_mul_mul_same
          (kronMat (LA s) (LB s)) }
  have hE'_eq : applySeparableOp E' (tensorPower n (wernerState d αstar)) =
      applySeparableOp E (tensorPower n (wernerState d α)) := by
    simp only [applySeparableOp, E']
    rw [Fintype.sum_equiv eIdx.symm _ (fun p : Fin E.m × S =>
      kronMat (E.A p.1 * LA p.2) (E.B p.1 * LB p.2) *
        tensorPower n (wernerState d αstar) *
        (kronMat (E.A p.1 * LA p.2) (E.B p.1 * LB p.2))ᴴ) (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← happly_n, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← kronMat_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  rw [← hE'_eq] at htr ⊢
  exact hbound n hn E' htr ψ hψ

end Entanglement

end
