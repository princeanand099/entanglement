/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.Amplification

/-!
# Section 3.2: Generalized Choi-Sandwich Undistillability Criterion (Proposition 3.4)

This module proves Proposition 3.4 (`proposition_3_4_choi_sandwich`), combining
`lemma_3_3_amplification`, local unitary absorption, AM-GM, Cauchy–Schwarz, and the
quadratic SOS bound to establish the universal Bell-fidelity ceiling `(1 + √2) / 4`.
-/

noncomputable section

open scoped Matrix ComplexOrder BigOperators

namespace Entanglement

/-- **Proposition 3.4 (Generalized Choi-Sandwich Undistillability Criterion)**.
If local PSD Choi matrices `JL, JM` produce a nonzero bipartite state `ρ = R_1 / Tr(R_1)` and
there exists `Q` satisfying the four single-copy sandwich conditions (3.1)–(3.4), then for every
`n ≥ 1`, every separable operation `E : SeparableOp d n` with `0 < (Tr E(ρ^{⊗ n})).re`, and every
maximally entangled two-qubit Bell state `ψ`, the normalized output fidelity satisfies
`⟨ψ | τ | ψ⟩ ≤ (1 + √2) / 4`. -/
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
  -- Absorb local unitary `Uᴴ` into Alice's Kraus operators `A'_r = Uᴴ * E.A r`
  let A' : Fin E.m → Matrix (Fin 2) (Fin n → Fin d) ℂ := fun r => Uᴴ * E.A r
  let B' : Fin E.m → Matrix (Fin 2) (Fin n → Fin d) ℂ := E.B
  let τ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ r : Fin E.m, kronMat (A' r) (B' r) * tensorPower n ρ * (kronMat (A' r) (B' r))ᴴ
  let U1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := kronMat U (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hU1_eq : applySeparableOp E (tensorPower n ρ) = U1 * τ * U1ᴴ := by
    simp only [applySeparableOp, τ, U1, A', B', Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [kronMat_conjTranspose, kronMat_conjTranspose, Matrix.conjTranspose_one]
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
  -- Relate `Rn` (on `Fin n → Fin d × Fin d`) to `(c^n) • tensorPower n ρ` (on `(Fin n → Fin d) × (Fin n → Fin d)`)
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
      exact (Fintype.prod_sum (fun (k : Fin n) (bk : Fin D × Fin D) =>
        J (a k, p k) (bk, q k) * (maxEntVec D (a k) * star (maxEntVec D bk)))).symm
    simp_rw [h1]
    rw [← Fintype.prod_sum (fun (k : Fin n) (ak : Fin D × Fin D) =>
      ∑ bk : Fin D × Fin D, J (ak, p k) (bk, q k) * (maxEntVec D ak * star (maxEntVec D bk)))]
    have hsingle : ∀ k : Fin n,
        ∑ ak : Fin D × Fin D, ∑ bk : Fin D × Fin D,
          J (ak, p k) (bk, q k) * (maxEntVec D ak * star (maxEntVec D bk)) =
        (c : ℂ) * ρ (p k) (q k) := by
      intro k
      have hk := congr_fun (congr_fun hρ (p k)) (q k)
      simpa [J, choiApply, ketBra, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul] using hk
    simp_rw [hsingle, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  -- Per-Kraus-term bounds from `lemma_3_3_amplification`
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
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.trace,
        Finset.sum_unique]
      exact hτ_entry i1 i2 i1 i2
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
  -- Aggregate over `r : Fin E.m` using triangle inequality and Cauchy–Schwarz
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
  -- Cauchy–Schwarz on `∑ r, √(s_r * q_r) ≤ √(S * Q_tot)`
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
  -- Compute `bellFidelity` via `U1` invariance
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
      rw [Matrix.mulVec_mulVec, hK]
      congr 2
      calc
        U1ᴴ * (U1 * τ * U1ᴴ * U1) = (U1ᴴ * U1) * τ * (U1ᴴ * U1) := by simp only [Matrix.mul_assoc]
        _ = τ := by rw [hU1_unit, Matrix.one_mul, Matrix.mul_one]
    have hφ_eval : (star φ ⬝ᵥ τ.mulVec φ).re =
        (S + (τ (0, 0) (1, 1)).re + (τ (1, 1) (0, 0)).re) / 2 := by
      have hstar_s2 : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      have hinv2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      have h10 : (1 : Fin 2) ≠ (0 : Fin 2) := Ne.symm Fin.zero_ne_one
      have hsum : star φ ⬝ᵥ τ.mulVec φ =
          (2 : ℂ)⁻¹ * (τ (0, 0) (0, 0) + τ (1, 1) (1, 1) + τ (0, 0) (1, 1) + τ (1, 1) (0, 0)) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, φ, Fintype.sum_prod_type,
          Fin.sum_univ_two, ↓reduceIte, Fin.zero_ne_one, h10, zero_mul, mul_zero,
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
    rw [bellFidelity, hψ_eq, hU1_eq, ← hτ_tr, Matrix.smul_mulVec, dotProduct_smul,
      smul_eq_mul, hdot_inv, ← htr_real]
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, hφ_eval]
    ring
  -- `τ` is Hermitian so `(τ (1, 1) (0, 0)).re = (τ (0, 0) (1, 1)).re`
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
  -- Final SOS inequality: `(S + √(S * Q_tot)) / (2 * (S + Q_tot)) ≤ (1 + √2) / 4`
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
      have hSs : τ.trace.re * s = S := mul_div_cancel₀ S hτ_tr_pos.ne'
      rw [← hsqrt_eq]; field_simp [hτ_tr_pos.ne']; linarith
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
