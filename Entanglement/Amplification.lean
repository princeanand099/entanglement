import Entanglement.Splitting

noncomputable section

open scoped Matrix ComplexOrder BigOperators

namespace Entanglement

/-! ### Section 3.2: Lemma 3.3 (Rescaling & Tensor-Power Amplification) and Proposition 3.4 -/

/-- For a `1 × 1` complex matrix `M : Matrix Unit Unit ℂ`, `‖M () ()‖ ≤ traceNorm M`. -/
lemma norm_le_traceNorm_unit (M : Matrix Unit Unit ℂ) :
    ‖M () ()‖ ≤ traceNorm M := by
  by_cases h0 : M () () = 0
  · rw [h0, norm_zero]; exact traceNorm_nonneg M
  · have hpos : (0 : ℝ) < ‖M () ()‖ := norm_pos_iff.mpr h0
    have hne : ((‖M () ()‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    let U : Matrix Unit Unit ℂ := Matrix.of fun _ _ => M () () / ((‖M () ()‖ : ℝ) : ℂ)
    have hU : U ∈ Matrix.unitaryGroup Unit ℂ := by
      rw [Matrix.mem_unitaryGroup_iff]
      ext ⟨⟩ ⟨⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Fintype.sum_unique]
      change (M () () / ((‖M () ()‖ : ℝ) : ℂ)) * star (M () () / ((‖M () ()‖ : ℝ) : ℂ)) = 1
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      have hsq : ((‖M () ()‖ ^ 2 : ℝ) : ℂ) = ((‖M () ()‖ : ℝ) : ℂ) * ((‖M () ()‖ : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsq, div_self (mul_ne_zero hne hne)]
    have hre : (Uᴴ * M).trace.re = ‖M () ()‖ := by
      have hval : (Uᴴ * M).trace = ((‖M () ()‖ : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fintype.sum_unique, U, Matrix.of_apply, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsq : ((‖M () ()‖ ^ 2 : ℝ) : ℂ) = ((‖M () ()‖ : ℝ) : ℂ) * ((‖M () ()‖ : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsq, mul_div_cancel_right₀ _ hne]
      rw [hval, Complex.ofReal_re]
    rw [← hre]
    exact le_csSup (traceNorm_set_bddAbove M) ⟨U, hU, rfl⟩

/-- Elementary amplification lemma: if `0 ≤ x`, `0 ≤ g`, and `x ^ t ≤ 4 * g ^ t` for every `t ≥ 1`,
then `x ≤ g`. -/
lemma pow_le_four_mul_pow_imp_le {x g : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g)
    (h : ∀ t : ℕ, 1 ≤ t → x ^ t ≤ 4 * g ^ t) : x ≤ g := by
  by_contra hgt
  push Not at hgt
  by_cases hg0 : g = 0
  · have h1 := h 1 (le_refl 1)
    rw [hg0] at h1 hgt
    simp at h1; linarith
  · have hg_pos : 0 < g := lt_of_le_of_ne hg (Ne.symm hg0)
    set ε : ℝ := x / g - 1
    have hε : 0 < ε := by
      simp only [ε, sub_pos]
      exact (one_lt_div hg_pos).mpr hgt
    obtain ⟨t, ht⟩ := exists_nat_gt (4 / ε)
    have ht1 : 1 ≤ t := by
      by_contra h0
      have ht0 : t = 0 := by omega
      subst ht0
      have : (0 : ℝ) < 4 / ε := div_pos (by norm_num) hε
      simp at ht; linarith
    have hbern : 1 + (t : ℝ) * ε ≤ (1 + ε) ^ t := one_add_mul_le_pow (by linarith) t
    have h4lt : 4 < (1 + ε) ^ t := by
      have hmul : 4 < (t : ℝ) * ε := (div_lt_iff₀ hε).mp ht
      linarith
    have h1ε : 1 + ε = x / g := by simp [ε]
    rw [h1ε, div_pow, lt_div_iff₀ (pow_pos hg_pos t)] at h4lt
    linarith [h t ht1]

/-- Rank-one row matrix `S(u, v) : Matrix Unit (Fin n → Fin d × Fin d) ℂ`. -/
def rankOneRow {d n : ℕ} (u v : (Fin n → Fin d) → ℂ) :
    Matrix Unit (Fin n → Fin d × Fin d) ℂ :=
  Matrix.of fun _ p => u (fun k => (p k).1) * v (fun k => (p k).2)

/-- **Lemma 3.3 (Rescaling & Tensor-Power Amplification, Rank-One Factorized Form)**.
For any single-copy sandwich certificate `(JL, JM, Q)` satisfying (3.1)–(3.4), every `n : ℕ`,
and any local vectors `u0, u1, v0, v1 : (Fin n → Fin d) → ℂ`, let `R_n = C_n(|u_{D,n}⟩⟨u_{D,n}|)`.
Then the off-diagonal matrix element `z = (S(u0, v0) * R_n * S(u1, v1)ᴴ) () ()` satisfies
`‖z‖⁴ ≤ p00 * p01 * p10 * p11` where `p_{ij} = Re Tr(S(u_i, v_j)ᴴ S(u_i, v_j) R_n)`. -/
lemma lemma_3_3_amplification {D d : ℕ}
    (JL JM : Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ)
    (hJL : JL.PosSemidef) (hJM : JM.PosSemidef)
    (Q : Matrix ((Fin D × Fin D) × (Fin d × Fin d)) ((Fin D × Fin D) × (Fin d × Fin d)) ℂ)
    (hplus : (bipartiteChoi JL JM + Q).PosSemidef)
    (hminus : (bipartiteChoi JL JM - Q).PosSemidef)
    (hpt : (partialTransposeIn Q).PosSemidef)
    (haff : ∀ (a : Fin D × Fin D) (i j : Fin d × Fin d),
      ∑ b : Fin D × Fin D, (bipartiteChoi JL JM (a, i) (b, j) - Q (a, i) (b, j)) * maxEntVec D b = 0)
    (n : ℕ) (u0 u1 v0 v1 : (Fin n → Fin d) → ℂ) :
    let J := bipartiteChoi JL JM
    let Rn := choiApply (choiTensorPower n J) (ketBra (maxEntVecPow D n) (maxEntVecPow D n))
    let p00 := ((rankOneRow u0 v0)ᴴ * rankOneRow u0 v0 * Rn).trace.re
    let p01 := ((rankOneRow u0 v1)ᴴ * rankOneRow u0 v1 * Rn).trace.re
    let p10 := ((rankOneRow u1 v0)ᴴ * rankOneRow u1 v0 * Rn).trace.re
    let p11 := ((rankOneRow u1 v1)ᴴ * rankOneRow u1 v1 * Rn).trace.re
    let z := (rankOneRow u0 v0 * Rn * (rankOneRow u1 v1)ᴴ) () ()
    0 ≤ p00 ∧ 0 ≤ p01 ∧ 0 ≤ p10 ∧ 0 ≤ p11 ∧ ‖z‖ ^ 4 ≤ p00 * p01 * p10 * p11 := by
  let J := bipartiteChoi JL JM
  have hJ_psd : J.PosSemidef := bipartiteChoi_posSemidef hJL hJM
  -- Step 1: Establish base inequality and trivial bound for ALL `m : ℕ` and ALL `a0, a1, b0, b1`
  have hbase_all : ∀ (m : ℕ) (a0 a1 b0 b1 : (Fin m → Fin d) → ℂ),
      let Rm := choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))
      let q00 := ((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re
      let q01 := ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re
      let q10 := ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re
      let q11 := ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re
      let zm := (rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) () ()
      0 ≤ q00 ∧ 0 ≤ q01 ∧ 0 ≤ q10 ∧ 0 ≤ q11 ∧
      ‖zm‖ ≤ Real.sqrt (q00 * q11) ∧
      ‖zm‖ ≤ Real.sqrt (q00 * q01) + Real.sqrt (q10 * q11) + 2 * Real.sqrt (q01 * q10) := by
    intro m a0 a1 b0 b1
    dsimp only
    let Rm := choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))
    let eOut := choiPowEquiv (Fin d) (Fin d) m
    let X0 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
      (Matrix.of fun (_ : Unit) i => a0 i)ᴴ * Matrix.of fun (_ : Unit) i => a0 i
    let X1 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
      (Matrix.of fun (_ : Unit) i => a1 i)ᴴ * Matrix.of fun (_ : Unit) i => a1 i
    let Y0 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
      (Matrix.of fun (_ : Unit) j => b0 j)ᴴ * Matrix.of fun (_ : Unit) j => b0 j
    let Y1 : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
      (Matrix.of fun (_ : Unit) j => b1 j)ᴴ * Matrix.of fun (_ : Unit) j => b1 j
    have hX0 : X0.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hX1 : X1.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hY0 : Y0.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hY1 : Y1.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
    have hS_eq : ∀ (a b : (Fin m → Fin d) → ℂ),
        (rankOneRow a b)ᴴ * rankOneRow a b =
        (kronMat ((Matrix.of fun (_ : Unit) i => a i)ᴴ * Matrix.of fun (_ : Unit) i => a i)
                 ((Matrix.of fun (_ : Unit) j => b j)ᴴ * Matrix.of fun (_ : Unit) j => b j)).submatrix
          eOut.symm eOut.symm := by
      intro a b
      ext p q
      simp only [rankOneRow, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        Fintype.sum_unique, Matrix.submatrix_apply, kronMat, eOut, choiPowEquiv,
        Equiv.coe_fn_symm_mk, star_mul]
      ring
    obtain ⟨v, w, hvw, hsplit_sum, hsplit_ord⟩ :=
      lemma_3_2_splitting JL JM hJL hJM m X0 X1 Y0 Y1 hX0 hX1 hY0 hY1
    have h00_s := hsplit_sum X0 Y0 (Or.inl rfl) (Or.inl rfl)
    have h01_s := hsplit_sum X0 Y1 (Or.inl rfl) (Or.inr rfl)
    have h10_s := hsplit_sum X1 Y0 (Or.inr rfl) (Or.inl rfl)
    have h11_s := hsplit_sum X1 Y1 (Or.inr rfl) (Or.inr rfl)
    have hord0 := hsplit_ord Y0 (Or.inl rfl)
    have hord1 := hsplit_ord Y1 (Or.inr rfl)
    dsimp only [J, Rm, eOut] at hS_eq ⊢
    simp only [X0, X1, Y0, Y1, ← hS_eq] at h00_s h01_s h10_s h11_s hord0 hord1
    have hq00 : 0 ≤ ((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re := by linarith
    have hq01 : 0 ≤ ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re := by linarith
    have hq10 : 0 ≤ ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re := by linarith
    have hq11 : 0 ≤ ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re := by linarith
    -- Trivial bound via `fromBlocks Rm Rm Rm Rm ⪰ 0`
    have htriv : ‖(rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) () ()‖ ≤
        Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re *
                   ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re) := by
      have hB := choiApply_ketBra_block_posSemidef (choiTensorPower_posSemidef m hJ_psd)
        (maxEntVecPow D m) (maxEntVecPow D m)
      exact (norm_le_traceNorm_unit _).trans
        (lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1) hB)
    -- Base inequality via `Rm = Rvv + Rww + Rwv + Rvw`
    have hbase : ‖(rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) () ()‖ ≤
        Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re *
                   ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re) +
        Real.sqrt (((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re *
                   ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re) +
        2 * Real.sqrt (((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re *
                       ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re) := by
      set Rvv := choiApply (choiTensorPower m (bipartiteChoi JL JM)) (ketBra v v)
      set Rww := choiApply (choiTensorPower m (bipartiteChoi JL JM)) (ketBra w w)
      set Rvw := choiApply (choiTensorPower m (bipartiteChoi JL JM)) (ketBra v w)
      set Rwv := choiApply (choiTensorPower m (bipartiteChoi JL JM)) (ketBra w v)
      have hRm_eq : choiApply (choiTensorPower m (bipartiteChoi JL JM))
          (ketBra (maxEntVecPow D m) (maxEntVecPow D m)) = Rvv + Rww + Rwv + Rvw := by
        have hkb : ketBra (maxEntVecPow D m) (maxEntVecPow D m) =
            ketBra v v + ketBra w w + ketBra w v + ketBra v w := by
          ext x y
          have hx : maxEntVecPow D m x = v x + w x := (congr_fun hvw x).symm
          have hy : maxEntVecPow D m y = v y + w y := (congr_fun hvw y).symm
          simp only [ketBra, Matrix.of_apply, Matrix.add_apply, hx, hy, star_add]; ring
        rw [hkb, choiApply_add_input, choiApply_add_input, choiApply_add_input]
      have htri : traceNorm (rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) ≤
          traceNorm (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ) +
          traceNorm (rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ) +
          traceNorm (rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ) +
          traceNorm (rankOneRow a0 b0 * Rvw * (rankOneRow a1 b1)ᴴ) := by
        dsimp only [Rm, J]
        rw [hRm_eq]
        simp only [Matrix.mul_add, Matrix.add_mul]
        calc
          traceNorm (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ +
              rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ +
              rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ +
              rankOneRow a0 b0 * Rvw * (rankOneRow a1 b1)ᴴ)
              ≤ traceNorm (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ +
                  rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ +
                  rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ) +
                traceNorm (rankOneRow a0 b0 * Rvw * (rankOneRow a1 b1)ᴴ) := traceNorm_add_le _ _
          _ ≤ traceNorm (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ +
                  rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ) +
                traceNorm (rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ) +
                traceNorm (rankOneRow a0 b0 * Rvw * (rankOneRow a1 b1)ᴴ) := by
              linarith [traceNorm_add_le
                (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ + rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ)
                (rankOneRow a0 b0 * Rwv * (rankOneRow a1 b1)ᴴ)]
          _ ≤ _ := by
              linarith [traceNorm_add_le
                (rankOneRow a0 b0 * Rvv * (rankOneRow a1 b1)ᴴ)
                (rankOneRow a0 b0 * Rww * (rankOneRow a1 b1)ᴴ)]
      have ht1 := lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1)
        (choiApply_ketBra_block_posSemidef (choiTensorPower_posSemidef m hJ_psd) v v)
      have ht2 := lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1)
        (choiApply_ketBra_block_posSemidef (choiTensorPower_posSemidef m hJ_psd) w w)
      have ht3 := lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1)
        (choiApply_ketBra_block_posSemidef (choiTensorPower_posSemidef m hJ_psd) w v)
      have ht4 := lemma_2_5_block_traceNorm _ _ _ _ (rankOneRow a0 b0) (rankOneRow a1 b1)
        (lemma_3_1_block_positivity J Q hplus hminus hpt haff m v w hvw)
      have hle1 : Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rvv).trace.re *
          ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rvv).trace.re) ≤
          Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re *
          ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re) := by
        dsimp only [Rm, J] at hq00 ⊢
        exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h11_s.1 hq00)
      have hle2 : Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rww).trace.re *
          ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rww).trace.re) ≤
          Real.sqrt (((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re *
          ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re) := by
        dsimp only [Rm, J] at hq10 ⊢
        exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h11_s.2.1 hq10)
      have hle3 : Real.sqrt (((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rww).trace.re *
          ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rvv).trace.re) ≤
          Real.sqrt (((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re *
          ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re) := by
        dsimp only [Rm, J] at hq10 ⊢
        rw [mul_comm (((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 *
          choiApply (choiTensorPower m (bipartiteChoi JL JM))
            (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re)]
        exact Real.sqrt_le_sqrt (mul_le_mul (by linarith) (by linarith) h11_s.1 hq10)
      have hnorm := norm_le_traceNorm_unit (rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ)
      linarith
    exact ⟨hq00, hq01, hq10, hq11, htriv, hbase⟩
  -- Step 2: Rescaling `(a0, a1) ↦ (s • a0, s⁻¹ • a1)` for any `s > 0`
  have hrescale : ∀ (m : ℕ) (a0 a1 b0 b1 : (Fin m → Fin d) → ℂ) (s : ℝ), 0 < s →
      let Rm := choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))
      let q00 := ((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 * Rm).trace.re
      let q01 := ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 * Rm).trace.re
      let q10 := ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 * Rm).trace.re
      let q11 := ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 * Rm).trace.re
      let zm := (rankOneRow a0 b0 * Rm * (rankOneRow a1 b1)ᴴ) () ()
      ‖zm‖ ≤ s ^ 2 * Real.sqrt (q00 * q01) + (s ^ 2)⁻¹ * Real.sqrt (q10 * q11) +
        2 * Real.sqrt (q01 * q10) := by
    intro m a0 a1 b0 b1 s hs
    have hne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hbase := (hbase_all m (fun i => (s : ℂ) * a0 i) (fun i => (s : ℂ)⁻¹ * a1 i) b0 b1).2.2.2.2.2
    have hrow_smul : ∀ (c : ℂ) (a b : (Fin m → Fin d) → ℂ),
        rankOneRow (fun i => c * a i) b = c • rankOneRow a b := by
      intro c a b; ext ⟨⟩ p; simp [rankOneRow, mul_assoc]
    have htr_smul : ∀ (c : ℝ) (a b : (Fin m → Fin d) → ℂ)
        (Rm : Matrix (Fin m → Fin d × Fin d) (Fin m → Fin d × Fin d) ℂ),
        ((rankOneRow (fun i => (c : ℂ) * a i) b)ᴴ * rankOneRow (fun i => (c : ℂ) * a i) b * Rm).trace.re =
        c ^ 2 * ((rankOneRow a b)ᴴ * rankOneRow a b * Rm).trace.re := by
      intro c a b Rm
      rw [hrow_smul]
      have hstar : star (c : ℂ) = (c : ℂ) := by rw [Complex.star_def, Complex.conj_ofReal]
      have heq : ((c : ℂ) • rankOneRow a b)ᴴ * ((c : ℂ) • rankOneRow a b) * Rm =
          ((c ^ 2 : ℝ) : ℂ) • ((rankOneRow a b)ᴴ * rankOneRow a b * Rm) := by
        simp only [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        congr 1; push_cast; ring
      rw [heq, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have hz_eq : (rankOneRow (fun i => (s : ℂ) * a0 i) b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m)) *
        (rankOneRow (fun i => (s : ℂ)⁻¹ * a1 i) b1)ᴴ) () () =
        (rankOneRow a0 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m)) *
        (rankOneRow a1 b1)ᴴ) () () := by
      rw [hrow_smul, hrow_smul]
      have hstar : star ((s : ℂ)⁻¹) = (s : ℂ)⁻¹ := by
        rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      simp only [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        inv_mul_cancel₀ hne, mul_inv_cancel₀ hne, one_smul]
    dsimp only at hbase ⊢
    rw [hz_eq] at hbase
    have htr_inv : ∀ (a b : (Fin m → Fin d) → ℂ)
        (Rm : Matrix (Fin m → Fin d × Fin d) (Fin m → Fin d × Fin d) ℂ),
        ((rankOneRow (fun i => (s : ℂ)⁻¹ * a i) b)ᴴ * rankOneRow (fun i => (s : ℂ)⁻¹ * a i) b * Rm).trace.re =
        (s⁻¹) ^ 2 * ((rankOneRow a b)ᴴ * rankOneRow a b * Rm).trace.re := by
      intro a b Rm
      have h := htr_smul s⁻¹ a b Rm
      simpa [Complex.ofReal_inv] using h
    rw [htr_smul s a0 b0, htr_smul s a0 b1, htr_inv a1 b0, htr_inv a1 b1] at hbase
    have hs2_pos : 0 ≤ s ^ 2 := sq_nonneg s
    have hs2inv_pos : 0 ≤ (s⁻¹) ^ 2 := sq_nonneg s⁻¹
    set x00 := ((rankOneRow a0 b0)ᴴ * rankOneRow a0 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re
    set x01 := ((rankOneRow a0 b1)ᴴ * rankOneRow a0 b1 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re
    set x10 := ((rankOneRow a1 b0)ᴴ * rankOneRow a1 b0 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re
    set x11 := ((rankOneRow a1 b1)ᴴ * rankOneRow a1 b1 *
        choiApply (choiTensorPower m J) (ketBra (maxEntVecPow D m) (maxEntVecPow D m))).trace.re
    have h1 : Real.sqrt (s ^ 2 * x00 * (s ^ 2 * x01)) = s ^ 2 * Real.sqrt (x00 * x01) := by
      rw [show s ^ 2 * x00 * (s ^ 2 * x01) = (s ^ 2) ^ 2 * (x00 * x01) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs2_pos]
    have h2 : Real.sqrt ((s⁻¹) ^ 2 * x10 * ((s⁻¹) ^ 2 * x11)) = (s ^ 2)⁻¹ * Real.sqrt (x10 * x11) := by
      rw [show (s⁻¹) ^ 2 * x10 * ((s⁻¹) ^ 2 * x11) = ((s⁻¹) ^ 2) ^ 2 * (x10 * x11) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs2inv_pos, inv_pow]
    have h3 : Real.sqrt (s ^ 2 * x01 * ((s⁻¹) ^ 2 * x10)) = Real.sqrt (x01 * x10) := by
      congr 1; field_simp [hs.ne']
    rw [h1, h2, h3] at hbase
    exact hbase
  -- Step 3: Now finish for `(n, u0, u1, v0, v1)`
  have hbase_n := hbase_all n u0 u1 v0 v1
  dsimp only at hbase_n ⊢
  rcases hbase_n with ⟨hp00, hp01, hp10, hp11, htriv_n, hbase_n'⟩
  refine ⟨hp00, hp01, hp10, hp11, ?_⟩
  let Rn := choiApply (choiTensorPower n J) (ketBra (maxEntVecPow D n) (maxEntVecPow D n))
  set p00 := ((rankOneRow u0 v0)ᴴ * rankOneRow u0 v0 * Rn).trace.re
  set p01 := ((rankOneRow u0 v1)ᴴ * rankOneRow u0 v1 * Rn).trace.re
  set p10 := ((rankOneRow u1 v0)ᴴ * rankOneRow u1 v0 * Rn).trace.re
  set p11 := ((rankOneRow u1 v1)ᴴ * rankOneRow u1 v1 * Rn).trace.re
  set z := (rankOneRow u0 v0 * Rn * (rankOneRow u1 v1)ᴴ) () ()
  -- Case 1: any `p_{ij} = 0`
  by_cases hzero : p00 * p01 * p10 * p11 = 0
  · have hz0 : ‖z‖ = 0 := by
      rcases mul_eq_zero.mp hzero with h3 | hp11_0
      · rcases mul_eq_zero.mp h3 with h2 | hp10_0
        · rcases mul_eq_zero.mp h2 with hp00_0 | hp01_0
          · rw [hp00_0, zero_mul, Real.sqrt_zero] at htriv_n
            exact le_antisymm htriv_n (norm_nonneg z)
          · by_contra hne
            have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
            have h1 := hrescale n u0 u1 v0 v1 (Real.sqrt (Real.sqrt (p10 * p11) / ‖z‖ + 1))
              (Real.sqrt_pos.mpr (by positivity))
            dsimp only at h1
            change ‖z‖ ≤ _ * Real.sqrt (p00 * p01) + _ * Real.sqrt (p10 * p11) +
              2 * Real.sqrt (p01 * p10) at h1
            simp only [hp01_0, mul_zero, zero_mul, Real.sqrt_zero, zero_add, add_zero] at h1
            have hsq : Real.sqrt (Real.sqrt (p10 * p11) / ‖z‖ + 1) ^ 2 =
                Real.sqrt (p10 * p11) / ‖z‖ + 1 := Real.sq_sqrt (by positivity)
            rw [hsq] at h1
            have hden_pos : 0 < Real.sqrt (p10 * p11) / ‖z‖ + 1 := by positivity
            have hmul := mul_le_mul_of_nonneg_left h1 hden_pos.le
            rw [mul_inv_cancel_left₀ hden_pos.ne'] at hmul
            have : (Real.sqrt (p10 * p11) / ‖z‖ + 1) * ‖z‖ = Real.sqrt (p10 * p11) + ‖z‖ := by
              field_simp [hz_pos.ne']
            linarith
        · by_contra hne
          have hz_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hne)
          have h1 := hrescale n u0 u1 v0 v1 (Real.sqrt (Real.sqrt (p00 * p01) / ‖z‖ + 1))⁻¹
            (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
          dsimp only at h1
          change ‖z‖ ≤ _ * Real.sqrt (p00 * p01) + _ * Real.sqrt (p10 * p11) +
            2 * Real.sqrt (p01 * p10) at h1
          simp only [hp10_0, zero_mul, mul_zero, Real.sqrt_zero, add_zero] at h1
          have hsq : (Real.sqrt (Real.sqrt (p00 * p01) / ‖z‖ + 1))⁻¹ ^ 2 =
              (Real.sqrt (p00 * p01) / ‖z‖ + 1)⁻¹ := by
            rw [inv_pow, Real.sq_sqrt (by positivity)]
          rw [hsq] at h1
          have hden_pos : 0 < Real.sqrt (p00 * p01) / ‖z‖ + 1 := by positivity
          have hmul := mul_le_mul_of_nonneg_left h1 hden_pos.le
          rw [mul_inv_cancel_left₀ hden_pos.ne'] at hmul
          have : (Real.sqrt (p00 * p01) / ‖z‖ + 1) * ‖z‖ = Real.sqrt (p00 * p01) + ‖z‖ := by
            field_simp [hz_pos.ne']
          linarith
      · rw [hp11_0, mul_zero, Real.sqrt_zero] at htriv_n
        exact le_antisymm htriv_n (norm_nonneg z)
    rw [hz0, hzero]; norm_num
  -- Case 2: all `p_{ij} > 0`
  have hp00_pos : 0 < p00 := lt_of_le_of_ne hp00 (fun h => hzero (by rw [← h]; ring))
  have hp01_pos : 0 < p01 := lt_of_le_of_ne hp01 (fun h => hzero (by rw [← h]; ring))
  have hp10_pos : 0 < p10 := lt_of_le_of_ne hp10 (fun h => hzero (by rw [← h]; ring))
  have hp11_pos : 0 < p11 := lt_of_le_of_ne hp11 (fun h => hzero (by rw [← h]; ring))
  set g : ℝ := Real.sqrt (Real.sqrt (p00 * p01 * p10 * p11))
  set h : ℝ := Real.sqrt (p01 * p10)
  have hg_pos : 0 < g := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by positivity)
  have hg4 : g ^ 4 = p00 * p01 * p10 * p11 := by
    have hg2 : g ^ 2 = Real.sqrt (p00 * p01 * p10 * p11) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc
      g ^ 4 = (g ^ 2) ^ 2 := by ring
      _ = Real.sqrt (p00 * p01 * p10 * p11) ^ 2 := by rw [hg2]
      _ = p00 * p01 * p10 * p11 := Real.sq_sqrt (by positivity)
  suffices hzg : ‖z‖ ≤ g by
    calc
      ‖z‖ ^ 4 ≤ g ^ 4 := pow_le_pow_left₀ (norm_nonneg z) hzg 4
      _ = p00 * p01 * p10 * p11 := hg4
  by_cases hhg : g < h
  · -- Subcase `h > g`: trivial bound gives `‖z‖ ≤ √(p00 p11) = g² / h < g`
    have hsq : Real.sqrt (p00 * p11) * h = g ^ 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have : p00 * p11 * (p01 * p10) = p00 * p01 * p10 * p11 := by ring
      rw [this, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hle : Real.sqrt (p00 * p11) ≤ g := by
      have : Real.sqrt (p00 * p11) * h ≤ g * h := by nlinarith
      exact le_of_mul_le_mul_right this hh_pos
    exact htriv_n.trans hle
  · -- Subcase `h ≤ g`: apply `t`-fold tensor power + optimal `λ`-rescaling
    push Not at hhg
    refine pow_le_four_mul_pow_imp_le (norm_nonneg z) hg_pos.le fun t ht => ?_
    let eT : Fin t × Fin n ≃ Fin (t * n) := finProdFinEquiv
    let powVec (u : (Fin n → Fin d) → ℂ) : (Fin (t * n) → Fin d) → ℂ :=
      fun a => ∏ r : Fin t, u (fun k => a (eT (r, k)))
    -- Prove tensor-power multiplicativity of the scalar `z` and expectations `p_{ij}`
    have hfact_bilin : ∀ (a0' a1' b0' b1' : (Fin n → Fin d) → ℂ),
        (rankOneRow (powVec a0') (powVec b0') *
          choiApply (choiTensorPower (t * n) J) (ketBra (maxEntVecPow D (t * n)) (maxEntVecPow D (t * n))) *
          (rankOneRow (powVec a1') (powVec b1'))ᴴ) () () =
        ((rankOneRow a0' b0' * Rn * (rankOneRow a1' b1')ᴴ) () ()) ^ t := by
      intro a0' a1' b0' b1'
      let eOutT : (Fin (t * n) → Fin d × Fin d) ≃ (Fin t → Fin n → Fin d × Fin d) :=
        { toFun := fun f r k => f (eT (r, k))
          invFun := fun g m => g (eT.symm m).1 (eT.symm m).2
          left_inv := fun f => funext fun m => by dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply]
          right_inv := fun g => funext fun r => funext fun k => by simp [eT] }
      let eInT : (Fin (t * n) → Fin D × Fin D) ≃ (Fin t → Fin n → Fin D × Fin D) :=
        { toFun := fun f r k => f (eT (r, k))
          invFun := fun g m => g (eT.symm m).1 (eT.symm m).2
          left_inv := fun f => funext fun m => by dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply]
          right_inv := fun g => funext fun r => funext fun k => by simp [eT] }
      have hRm_prod : ∀ p q : Fin (t * n) → Fin d × Fin d,
          choiApply (choiTensorPower (t * n) J)
            (ketBra (maxEntVecPow D (t * n)) (maxEntVecPow D (t * n))) p q =
          ∏ r : Fin t, Rn (eOutT p r) (eOutT q r) := by
        intro p q
        simp only [choiApply, choiTensorPower, ketBra, Matrix.of_apply, maxEntVecPow, Rn]
        rw [Fintype.sum_equiv eInT _ (fun a : Fin t → Fin n → Fin D × Fin D =>
          ∑ b : Fin (t * n) → Fin D × Fin D,
            (∏ r : Fin t, ∏ k : Fin n, J (a r k, eOutT p r k) (b (eT (r, k)), eOutT q r k)) *
            ((∏ r : Fin t, ∏ k : Fin n, maxEntVec D (a r k)) *
              star (∏ r : Fin t, ∏ k : Fin n, maxEntVec D (b (eT (r, k)))))) (fun a => by
                refine Finset.sum_congr rfl fun b _ => ?_
                have h1 : ∀ f : Fin (t * n) → ℂ, ∏ m : Fin (t * n), f m = ∏ r : Fin t, ∏ k : Fin n, f (eT (r, k)) := by
                  intro f
                  rw [← Fintype.prod_equiv eT (fun x => f (eT x)) f (fun _ => rfl), Fintype.prod_prod_type]
                rw [h1, h1, h1]; rfl)]
        have hinner : ∀ a : Fin t → Fin n → Fin D × Fin D,
            ∑ b : Fin (t * n) → Fin D × Fin D,
              (∏ r : Fin t, ∏ k : Fin n, J (a r k, eOutT p r k) (b (eT (r, k)), eOutT q r k)) *
              ((∏ r : Fin t, ∏ k : Fin n, maxEntVec D (a r k)) *
                star (∏ r : Fin t, ∏ k : Fin n, maxEntVec D (b (eT (r, k))))) =
            ∏ r : Fin t, ∑ br : Fin n → Fin D × Fin D,
              (∏ k : Fin n, J (a r k, eOutT p r k) (br k, eOutT q r k)) *
              ((∏ k : Fin n, maxEntVec D (a r k)) * star (∏ k : Fin n, maxEntVec D (br k))) := by
          intro a
          rw [Fintype.sum_equiv eInT _ (fun b : Fin t → Fin n → Fin D × Fin D =>
            ∏ r : Fin t,
              (∏ k : Fin n, J (a r k, eOutT p r k) (b r k, eOutT q r k)) *
              ((∏ k : Fin n, maxEntVec D (a r k)) * star (∏ k : Fin n, maxEntVec D (b r k)))) (fun b => by
                simp only [star_prod, ← Finset.prod_mul_distrib, eInT, Equiv.coe_fn_mk])]
          exact (Fintype.prod_sum (fun (r : Fin t) (br : Fin n → Fin D × Fin D) =>
            (∏ k : Fin n, J (a r k, eOutT p r k) (br k, eOutT q r k)) *
            ((∏ k : Fin n, maxEntVec D (a r k)) * star (∏ k : Fin n, maxEntVec D (br k))))).symm
        simp_rw [hinner]
        exact (Fintype.prod_sum (fun (r : Fin t) (ar : Fin n → Fin D × Fin D) =>
          ∑ br : Fin n → Fin D × Fin D,
            (∏ k : Fin n, J (ar k, eOutT p r k) (br k, eOutT q r k)) *
            ((∏ k : Fin n, maxEntVec D (ar k)) * star (∏ k : Fin n, maxEntVec D (br k))))).symm
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rankOneRow, Matrix.of_apply, powVec]
      simp_rw [hRm_prod]
      have hsum_p : ∀ q : Fin (t * n) → Fin d × Fin d,
          ∑ p : Fin (t * n) → Fin d × Fin d,
            ((∏ r : Fin t, a0' (fun k => (p (eT (r, k))).1)) * (∏ r : Fin t, b0' (fun k => (p (eT (r, k))).2))) *
            ∏ r : Fin t, Rn (eOutT p r) (eOutT q r) =
          ∏ r : Fin t, ∑ pr : Fin n → Fin d × Fin d,
            (a0' (fun k => (pr k).1) * b0' (fun k => (pr k).2)) * Rn pr (eOutT q r) := by
        intro q
        rw [Fintype.sum_equiv eOutT _ (fun p : Fin t → Fin n → Fin d × Fin d =>
          ∏ r : Fin t, (a0' (fun k => (p r k).1) * b0' (fun k => (p r k).2)) * Rn (p r) (eOutT q r)) (fun p => by
            simp only [← Finset.prod_mul_distrib, eOutT, Equiv.coe_fn_mk])]
        exact (Fintype.prod_sum (fun (r : Fin t) (pr : Fin n → Fin d × Fin d) =>
          (a0' (fun k => (pr k).1) * b0' (fun k => (pr k).2)) * Rn pr (eOutT q r))).symm
      simp_rw [hsum_p]
      rw [Fintype.sum_equiv eOutT _ (fun q : Fin t → Fin n → Fin d × Fin d =>
        ∏ r : Fin t,
          (∑ pr : Fin n → Fin d × Fin d, (a0' (fun k => (pr k).1) * b0' (fun k => (pr k).2)) * Rn pr (q r)) *
          star (a1' (fun k => (q r k).1) * b1' (fun k => (q r k).2))) (fun q => by
            simp only [eOutT, Equiv.coe_fn_mk, star_mul, star_prod]
            rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib])]
      rw [← Fintype.prod_sum (fun (_ : Fin t) (qr : Fin n → Fin d × Fin d) =>
        (∑ pr : Fin n → Fin d × Fin d, (a0' (fun k => (pr k).1) * b0' (fun k => (pr k).2)) * Rn pr qr) *
        star (a1' (fun k => (qr k).1) * b1' (fun k => (qr k).2))),
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have htr_pow : ∀ (a' b' : (Fin n → Fin d) → ℂ),
        ((rankOneRow (powVec a') (powVec b'))ᴴ * rankOneRow (powVec a') (powVec b') *
          choiApply (choiTensorPower (t * n) J) (ketBra (maxEntVecPow D (t * n)) (maxEntVecPow D (t * n)))).trace.re =
        (((rankOneRow a' b')ᴴ * rankOneRow a' b' * Rn).trace.re) ^ t := by
      intro a' b'
      have hcyc : ∀ (m : ℕ) (S : Matrix Unit (Fin m → Fin d × Fin d) ℂ)
          (R : Matrix (Fin m → Fin d × Fin d) (Fin m → Fin d × Fin d) ℂ),
          (Sᴴ * S * R).trace = (S * R * Sᴴ) () () := by
        intro m S R
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.trace, Fintype.sum_unique]
        rfl
      have hR_real : (((rankOneRow a' b')ᴴ * rankOneRow a' b' * Rn).trace).im = 0 := by
        have hpsd : (rankOneRow a' b' * Rn * (rankOneRow a' b')ᴴ).PosSemidef := by
          have hRn_psd : Rn.PosSemidef := by
            refine choiApply_posSemidef (choiTensorPower_posSemidef n hJ_psd) ?_
            let col : Matrix Unit (Fin n → Fin D × Fin D) ℂ :=
              Matrix.of fun _ a => star (maxEntVecPow D n a)
            have heq : ketBra (maxEntVecPow D n) (maxEntVecPow D n) = colᴴ * col := by
              ext a b; simp [ketBra, col, Matrix.mul_apply, Matrix.conjTranspose_apply]
            rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self col
          simpa [Matrix.mul_assoc] using hRn_psd.mul_mul_conjTranspose_same (rankOneRow a' b')
        rw [hcyc]
        have h0 := hpsd.dotProduct_mulVec_nonneg (fun _ => 1)
        have hev : star (fun _ : Unit => (1 : ℂ)) ⬝ᵥ
            (rankOneRow a' b' * Rn * (rankOneRow a' b')ᴴ).mulVec (fun _ => 1) =
            (rankOneRow a' b' * Rn * (rankOneRow a' b')ᴴ) () () := by
          simp [dotProduct, Matrix.mulVec]
        rw [hev] at h0
        exact (Complex.le_def.mp h0).2.symm
      rw [hcyc, hfact_bilin, ← hcyc]
      have hreal : ((((rankOneRow a' b')ᴴ * rankOneRow a' b' * Rn).trace.re : ℝ) : ℂ) =
          ((rankOneRow a' b')ᴴ * rankOneRow a' b' * Rn).trace :=
        Complex.ext rfl (by simp [hR_real])
      conv_lhs => rw [← hreal]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    -- Apply `hrescale` at `m = t * n` with `s = ((p10^t * p11^t) / (p00^t * p01^t))^(1/8)` so `s^2` is the 4th root
    have hsqrt_pow : ∀ (x : ℝ), 0 ≤ x → ∀ (k : ℕ), Real.sqrt x ^ k = Real.sqrt (x ^ k) := by
      intro x hx k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_succ, ih, ← Real.sqrt_mul (pow_nonneg hx k)]
    set s_val : ℝ := Real.sqrt (Real.sqrt (Real.sqrt ((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t))))
    have hs_pos : 0 < s_val :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    have hr := hrescale (t * n) (powVec u0) (powVec u1) (powVec v0) (powVec v1) s_val hs_pos
    dsimp only at hr
    rw [hfact_bilin, norm_pow, htr_pow, htr_pow, htr_pow, htr_pow] at hr
    change ‖z‖ ^ t ≤ s_val ^ 2 * Real.sqrt (p00 ^ t * p01 ^ t) +
      (s_val ^ 2)⁻¹ * Real.sqrt (p10 ^ t * p11 ^ t) + 2 * Real.sqrt (p01 ^ t * p10 ^ t) at hr
    have hs2 : s_val ^ 2 = Real.sqrt (Real.sqrt ((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t))) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hgt_eq : g ^ t = Real.sqrt (Real.sqrt (p00 ^ t * p01 ^ t * p10 ^ t * p11 ^ t)) := by
      have hnn : 0 ≤ p00 * p01 * p10 * p11 := by positivity
      calc
        g ^ t = Real.sqrt (Real.sqrt (p00 * p01 * p10 * p11) ^ t) :=
          hsqrt_pow (Real.sqrt (p00 * p01 * p10 * p11)) (Real.sqrt_nonneg _) t
        _ = Real.sqrt (Real.sqrt ((p00 * p01 * p10 * p11) ^ t)) := by rw [hsqrt_pow _ hnn t]
        _ = Real.sqrt (Real.sqrt (p00 ^ t * p01 ^ t * p10 ^ t * p11 ^ t)) := by
              congr 2; ring
    have hterm1 : s_val ^ 2 * Real.sqrt (p00 ^ t * p01 ^ t) = g ^ t := by
      rw [hs2, ← Real.sqrt_mul (by positivity), hgt_eq]
      congr 1
      calc
        Real.sqrt ((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t)) * (p00 ^ t * p01 ^ t)
            = Real.sqrt ((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t)) * Real.sqrt ((p00 ^ t * p01 ^ t) ^ 2) := by
              rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t)) * (p00 ^ t * p01 ^ t) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (p00 ^ t * p01 ^ t * p10 ^ t * p11 ^ t) := by
              congr 1
              have hne : p00 ^ t * p01 ^ t ≠ 0 := by positivity
              field_simp [hne]
    have hterm2 : (s_val ^ 2)⁻¹ * Real.sqrt (p10 ^ t * p11 ^ t) = g ^ t := by
      rw [hs2, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity), hgt_eq]
      congr 1
      calc
        (Real.sqrt ((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t)))⁻¹ * (p10 ^ t * p11 ^ t)
            = Real.sqrt (((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t))⁻¹) * Real.sqrt ((p10 ^ t * p11 ^ t) ^ 2) := by
              rw [← Real.sqrt_inv, Real.sqrt_sq (by positivity)]
        _ = Real.sqrt (((p10 ^ t * p11 ^ t) / (p00 ^ t * p01 ^ t))⁻¹ * (p10 ^ t * p11 ^ t) ^ 2) := by
              rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (p00 ^ t * p01 ^ t * p10 ^ t * p11 ^ t) := by
              congr 1
              have hne1 : p10 ^ t * p11 ^ t ≠ 0 := by positivity
              have hne2 : p00 ^ t * p01 ^ t ≠ 0 := by positivity
              field_simp [hne1, hne2]
    have hterm3 : Real.sqrt (p01 ^ t * p10 ^ t) = h ^ t := by
      rw [← mul_pow, ← hsqrt_pow (p01 * p10) (by positivity) t]
    rw [hterm1, hterm2, hterm3] at hr
    have hht : h ^ t ≤ g ^ t := pow_le_pow_left₀ hh_pos.le hhg t
    linarith


end Entanglement

end
