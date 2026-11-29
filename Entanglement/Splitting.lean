import Entanglement.ChoiOps
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section

open scoped Matrix ComplexOrder BigOperators

namespace Entanglement

/-- Matrix-level spectral splitting lemma for a pair of PSD matrices `E0, E1`. -/
lemma psd_pair_spectral_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E0 E1 : Matrix ι ι ℂ) (hE0 : E0.PosSemidef) (hE1 : E1.PosSemidef) :
    ∃ (N Ninv P : Matrix ι ι ℂ),
      N.IsHermitian ∧ Ninv.IsHermitian ∧ P.IsHermitian ∧
      N * Ninv = 1 ∧ Ninv * N = 1 ∧ P * P = P ∧
      (P * (N * E0 * N - N * E1 * N) * P).PosSemidef ∧
      ((1 - P) * (N * E1 * N - N * E0 * N) * (1 - P)).PosSemidef ∧
      (1 - P) * (N * E0 * N) * P = 0 ∧
      (1 - P) * (N * E1 * N) * P = 0 := by
  have hH : (E0 + E1).PosSemidef := hE0.add hE1
  have hHh : (E0 + E1).IsHermitian := hH.1
  let U : Matrix ι ι ℂ := (hHh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUUh : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hHh.eigenvectorUnitary.2
  have hUhU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHh.eigenvectorUnitary.2
  let ev : ι → ℝ := hHh.eigenvalues
  have hHspec : E0 + E1 = U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ := by
    have hs := hHh.spectral_theorem
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Matrix.star_eq_conjTranspose] using hs
  have hev_nonneg : ∀ k : ι, 0 ≤ ev k := by
    intro k
    have hD_psd : (Matrix.diagonal (fun j => (ev j : ℂ))).PosSemidef := by
      have h1 : Uᴴ * (E0 + E1) * U = Matrix.diagonal (fun j => (ev j : ℂ)) := by
        rw [hHspec]
        calc
          Uᴴ * (U * Matrix.diagonal (fun j => (ev j : ℂ)) * Uᴴ) * U
              = (Uᴴ * U) * Matrix.diagonal (fun j => (ev j : ℂ)) * (Uᴴ * U) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (fun j => (ev j : ℂ)) := by
                rw [hUhU, Matrix.one_mul, Matrix.mul_one]
      rw [← h1]
      simpa [Matrix.mul_assoc] using hH.conjTranspose_mul_mul_same U
    have h0 := hD_psd.dotProduct_mulVec_nonneg (Pi.single k 1)
    have hev_k : star (Pi.single k (1 : ℂ)) ⬝ᵥ
        (Matrix.diagonal (fun j => (ev j : ℂ))).mulVec (Pi.single k 1) = (ev k : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Matrix.diagonal, Pi.single_apply]
    rw [hev_k] at h0
    exact (Complex.le_def.mp h0).1
  let dN : ι → ℝ := fun k => if ev k = 0 then 1 else (Real.sqrt (ev k))⁻¹
  let dNinv : ι → ℝ := fun k => if ev k = 0 then 1 else Real.sqrt (ev k)
  let dPi : ι → ℝ := fun k => if ev k = 0 then 0 else 1
  let N : Matrix ι ι ℂ := U * Matrix.diagonal (fun k => (dN k : ℂ)) * Uᴴ
  let Ninv : Matrix ι ι ℂ := U * Matrix.diagonal (fun k => (dNinv k : ℂ)) * Uᴴ
  let Pi : Matrix ι ι ℂ := U * Matrix.diagonal (fun k => (dPi k : ℂ)) * Uᴴ
  have hdiag_herm : ∀ f : ι → ℝ, (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ).IsHermitian := by
    intro f
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp [Complex.star_def, Complex.conj_ofReal]
    · simp [h]
  have hN_herm : N.IsHermitian := hdiag_herm dN
  have hNinv_herm : Ninv.IsHermitian := hdiag_herm dNinv
  have hPi_herm : Pi.IsHermitian := hdiag_herm dPi
  have hdiag_mul : ∀ f g : ι → ℝ,
      (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ) *
      (U * Matrix.diagonal (fun k => (g k : ℂ)) * Uᴴ) =
      U * Matrix.diagonal (fun k => ((f k * g k : ℝ) : ℂ)) * Uᴴ := by
    intro f g
    calc
      (U * Matrix.diagonal (fun k => (f k : ℂ)) * Uᴴ) *
          (U * Matrix.diagonal (fun k => (g k : ℂ)) * Uᴴ)
          = U * Matrix.diagonal (fun k => (f k : ℂ)) * (Uᴴ * U) *
              Matrix.diagonal (fun k => (g k : ℂ)) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (f k : ℂ)) *
              Matrix.diagonal (fun k => (g k : ℂ))) * Uᴴ := by
            rw [hUhU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun k => ((f k * g k : ℝ) : ℂ)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; ext k; push_cast; rfl
  have hNNinv : N * Ninv = 1 := by
    rw [hdiag_mul]
    have h1 : (fun k => ((dN k * dNinv k : ℝ) : ℂ)) = fun _ => 1 := by
      ext k; simp only [dN, dNinv]
      by_cases h : ev k = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hpos : 0 < Real.sqrt (ev k) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hev_nonneg k) (Ne.symm h))
        exact_mod_cast inv_mul_cancel₀ hpos.ne'
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUh]
  have hNinvN : Ninv * N = 1 := by
    rw [hdiag_mul]
    have h1 : (fun k => ((dNinv k * dN k : ℝ) : ℂ)) = fun _ => 1 := by
      ext k; simp only [dN, dNinv]
      by_cases h : ev k = 0
      · simp [h]
      · simp only [h, ↓reduceIte]
        have hpos : 0 < Real.sqrt (ev k) := Real.sqrt_pos.mpr (lt_of_le_of_ne (hev_nonneg k) (Ne.symm h))
        exact_mod_cast mul_inv_cancel₀ hpos.ne'
    rw [h1, Matrix.diagonal_one, Matrix.mul_one, hUUh]
  have hNHN : N * (E0 + E1) * N = Pi := by
    rw [hHspec]
    calc
      N * (U * Matrix.diagonal (fun k => (ev k : ℂ)) * Uᴴ) * N
          = (U * Matrix.diagonal (fun k => ((dN k * ev k : ℝ) : ℂ)) * Uᴴ) * N := by
            rw [hdiag_mul]
      _ = U * Matrix.diagonal (fun k => (((dN k * ev k) * dN k : ℝ) : ℂ)) * Uᴴ := by
            rw [hdiag_mul]
      _ = Pi := by
            congr 2; congr 1; ext k; simp only [dN, dPi]
            by_cases h : ev k = 0
            · simp [h]
            · simp only [h, ↓reduceIte]
              have hpos : 0 < ev k := lt_of_le_of_ne (hev_nonneg k) (Ne.symm h)
              have hsq : Real.sqrt (ev k) * Real.sqrt (ev k) = ev k := Real.mul_self_sqrt hpos.le
              have hsne : Real.sqrt (ev k) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
              have : (Real.sqrt (ev k))⁻¹ * ev k * (Real.sqrt (ev k))⁻¹ = 1 := by
                calc
                  (Real.sqrt (ev k))⁻¹ * ev k * (Real.sqrt (ev k))⁻¹
                      = (Real.sqrt (ev k))⁻¹ * (Real.sqrt (ev k) * Real.sqrt (ev k)) * (Real.sqrt (ev k))⁻¹ := by
                        rw [hsq]
                  _ = 1 := by field_simp [hsne]
              exact_mod_cast this
  let E0' : Matrix ι ι ℂ := N * E0 * N
  let E1' : Matrix ι ι ℂ := N * E1 * N
  have hE0'_psd : E0'.PosSemidef := by
    have : E0' = Nᴴ * E0 * N := by rw [hN_herm.eq]
    rw [this]; simpa [Matrix.mul_assoc] using hE0.conjTranspose_mul_mul_same N
  have hE1'_psd : E1'.PosSemidef := by
    have : E1' = Nᴴ * E1 * N := by rw [hN_herm.eq]
    rw [this]; simpa [Matrix.mul_assoc] using hE1.conjTranspose_mul_mul_same N
  have hsum_Pi : E0' + E1' = Pi := by
    simp only [E0', E1']
    rw [← add_mul, ← mul_add, hNHN]
  have hPi_sq : Pi * Pi = Pi := by
    rw [hdiag_mul]; congr 2; congr 1; ext k; simp only [dPi]; split_ifs <;> simp
  have hker_zero : ∀ M : Matrix ι ι ℂ, M.PosSemidef → (Pi - M).PosSemidef → (1 - Pi) * M = 0 := by
    intro M hM hPiM
    set QPi : Matrix ι ι ℂ := 1 - Pi
    have hPi1 : QPi * Pi = 0 := by
      simp only [QPi, sub_mul, one_mul, hPi_sq, sub_self]
    have h1Pih : QPiᴴ = QPi := by simp [QPi, Matrix.conjTranspose_sub, hPi_herm.eq]
    have hconj0 : QPi * M * QPi = 0 := by
      have h1 : (QPiᴴ * M * QPi).PosSemidef := by
        simpa [Matrix.mul_assoc] using hM.conjTranspose_mul_mul_same QPi
      have h2 : (QPiᴴ * (Pi - M) * QPi).PosSemidef := by
        simpa [Matrix.mul_assoc] using hPiM.conjTranspose_mul_mul_same QPi
      rw [h1Pih] at h1 h2
      have hsum0 : QPi * M * QPi + QPi * (Pi - M) * QPi = 0 := by
        calc
          QPi * M * QPi + QPi * (Pi - M) * QPi
              = QPi * (M + (Pi - M)) * QPi := by simp only [mul_add, add_mul]
          _ = QPi * Pi * QPi := by simp
          _ = 0 := by rw [hPi1, Matrix.zero_mul]
      obtain ⟨R, hR⟩ := exists_conjTranspose_mul_self h1
      have hR0 : R = 0 := by
        ext i j
        have htr : (QPi * M * QPi).trace.re = 0 := by
          have ha : 0 ≤ (QPi * M * QPi).trace.re := (Complex.le_def.mp h1.trace_nonneg).1
          have hb : 0 ≤ (QPi * (Pi - M) * QPi).trace.re := (Complex.le_def.mp h2.trace_nonneg).1
          have hab : (QPi * M * QPi).trace.re + (QPi * (Pi - M) * QPi).trace.re = 0 := by
            rw [← Complex.add_re, ← Matrix.trace_add, hsum0]; simp
          linarith
        rw [hR] at htr
        have hsum_sq : (Rᴴ * R).trace.re = ∑ a : ι, ∑ b : ι, Complex.normSq (R b a) := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [hsum_sq] at htr
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp htr j (Finset.mem_univ j)
        have h1' := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
          Complex.normSq_nonneg _).mp h0 i (Finset.mem_univ i)
        exact Complex.normSq_eq_zero.mp h1'
      rw [hR, hR0, Matrix.mul_zero]
    obtain ⟨S, hS⟩ := exists_conjTranspose_mul_self hM
    have hSPi0 : S * QPi = 0 := by
      have hprod0 : (S * QPi)ᴴ * (S * QPi) = 0 := by
        rw [Matrix.conjTranspose_mul, h1Pih, Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ S, ← hS,
          ← Matrix.mul_assoc, hconj0]
      ext i j
      have htr : ((S * QPi)ᴴ * (S * QPi)).trace.re = 0 := by rw [hprod0]; simp
      have hsum_sq : ((S * QPi)ᴴ * (S * QPi)).trace.re =
          ∑ a : ι, ∑ b : ι, Complex.normSq ((S * QPi) b a) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      rw [hsum_sq] at htr
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _).mp htr j (Finset.mem_univ j)
      have h1' := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
        Complex.normSq_nonneg _).mp h0 i (Finset.mem_univ i)
      exact Complex.normSq_eq_zero.mp h1'
    have hPiSh0 : QPi * Sᴴ = 0 := by
      have := congr_arg Matrix.conjTranspose hSPi0
      simpa [Matrix.conjTranspose_mul, h1Pih] using this
    rw [hS, ← Matrix.mul_assoc, hPiSh0, Matrix.zero_mul]
  have hkerE0 : (1 - Pi) * E0' = 0 := hker_zero E0' hE0'_psd (by rw [← hsum_Pi]; simpa using hE1'_psd)
  have hkerE1 : (1 - Pi) * E1' = 0 := hker_zero E1' hE1'_psd (by rw [← hsum_Pi]; simpa using hE0'_psd)
  let D : Matrix ι ι ℂ := E0' - E1'
  have hDh : D.IsHermitian := hE0'_psd.1.sub hE1'_psd.1
  let V : Matrix ι ι ℂ := (hDh.eigenvectorUnitary : Matrix ι ι ℂ)
  have hVVh : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hDh.eigenvectorUnitary.2
  have hVhV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hDh.eigenvectorUnitary.2
  let μ : ι → ℝ := hDh.eigenvalues
  have hDspec : D = V * Matrix.diagonal (fun k => (μ k : ℂ)) * Vᴴ := by
    have hs := hDh.spectral_theorem
    simpa [V, μ, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_eq_complex_ofReal,
      Matrix.star_eq_conjTranspose] using hs
  let dP : ι → ℝ := fun k => if 0 ≤ μ k then 1 else 0
  let P : Matrix ι ι ℂ := V * Matrix.diagonal (fun k => (dP k : ℂ)) * Vᴴ
  have hVdiag_herm : ∀ f : ι → ℝ, (V * Matrix.diagonal (fun k => (f k : ℂ)) * Vᴴ).IsHermitian := by
    intro f
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp [Complex.star_def, Complex.conj_ofReal]
    · simp [h]
  have hVdiag_mul : ∀ f g : ι → ℝ,
      (V * Matrix.diagonal (fun k => (f k : ℂ)) * Vᴴ) *
      (V * Matrix.diagonal (fun k => (g k : ℂ)) * Vᴴ) =
      V * Matrix.diagonal (fun k => ((f k * g k : ℝ) : ℂ)) * Vᴴ := by
    intro f g
    calc
      (V * Matrix.diagonal (fun k => (f k : ℂ)) * Vᴴ) *
          (V * Matrix.diagonal (fun k => (g k : ℂ)) * Vᴴ)
          = V * Matrix.diagonal (fun k => (f k : ℂ)) * (Vᴴ * V) *
              Matrix.diagonal (fun k => (g k : ℂ)) * Vᴴ := by simp only [Matrix.mul_assoc]
      _ = V * (Matrix.diagonal (fun k => (f k : ℂ)) *
              Matrix.diagonal (fun k => (g k : ℂ))) * Vᴴ := by
            rw [hVhV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Matrix.diagonal (fun k => ((f k * g k : ℝ) : ℂ)) * Vᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; congr 2; congr 1; ext k; push_cast; rfl
  have hP_herm : P.IsHermitian := hVdiag_herm dP
  have hP_sq : P * P = P := by
    rw [hVdiag_mul]; congr 2; congr 1; ext k; simp only [dP]; split_ifs <;> simp
  have h1P_eq : 1 - P = V * Matrix.diagonal (fun k => (((1 - dP k) : ℝ) : ℂ)) * Vᴴ := by
    have h1V : (1 : Matrix ι ι ℂ) = V * Matrix.diagonal (fun _ => ((1 : ℝ) : ℂ)) * Vᴴ := by
      simp [hVVh]
    rw [h1V]
    simp only [P, ← Matrix.mul_sub, ← Matrix.sub_mul]
    congr 2; ext i j
    by_cases h : i = j
    · subst h; simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.ofReal_sub, Complex.ofReal_one]
    · simp [h]
  have hPDP : (P * D * P).PosSemidef := by
    rw [hDspec, hVdiag_mul, hVdiag_mul]
    let dS : ι → ℝ := fun k => Real.sqrt (dP k * μ k * dP k)
    let R : Matrix ι ι ℂ := Matrix.diagonal (fun k => (dS k : ℂ)) * Vᴴ
    have heq : V * Matrix.diagonal (fun k => (((dP k * μ k) * dP k : ℝ) : ℂ)) * Vᴴ = Rᴴ * R := by
      simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have hdeq : Matrix.diagonal (fun k => (((dP k * μ k) * dP k : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => star (fun k => (dS k : ℂ)) k * (dS k : ℂ)) := by
        congr 1; ext k; change (((dP k * μ k) * dP k : ℝ) : ℂ) = star (dS k : ℂ) * (dS k : ℂ)
        have hnn : 0 ≤ dP k * μ k * dP k := by
          simp only [dP]; split_ifs with h <;> nlinarith
        simp only [dS, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hnn]
      rw [hdeq]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self R
  have h1PD1P : ((1 - P) * (E1' - E0') * (1 - P)).PosSemidef := by
    have hnegD : E1' - E0' = V * Matrix.diagonal (fun k => ((-μ k : ℝ) : ℂ)) * Vᴴ := by
      have hdm : Matrix.diagonal (fun k => ((-μ k : ℝ) : ℂ)) =
          -Matrix.diagonal (fun k => (μ k : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdm, Matrix.mul_neg, Matrix.neg_mul, ← hDspec]
      simp [D]
    rw [h1P_eq, hnegD, hVdiag_mul, hVdiag_mul]
    let dS : ι → ℝ := fun k => Real.sqrt ((1 - dP k) * (-μ k) * (1 - dP k))
    let R : Matrix ι ι ℂ := Matrix.diagonal (fun k => (dS k : ℂ)) * Vᴴ
    have heq : V * Matrix.diagonal (fun k => ((((1 - dP k) * (-μ k)) * (1 - dP k) : ℝ) : ℂ)) * Vᴴ =
        Rᴴ * R := by
      simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Matrix.diagonal _) (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
      have hdeq : Matrix.diagonal (fun k => ((((1 - dP k) * (-μ k)) * (1 - dP k) : ℝ) : ℂ)) =
          Matrix.diagonal (fun k => star (fun k => (dS k : ℂ)) k * (dS k : ℂ)) := by
        congr 1; ext k; change ((((1 - dP k) * (-μ k)) * (1 - dP k) : ℝ) : ℂ) = star (dS k : ℂ) * (dS k : ℂ)
        have hnn : 0 ≤ (1 - dP k) * (-μ k) * (1 - dP k) := by
          simp only [dP]; split_ifs with h <;> nlinarith
        simp only [dS, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
          Real.mul_self_sqrt hnn]
      rw [hdeq]
    rw [heq]; exact Matrix.posSemidef_conjTranspose_mul_self R
  have h1PDP : (1 - P) * D * P = 0 := by
    rw [h1P_eq, hDspec, hVdiag_mul, hVdiag_mul]
    have h0 : (fun k => ((((1 - dP k) * μ k) * dP k : ℝ) : ℂ)) = fun _ => 0 := by
      ext k; simp only [dP]; split_ifs <;> simp
    rw [h0, Matrix.diagonal_zero, Matrix.mul_zero, Matrix.zero_mul]
  have h1Pi_D : (1 - Pi) * D = 0 := by
    simp only [D, mul_sub, hkerE0, hkerE1, sub_self]
  have h1Pi_1P : (1 - Pi) * (1 - P) = 0 := by
    let dInv : ι → ℝ := fun k => if 0 ≤ μ k then 0 else (μ k)⁻¹
    let K : Matrix ι ι ℂ := V * Matrix.diagonal (fun k => (dInv k : ℂ)) * Vᴴ
    have hDK : D * K = 1 - P := by
      rw [hDspec, hVdiag_mul, h1P_eq]
      congr 2; congr 1; ext k; simp only [dInv, dP]
      by_cases h : 0 ≤ μ k
      · simp [h]
      · simp only [h, ↓reduceIte, sub_zero]
        have hne : μ k ≠ 0 := by linarith
        exact_mod_cast mul_inv_cancel₀ hne
    rw [← hDK, ← Matrix.mul_assoc, h1Pi_D, Matrix.zero_mul]
  have hPi_1P : Pi * (1 - P) = 1 - P := by
    have := h1Pi_1P
    rw [sub_mul, one_mul] at this
    exact (sub_eq_zero.mp this).symm
  have h1P_Pi : (1 - P) * Pi = 1 - P := by
    have := congr_arg Matrix.conjTranspose hPi_1P
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hP_herm.eq, hPi_herm.eq] at this
    exact this
  have h1P_Pi_P : (1 - P) * Pi * P = 0 := by
    rw [h1P_Pi, sub_mul, one_mul, hP_sq, sub_self]
  have h1P_E0_P : (1 - P) * E0' * P = 0 := by
    have hE0_eq : E0' = ((1 / 2 : ℝ) : ℂ) • (Pi + D) := by
      rw [← hsum_Pi]; ext a b; simp [D, Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hE0_eq, Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, h1P_Pi_P, h1PDP, add_zero, smul_zero]
  have h1P_E1_P : (1 - P) * E1' * P = 0 := by
    have hE1_eq : E1' = ((1 / 2 : ℝ) : ℂ) • (Pi - D) := by
      rw [← hsum_Pi]; ext a b; simp [D, Matrix.add_apply, Matrix.sub_apply]; ring
    rw [hE1_eq, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul, h1P_Pi_P, h1PDP, sub_zero, smul_zero]
  exact ⟨N, Ninv, P, hN_herm, hNinv_herm, hP_herm, hNNinv, hNinvN, hP_sq,
    hPDP, h1PD1P, h1P_E0_P, h1P_E1_P⟩

/-- **Lemma 3.2 (Splitting Construction)**. -/
lemma lemma_3_2_splitting {D d : ℕ}
    (JL JM : Matrix (Fin D × Fin d) (Fin D × Fin d) ℂ)
    (hJL : JL.PosSemidef) (hJM : JM.PosSemidef) (n : ℕ)
    (X0 X1 Y0 Y1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
    (hX0 : X0.PosSemidef) (hX1 : X1.PosSemidef)
    (hY0 : Y0.PosSemidef) (hY1 : Y1.PosSemidef) :
    let J := bipartiteChoi JL JM
    let eOut : ((Fin n → Fin d) × (Fin n → Fin d)) ≃ (Fin n → Fin d × Fin d) :=
      choiPowEquiv (Fin d) (Fin d) n
    let Dmat (X Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
        Matrix (Fin n → Fin d × Fin d) (Fin n → Fin d × Fin d) ℂ :=
      (kronMat X Y).submatrix eOut.symm eOut.symm
    ∃ (v w : (Fin n → Fin D × Fin D) → ℂ),
      v + w = maxEntVecPow D n ∧
      (∀ (X Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ),
        (X = X0 ∨ X = X1) → (Y = Y0 ∨ Y = Y1) →
        0 ≤ (Dmat X Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re ∧
        0 ≤ (Dmat X Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re ∧
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re +
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re =
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra (maxEntVecPow D n) (maxEntVecPow D n))).trace.re) ∧
      (∀ (Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ), (Y = Y0 ∨ Y = Y1) →
        (Dmat X1 Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re ≤
        (Dmat X0 Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re ∧
        (Dmat X0 Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re ≤
        (Dmat X1 Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re) := by
  intro J eOut Dmat
  let eIn : ((Fin n → Fin D) × (Fin n → Fin D)) ≃ (Fin n → Fin D × Fin D) :=
    choiPowEquiv (Fin D) (Fin D) n
  let E0 := choiAdjoint (choiTensorPower n JL) X0
  let E1 := choiAdjoint (choiTensorPower n JL) X1
  let F0 := choiAdjoint (choiTensorPower n JM) Y0
  let F1 := choiAdjoint (choiTensorPower n JM) Y1
  have hE0 : E0.PosSemidef := choiAdjoint_posSemidef (choiTensorPower_posSemidef n hJL) hX0
  have hE1 : E1.PosSemidef := choiAdjoint_posSemidef (choiTensorPower_posSemidef n hJL) hX1
  have hF0 : F0.PosSemidef := choiAdjoint_posSemidef (choiTensorPower_posSemidef n hJM) hY0
  have hF1 : F1.PosSemidef := choiAdjoint_posSemidef (choiTensorPower_posSemidef n hJM) hY1
  have hadj_fact : ∀ (X Y : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ)
      (x y : (Fin n → Fin D × Fin D) → ℂ),
      (Dmat X Y * choiApply (choiTensorPower n J) (ketBra x y)).trace =
        star (y ∘ eIn) ⬝ᵥ
          (kronMat (choiAdjoint (choiTensorPower n JL) X)
                   (choiAdjoint (choiTensorPower n JM) Y)).mulVec (x ∘ eIn) := by
    intro X Y x y
    rw [trace_mul_choiApply]
    have hchoi_kron :
        choiAdjoint (choiTensorPower n J) (Dmat X Y) =
        (kronMat (choiAdjoint (choiTensorPower n JL) X)
                 (choiAdjoint (choiTensorPower n JM) Y)).submatrix eIn.symm eIn.symm := by
      ext b a
      simp only [choiAdjoint, choiTensorPower, J, bipartiteChoi, Dmat, kronMat,
        Matrix.submatrix_apply, Matrix.of_apply]
      refine Eq.trans (Fintype.sum_equiv eOut.symm _ (fun i : (Fin n → Fin d) × (Fin n → Fin d) =>
        ∑ j : Fin n → Fin d × Fin d,
          (∏ k : Fin n, JL ((a k).1, i.1 k) ((b k).1, (j k).1) *
                        JM ((a k).2, i.2 k) ((b k).2, (j k).2)) *
          (X (fun k => (j k).1) i.1 * Y (fun k => (j k).2) i.2)) (fun _ => by
        simp only [eOut, choiPowEquiv, Equiv.coe_fn_symm_mk])) ?_
      have hinner : ∀ i : (Fin n → Fin d) × (Fin n → Fin d),
          ∑ j : Fin n → Fin d × Fin d,
            (∏ k : Fin n, JL ((a k).1, i.1 k) ((b k).1, (j k).1) *
                          JM ((a k).2, i.2 k) ((b k).2, (j k).2)) *
            (X (fun k => (j k).1) i.1 * Y (fun k => (j k).2) i.2) =
          ∑ j : (Fin n → Fin d) × (Fin n → Fin d),
            ((∏ k : Fin n, JL ((a k).1, i.1 k) ((b k).1, j.1 k)) * X j.1 i.1) *
            ((∏ k : Fin n, JM ((a k).2, i.2 k) ((b k).2, j.2 k)) * Y j.2 i.2) := by
        intro i
        refine Fintype.sum_equiv eOut.symm _ _ fun j => ?_
        simp only [eOut, choiPowEquiv, Equiv.coe_fn_symm_mk, Finset.prod_mul_distrib]
        ring
      simp_rw [hinner]
      simp only [Fintype.sum_prod_type, eIn, choiPowEquiv, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j1 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i2 _ => ?_
      rw [Finset.mul_sum]
    rw [hchoi_kron]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.submatrix_apply, ketBra,
      Matrix.of_apply, dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply]
    refine Fintype.sum_equiv eIn.symm _ _ fun b => ?_
    simp only [Equiv.apply_symm_apply]
    rw [Fintype.sum_equiv eIn.symm _ (fun a =>
      (kronMat (choiAdjoint (choiTensorPower n JL) X)
        (choiAdjoint (choiTensorPower n JM) Y)) (eIn.symm b) a * (x (eIn a) * star (y b)))
      (fun a => by simp only [Equiv.apply_symm_apply])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  obtain ⟨N, Ninv, P, hNh, hNinvh, hPh, hNNinv, hNinvN, hPsq, hPDP, h1PD1P, h1PE0P, h1PE1P⟩ :=
    psd_pair_spectral_split E0 E1 hE0 hE1
  let A_v : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ := N * P * Ninv
  let A_w : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ := N * (1 - P) * Ninv
  let u := maxEntVecPow D n
  let v : (Fin n → Fin D × Fin D) → ℂ :=
    fun a => ((kronMat A_v (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn)) (eIn.symm a)
  let w : (Fin n → Fin D × Fin D) → ℂ :=
    fun a => ((kronMat A_w (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn)) (eIn.symm a)
  have hvw : v + w = u := by
    ext a
    simp only [Pi.add_apply, v, w]
    have hsumA : A_v + A_w = 1 := by
      simp only [A_v, A_w, ← add_mul, ← mul_add, add_sub_cancel, Matrix.mul_one, hNNinv]
    have hsumK : kronMat A_v (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ) +
        kronMat A_w (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ) = 1 := by
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      have h1 := congr_fun (congr_fun hsumA i1) j1
      simp only [Matrix.add_apply, kronMat, Matrix.of_apply] at h1 ⊢
      rw [← add_mul, h1]
      by_cases hi : i1 = j1 <;> by_cases hj : i2 = j2 <;>
        simp [Matrix.one_apply, hi, hj]
    rw [← Pi.add_apply, ← Matrix.add_mulVec, hsumK, Matrix.one_mulVec]
    simp [Function.comp_apply]
  have hcomp_v : v ∘ eIn = (kronMat A_v (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn) := by
    ext p; simp [v]
  have hcomp_w : w ∘ eIn = (kronMat A_w (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn) := by
    ext p; simp [w]
  have hquad_op : ∀ (A B M F : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ),
      star ((kronMat B (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn)) ⬝ᵥ
        (kronMat M F).mulVec ((kronMat A (1 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)).mulVec (u ∘ eIn)) =
      star (u ∘ eIn) ⬝ᵥ (kronMat (Bᴴ * M * A) F).mulVec (u ∘ eIn) := by
    intro A B M F
    have hK : ∀ (K L : Matrix ((Fin n → Fin D) × (Fin n → Fin D))
                              ((Fin n → Fin D) × (Fin n → Fin D)) ℂ)
        (z : (Fin n → Fin D) × (Fin n → Fin D) → ℂ),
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
    rw [Matrix.mulVec_mulVec, hK, kronMat_conjTranspose, Matrix.conjTranspose_one,
      kronMat_mul, kronMat_mul, Matrix.one_mul, Matrix.mul_one, ← Matrix.mul_assoc]
  have hAv_h : A_vᴴ = Ninv * P * N := by
    simp only [A_v, Matrix.conjTranspose_mul, hNh.eq, hNinvh.eq, hPh.eq, Matrix.mul_assoc]
  have hAw_h : A_wᴴ = Ninv * (1 - P) * N := by
    simp only [A_w, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      hNh.eq, hNinvh.eq, hPh.eq, Matrix.mul_assoc]
  have hcross_zero : ∀ M : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ,
      (M = E0 ∨ M = E1) → A_wᴴ * M * A_v = 0 ∧ A_vᴴ * M * A_w = 0 := by
    intro M hM
    have h1 : A_wᴴ * M * A_v = 0 := by
      rw [hAw_h]
      simp only [A_v]
      have hcore : (1 - P) * (N * M * N) * P = 0 := by
        rcases hM with rfl | rfl
        · exact h1PE0P
        · exact h1PE1P
      calc
        Ninv * (1 - P) * N * M * (N * P * Ninv)
            = Ninv * ((1 - P) * (N * M * N) * P) * Ninv := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hcore, Matrix.mul_zero, Matrix.zero_mul]
    have h2 : A_vᴴ * M * A_w = 0 := by
      have hMh : M.IsHermitian := by rcases hM with rfl | rfl <;> [exact hE0.1; exact hE1.1]
      have := congr_arg Matrix.conjTranspose h1
      simpa [Matrix.conjTranspose_mul, hMh.eq, Matrix.mul_assoc] using this
    exact ⟨h1, h2⟩
  refine ⟨v, w, hvw, ?_, ?_⟩
  · intro X Y hX hY
    have hEX_psd : (choiAdjoint (choiTensorPower n JL) X).PosSemidef := by
      rcases hX with rfl | rfl <;> assumption
    have hFY_psd : (choiAdjoint (choiTensorPower n JM) Y).PosSemidef := by
      rcases hY with rfl | rfl <;> assumption
    have hEX_mem : choiAdjoint (choiTensorPower n JL) X = E0 ∨
        choiAdjoint (choiTensorPower n JL) X = E1 := by
      rcases hX with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
    refine ⟨?_, ?_, ?_⟩
    · rw [hadj_fact, hcomp_v, hquad_op]
      have hpsd : (kronMat (A_vᴴ * choiAdjoint (choiTensorPower n JL) X * A_v)
          (choiAdjoint (choiTensorPower n JM) Y)).PosSemidef :=
        kronMat_posSemidef (by simpa [Matrix.mul_assoc] using hEX_psd.conjTranspose_mul_mul_same A_v) hFY_psd
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg (u ∘ eIn))).1
    · rw [hadj_fact, hcomp_w, hquad_op]
      have hpsd : (kronMat (A_wᴴ * choiAdjoint (choiTensorPower n JL) X * A_w)
          (choiAdjoint (choiTensorPower n JM) Y)).PosSemidef :=
        kronMat_posSemidef (by simpa [Matrix.mul_assoc] using hEX_psd.conjTranspose_mul_mul_same A_w) hFY_psd
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg (u ∘ eIn))).1
    · have hkb : ketBra u u = ketBra v v + ketBra w w + ketBra v w + ketBra w v := by
        ext a b
        have ha : u a = v a + w a := (congr_fun hvw a).symm
        have hb : u b = v b + w b := (congr_fun hvw b).symm
        simp only [ketBra, Matrix.of_apply, Matrix.add_apply, ha, hb, star_add]
        ring
      have hkron0 : kronMat (0 : Matrix (Fin n → Fin D) (Fin n → Fin D) ℂ)
          (choiAdjoint (choiTensorPower n JM) Y) = 0 := by
        ext ⟨_, _⟩ ⟨_, _⟩; simp [kronMat]
      have hvw0 : (Dmat X Y * choiApply (choiTensorPower n J) (ketBra v w)).trace = 0 := by
        rw [hadj_fact, hcomp_v, hcomp_w, hquad_op, (hcross_zero _ hEX_mem).1, hkron0]
        simp
      have hwv0 : (Dmat X Y * choiApply (choiTensorPower n J) (ketBra w v)).trace = 0 := by
        rw [hadj_fact, hcomp_v, hcomp_w, hquad_op, (hcross_zero _ hEX_mem).2, hkron0]
        simp
      change (Dmat X Y * choiApply (choiTensorPower n J) (ketBra v v)).trace.re +
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra w w)).trace.re =
        (Dmat X Y * choiApply (choiTensorPower n J) (ketBra u u)).trace.re
      rw [hkb, choiApply_add_input, choiApply_add_input, choiApply_add_input,
        mul_add, mul_add, mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
        hvw0, hwv0]
      simp
  · intro Y hY
    have hFY_psd : (choiAdjoint (choiTensorPower n JM) Y).PosSemidef := by
      rcases hY with rfl | rfl <;> assumption
    constructor
    · rw [← sub_nonneg, ← Complex.sub_re]
      rw [hadj_fact, hadj_fact, hcomp_v, hquad_op, hquad_op]
      have hsub_eq :
          star (u ∘ eIn) ⬝ᵥ (kronMat (A_vᴴ * E0 * A_v) (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) -
          star (u ∘ eIn) ⬝ᵥ (kronMat (A_vᴴ * E1 * A_v) (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) =
          star (u ∘ eIn) ⬝ᵥ
            (kronMat (Ninvᴴ * (P * (N * E0 * N - N * E1 * N) * P) * Ninv)
              (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) := by
        have hM : A_vᴴ * E0 * A_v - A_vᴴ * E1 * A_v =
            Ninvᴴ * (P * (N * E0 * N - N * E1 * N) * P) * Ninv := by
          rw [hAv_h, hNinvh.eq]
          simp only [A_v, mul_sub, sub_mul, Matrix.mul_assoc]
        rw [← hM]
        simp only [dotProduct, Matrix.mulVec, kronMat, Matrix.of_apply, Matrix.sub_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine congr_arg (star (u (eIn i)) * ·) (Finset.sum_congr rfl fun j _ => by ring)
      rw [hsub_eq]
      have hpsd : (kronMat (Ninvᴴ * (P * (N * E0 * N - N * E1 * N) * P) * Ninv)
          (choiAdjoint (choiTensorPower n JM) Y)).PosSemidef :=
        kronMat_posSemidef (by simpa [Matrix.mul_assoc] using hPDP.conjTranspose_mul_mul_same Ninv) hFY_psd
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg (u ∘ eIn))).1
    · rw [← sub_nonneg, ← Complex.sub_re]
      rw [hadj_fact, hadj_fact, hcomp_w, hquad_op, hquad_op]
      have hsub_eq :
          star (u ∘ eIn) ⬝ᵥ (kronMat (A_wᴴ * E1 * A_w) (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) -
          star (u ∘ eIn) ⬝ᵥ (kronMat (A_wᴴ * E0 * A_w) (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) =
          star (u ∘ eIn) ⬝ᵥ
            (kronMat (Ninvᴴ * ((1 - P) * (N * E1 * N - N * E0 * N) * (1 - P)) * Ninv)
              (choiAdjoint (choiTensorPower n JM) Y)).mulVec (u ∘ eIn) := by
        have hM : A_wᴴ * E1 * A_w - A_wᴴ * E0 * A_w =
            Ninvᴴ * ((1 - P) * (N * E1 * N - N * E0 * N) * (1 - P)) * Ninv := by
          rw [hAw_h, hNinvh.eq]
          simp only [A_w, mul_sub, sub_mul, Matrix.mul_assoc]
          abel
        rw [← hM]
        simp only [dotProduct, Matrix.mulVec, kronMat, Matrix.of_apply, Matrix.sub_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        refine congr_arg (star (u (eIn i)) * ·) (Finset.sum_congr rfl fun j _ => by ring)
      rw [hsub_eq]
      have hpsd : (kronMat (Ninvᴴ * ((1 - P) * (N * E1 * N - N * E0 * N) * (1 - P)) * Ninv)
          (choiAdjoint (choiTensorPower n JM) Y)).PosSemidef :=
        kronMat_posSemidef (by simpa [Matrix.mul_assoc] using h1PD1P.conjTranspose_mul_mul_same Ninv) hFY_psd
      exact (Complex.le_def.mp (hpsd.dotProduct_mulVec_nonneg (u ∘ eIn))).1


end Entanglement

end
