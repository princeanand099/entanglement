/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8CertLift

/-!
# End-to-End Upper-Triangle `Acc8` SOS Positivity Theorem for `d = 4, k = 8`

Connects:
- `LowDimK8SOSBridge` (`upperTri_add_conjTranspose_eq_two_mul_sos`, `posSemidef_of_upperTri_eq`)
- `LowDimK8CertLift` (`Acc8.getSigned_eq_of_models`, `evalChunk_models`, `checkTotalAcc_sound`)

to deliver:
1. `ZCol.get` and `dot16_eq_sum`: exact `Fin 16` inner-product representation of `dot16`.
2. `rowPos_le_bound`, `rowNeg_le_bound`, `chunkPos_le_bound`, `chunkNeg_le_bound`:
   uniform no-overflow bounds proving `pos s < B416` and `neg s < B416` from a single
   `ZCol` magnitude bound `M` and the multiplication-table slot-sum bound `K`.
3. `posSemidef_of_acc8_cert`: the complete end-to-end bridge proving `Matrix.PosSemidef`
   for any `Fin 262` linear combination verified by an `Acc8` kernel certificate.
-/

open scoped Matrix BigOperators ComplexOrder

namespace Entanglement.LowDimK8

/-- Extract coordinate `t : Fin 16` of a `ZCol`. -/
def ZCol.get (z : ZCol) (t : Fin 16) : ℤ :=
  match t.1 with
  | 0 => z.z0   | 1 => z.z1   | 2 => z.z2   | 3 => z.z3
  | 4 => z.z4   | 5 => z.z5   | 6 => z.z6   | 7 => z.z7
  | 8 => z.z8   | 9 => z.z9   | 10 => z.z10 | 11 => z.z11
  | 12 => z.z12 | 13 => z.z13 | 14 => z.z14 | _ => z.z15

lemma dot16_eq_sum (a b : ZCol) :
    dot16 a b = ∑ t : Fin 16, a.get t * b.get t := by
  simp only [dot16, Fin.sum_univ_succ, Fin.sum_univ_zero, ZCol.get, Fin.val_succ, Fin.val_zero]
  ring

lemma intPos_le_natAbs (g : ℤ) : intPos g ≤ g.natAbs := by
  cases g <;> simp [intPos]

lemma intNeg_le_natAbs (g : ℤ) : intNeg g ≤ g.natAbs := by
  cases g <;> simp [intNeg]

lemma dot16_natAbs_le (a b : ZCol) (M : ℕ)
    (ha : ∀ t : Fin 16, (a.get t).natAbs ≤ M)
    (hb : ∀ t : Fin 16, (b.get t).natAbs ≤ M) :
    (dot16 a b).natAbs ≤ 16 * (M * M) := by
  rw [dot16_eq_sum]
  have h1 : (∑ t : Fin 16, a.get t * b.get t).natAbs ≤
      ∑ t : Fin 16, (a.get t * b.get t).natAbs := by
    have h := Finset.abs_sum_le_sum_abs (f := fun t : Fin 16 => a.get t * b.get t) Finset.univ
    have hz : ((∑ t : Fin 16, a.get t * b.get t).natAbs : ℤ) ≤
        ((∑ t : Fin 16, (a.get t * b.get t).natAbs : ℕ) : ℤ) := by
      simpa only [Int.natCast_natAbs, Nat.cast_sum] using h
    exact Int.ofNat_le.mp hz
  calc (∑ t : Fin 16, a.get t * b.get t).natAbs
      ≤ ∑ t : Fin 16, (a.get t * b.get t).natAbs := h1
    _ ≤ ∑ _t : Fin 16, (M * M) := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ha t) (hb t)
    _ = 16 * (M * M) := by simp

lemma step_natAbs_le (isDiag : Bool) (a b : ZCol) (M : ℕ)
    (ha : ∀ t : Fin 16, (a.get t).natAbs ≤ M)
    (hb : ∀ t : Fin 16, (b.get t).natAbs ≤ M) :
    (if isDiag = true then dot16 a b else dot16 a b + dot16 a b).natAbs ≤ 32 * (M * M) := by
  have h0 := dot16_natAbs_le a b M ha hb
  split_ifs
  · omega
  · have h2 : (dot16 a b + dot16 a b).natAbs ≤ (dot16 a b).natAbs + (dot16 a b).natAbs :=
      Int.natAbs_add_le _ _
    omega

/-! ### Uniform No-Overflow Bounds for `rowPos`, `rowNeg`, `chunkPos`, `chunkNeg` -/

/-- Sum of `decodePacked 130 p s` across a single row of packed entries. -/
def rowPackSum : List ℕ → Fin 262 → ℕ
  | p :: prest, s => decodePacked 130 p s + rowPackSum prest s
  | [], _ => 0

/-- Sum of `decodePacked 130 p s` across a chunk of packed rows. -/
def chunkPackSum : List (List ℕ) → Fin 262 → ℕ
  | row :: rrest, s => rowPackSum row s + chunkPackSum rrest s
  | [], _ => 0

lemma rowPos_le_bound (M : ℕ) (za : ZCol) (hza : ∀ t, (za.get t).natAbs ≤ M) :
    ∀ (isDiag : Bool) (zbs : List ZCol) (ps : List ℕ) (s : Fin 262),
      (∀ zb ∈ zbs, ∀ t, (zb.get t).natAbs ≤ M) →
      rowPos za isDiag zbs ps s ≤ 32 * (M * M) * rowPackSum ps s
  | isDiag, zb :: zbs, p :: prest, s, hzbs => by
    simp only [rowPos, rowPackSum, mul_add]
    have hzb : ∀ t, (zb.get t).natAbs ≤ M := hzbs zb (by simp)
    have hrest : ∀ z ∈ zbs, ∀ t, (z.get t).natAbs ≤ M := fun z hz => hzbs z (by simp [hz])
    have hg : intPos (if isDiag = true then dot16 za zb else dot16 za zb + dot16 za zb) ≤ 32 * (M * M) :=
      le_trans (intPos_le_natAbs _) (step_natAbs_le isDiag za zb M hza hzb)
    have ih := rowPos_le_bound M za hza false zbs prest s hrest
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hg) ih
  | _, [], _, _, _ => by simp [rowPos]
  | _, _ :: _, [], _, _ => by simp [rowPos]

lemma rowNeg_le_bound (M : ℕ) (za : ZCol) (hza : ∀ t, (za.get t).natAbs ≤ M) :
    ∀ (isDiag : Bool) (zbs : List ZCol) (ps : List ℕ) (s : Fin 262),
      (∀ zb ∈ zbs, ∀ t, (zb.get t).natAbs ≤ M) →
      rowNeg za isDiag zbs ps s ≤ 32 * (M * M) * rowPackSum ps s
  | isDiag, zb :: zbs, p :: prest, s, hzbs => by
    simp only [rowNeg, rowPackSum, mul_add]
    have hzb : ∀ t, (zb.get t).natAbs ≤ M := hzbs zb (by simp)
    have hrest : ∀ z ∈ zbs, ∀ t, (z.get t).natAbs ≤ M := fun z hz => hzbs z (by simp [hz])
    have hg : intNeg (if isDiag = true then dot16 za zb else dot16 za zb + dot16 za zb) ≤ 32 * (M * M) :=
      le_trans (intNeg_le_natAbs _) (step_natAbs_le isDiag za zb M hza hzb)
    have ih := rowNeg_le_bound M za hza false zbs prest s hrest
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hg) ih
  | _, [], _, _, _ => by simp [rowNeg]
  | _, _ :: _, [], _, _ => by simp [rowNeg]

lemma chunkPos_le_bound (M : ℕ) :
    ∀ (zs : List ZCol) (rows : List (List ℕ)) (s : Fin 262),
      (∀ z ∈ zs, ∀ t, (z.get t).natAbs ≤ M) →
      chunkPos zs rows s ≤ 32 * (M * M) * chunkPackSum rows s
  | za :: zrest, row :: rrest, s, hzs => by
    simp only [chunkPos, chunkPackSum, mul_add]
    have hza : ∀ t, (za.get t).natAbs ≤ M := hzs za (by simp)
    have hrest : ∀ z ∈ zrest, ∀ t, (z.get t).natAbs ≤ M := fun z hz => hzs z (by simp [hz])
    have h1 := rowPos_le_bound M za hza true (za :: zrest) row s hzs
    have h2 := chunkPos_le_bound M zrest rrest s hrest
    exact Nat.add_le_add h1 h2
  | [], _, _, _ => by simp [chunkPos]
  | _ :: _, [], _, _ => by simp [chunkPos]

lemma chunkNeg_le_bound (M : ℕ) :
    ∀ (zs : List ZCol) (rows : List (List ℕ)) (s : Fin 262),
      (∀ z ∈ zs, ∀ t, (z.get t).natAbs ≤ M) →
      chunkNeg zs rows s ≤ 32 * (M * M) * chunkPackSum rows s
  | za :: zrest, row :: rrest, s, hzs => by
    simp only [chunkNeg, chunkPackSum, mul_add]
    have hza : ∀ t, (za.get t).natAbs ≤ M := hzs za (by simp)
    have hrest : ∀ z ∈ zrest, ∀ t, (z.get t).natAbs ≤ M := fun z hz => hzs z (by simp [hz])
    have h1 := rowNeg_le_bound M za hza true (za :: zrest) row s hzs
    have h2 := chunkNeg_le_bound M zrest rrest s hrest
    exact Nat.add_le_add h1 h2
  | [], _, _, _ => by simp [chunkNeg]
  | _ :: _, [], _, _ => by simp [chunkNeg]

/-! ### End-to-End `Matrix.PosSemidef` Theorem from `Acc8` Kernel Certificates -/

/-- Exact signed upper-triangle SOS coefficient on slot `c : Fin 262` for columns `zs`
and integer multiplication table `mulCoeff : Fin 262 → Fin 262 → Fin 262 → ℕ`. -/
def upperTriCoeff (zs : Fin 262 → ZCol) (mulCoeff : Fin 262 → Fin 262 → Fin 262 → ℕ)
    (c : Fin 262) : ℤ :=
  ∑ a : Fin 262, dot16 (zs a) (zs a) * (mulCoeff a a c : ℤ) +
  ∑ a : Fin 262, ∑ b : Fin 262,
    if a.1 < b.1 then (2 * dot16 (zs a) (zs b)) * (mulCoeff a b c : ℤ) else 0

/-- **End-to-End `Acc8` SOS Positivity Theorem**:
Given:
- a basis `T : Fin 262 → Matrix ι ι ℂ` with adjoint involution `adj : Fin 262 → Fin 262`
  matching `adj8Nat`,
- multiplication law `T (adj a) * T b = scale • ∑ c, mulCoeff a b c • T c` for all `a ≤ b`
  with `scale > 0`,
- an `Acc8` accumulator `acc` modeling `(pos, neg)` with no overflow (`< B416`) and
  `(pos c : ℤ) - (neg c : ℤ) = upperTriCoeff zs mulCoeff c`,
- a kernel-verified boolean check `checkTotalAcc acc (mkPow33 B416) 0 target = true`,
- and any positive denominator `denom > 0`,

then `∑ c : Fin 262, (((target[c.1] : ℤ) : ℝ) / denom : ℂ) • T c` is **`Matrix.PosSemidef`**! -/
theorem posSemidef_of_acc8_cert {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 262 → Matrix ι ι ℂ)
    (adj : Fin 262 → Fin 262)
    (hadj_nat : ∀ c : Fin 262, (adj c).1 = adj8Nat c.1)
    (hadj_inv : ∀ c : Fin 262, adj (adj c) = c)
    (hT_adj : ∀ c : Fin 262, (T c)ᴴ = T (adj c))
    (mulCoeff : Fin 262 → Fin 262 → Fin 262 → ℕ)
    (scale : ℝ) (hscale : 0 < scale)
    (hT_mul : ∀ a b : Fin 262, a.1 ≤ b.1 →
      T (adj a) * T b = (scale : ℂ) • ∑ c : Fin 262, ((mulCoeff a b c : ℕ) : ℂ) • T c)
    (zs : Fin 262 → ZCol)
    (acc : Acc8) (pos neg : Fin 262 → ℕ)
    (hmod : Acc8.Models B416 acc pos neg)
    (hpos : ∀ c : Fin 262, pos c < B416)
    (hneg : ∀ c : Fin 262, neg c < B416)
    (hdiff : ∀ c : Fin 262, (pos c : ℤ) - (neg c : ℤ) = upperTriCoeff zs mulCoeff c)
    (target : List ℤ) (hlen : target.length = 262)
    (hok : checkTotalAcc acc (mkPow33 B416) 0 target = true)
    (denom : ℝ) (hdenom : 0 < denom) :
    (∑ c : Fin 262, (((target[c.1]'(by omega) : ℤ) : ℝ) / denom : ℂ) • T c).PosSemidef := by
  let Z : Fin 16 → Fin 262 → ℤ := fun t a => (zs a).get t
  let U : Matrix ι ι ℂ :=
    ∑ a : Fin 262, (((∑ t : Fin 16, Z t a * Z t a : ℤ) : ℂ)) • (T (adj a) * T a) +
    ∑ a : Fin 262, ∑ b : Fin 262,
      if a.1 < b.1 then (((2 * ∑ t : Fin 16, Z t a * Z t b : ℤ) : ℂ)) • (T (adj a) * T b) else 0
  have hgram : ∀ a b : Fin 262, (∑ t : Fin 16, Z t a * Z t b) = dot16 (zs a) (zs b) :=
    fun a b => (dot16_eq_sum (zs a) (zs b)).symm
  have hU_eq : U = (scale : ℂ) • ∑ c : Fin 262, ((upperTriCoeff zs mulCoeff c : ℤ) : ℂ) • T c := by
    have hdiag :
        ∑ a : Fin 262, (((dot16 (zs a) (zs a) : ℤ) : ℂ)) • (T (adj a) * T a) =
        (scale : ℂ) • ∑ c : Fin 262,
          ((∑ a : Fin 262, dot16 (zs a) (zs a) * (mulCoeff a a c : ℤ) : ℤ) : ℂ) • T c := by
      have h1 : ∀ a : Fin 262,
          (((dot16 (zs a) (zs a) : ℤ) : ℂ)) • (T (adj a) * T a) =
          (scale : ℂ) • ∑ c : Fin 262,
            (((dot16 (zs a) (zs a) * (mulCoeff a a c : ℤ) : ℤ) : ℂ)) • T c := by
        intro a
        rw [hT_mul a a (le_refl _), smul_comm, Finset.smul_sum]
        congr 1; refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul]; congr 1; push_cast; ring
      simp_rw [h1, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => by simp only [Int.cast_sum, Finset.sum_smul]
    have hoff :
        ∑ a : Fin 262, ∑ b : Fin 262,
          (if a.1 < b.1 then (((2 * dot16 (zs a) (zs b) : ℤ) : ℂ)) • (T (adj a) * T b) else 0) =
        (scale : ℂ) • ∑ c : Fin 262,
          ((∑ a : Fin 262, ∑ b : Fin 262,
            if a.1 < b.1 then (2 * dot16 (zs a) (zs b)) * (mulCoeff a b c : ℤ) else 0 : ℤ) : ℂ) • T c := by
      have h1 : ∀ a b : Fin 262,
          (if a.1 < b.1 then (((2 * dot16 (zs a) (zs b) : ℤ) : ℂ)) • (T (adj a) * T b) else 0) =
          (scale : ℂ) • ∑ c : Fin 262,
            (((if a.1 < b.1 then (2 * dot16 (zs a) (zs b)) * (mulCoeff a b c : ℤ) else 0 : ℤ) : ℂ)) • T c := by
        intro a b
        by_cases hlt : a.1 < b.1
        · simp only [hlt, ↓reduceIte]
          rw [hT_mul a b (Nat.le_of_lt hlt), smul_comm, Finset.smul_sum]
          congr 1; refine Finset.sum_congr rfl fun c _ => ?_
          rw [smul_smul]; congr 1; push_cast; ring
        · simp only [hlt, ↓reduceIte, Int.cast_zero, zero_smul, Finset.sum_const_zero, smul_zero]
      simp_rw [h1, ← Finset.smul_sum]
      congr 1
      have hswap : ∀ a : Fin 262,
          ∑ b : Fin 262, ∑ c : Fin 262,
            (((if a.1 < b.1 then (2 * dot16 (zs a) (zs b)) * (mulCoeff a b c : ℤ) else 0 : ℤ) : ℂ)) • T c =
          ∑ c : Fin 262, ∑ b : Fin 262,
            (((if a.1 < b.1 then (2 * dot16 (zs a) (zs b)) * (mulCoeff a b c : ℤ) else 0 : ℤ) : ℂ)) • T c :=
        fun a => Finset.sum_comm
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => by simp only [Int.cast_sum, Finset.sum_smul]
    simp only [U, hgram]
    rw [hdiag, hoff, ← smul_add, ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul, ← Int.cast_add]; rfl
  have hU_conj : Uᴴ = (scale : ℂ) • ∑ c : Fin 262,
      ((upperTriCoeff zs mulCoeff (adj c) : ℤ) : ℂ) • T c := by
    rw [hU_eq, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_sum]
    congr 1
    let eAdj : Fin 262 ≃ Fin 262 := ⟨adj, adj, hadj_inv, hadj_inv⟩
    rw [Fintype.sum_equiv eAdj _ (fun c => ((upperTriCoeff zs mulCoeff (adj c) : ℤ) : ℂ) • T c)]
    intro c
    simp only [eAdj, Equiv.coe_fn_mk, Matrix.conjTranspose_smul, star_intCast, hT_adj, hadj_inv]
  have hcheck : ∀ c : Fin 262,
      upperTriCoeff zs mulCoeff c + upperTriCoeff zs mulCoeff (adj c) =
      target[c.1]'(by omega) := by
    intro c
    have h1 := checkTotalAcc_sound acc (mkPow33 B416) 0 target hok c.1 (by omega)
    simp only [zero_add] at h1
    rw [← hadj_nat c] at h1
    rw [Acc8.getSigned_eq_of_models hmod hpos hneg c,
        Acc8.getSigned_eq_of_models hmod hpos hneg (adj c),
        hdiff c, hdiff (adj c)] at h1
    exact h1
  have hsum_eq :
      ((scale * denom : ℝ) : ℂ) • ∑ c : Fin 262, (((target[c.1]'(by omega) : ℤ) : ℝ) / denom : ℂ) • T c =
      U + Uᴴ := by
    rw [hU_conj, hU_eq, ← smul_add, ← Finset.sum_add_distrib, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul, smul_smul, smul_smul]
    congr 1
    rw [← Int.cast_add, hcheck c]
    have hdn : (denom : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hdenom)
    push_cast
    field_simp [hdn]
  exact posSemidef_of_upperTri_eq T adj hT_adj Z
    (∑ c : Fin 262, (((target[c.1]'(by omega) : ℤ) : ℝ) / denom : ℂ) • T c)
    (scale * denom) (mul_pos hscale hdenom) hsum_eq

end Entanglement.LowDimK8
