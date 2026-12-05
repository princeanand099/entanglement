/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8BoundsLift

/-!
# Soundness Lifting of the Affine Hyperplane (`haff`) Kernel Certificate (`d = 4, k = 8`)

Lifts the `evalHaff` / `checkZeroAcc` kernel verification in `LowDimK8Haff` into an exact
matrix annihilation theorem `(∑ a : Fin 262, ((vs[a] / denom : ℝ) : ℂ) • T a) * S = 0`:
1. `evalHaffAcc`, `checkZeroAccB`: exact mirrors of the pure-Core `LowDimK8Haff` evaluators.
2. `evalHaffAcc_models`: exact `Acc8.Models` soundness invariant.
3. `haffPos_le`, `haffNeg_le`: unconditional non-circular `< B416` no-overflow bounds
   (`M ≤ 2 ^ 64` and `262` terms give `< 2 ^ 120 < 2 ^ 416 = B416`).
4. `mul_swap_eq_zero_of_haff`: complete matrix annihilation theorem `(J - Q) * T(swap01) = 0`.
-/

open scoped Matrix BigOperators

namespace Entanglement.LowDimK8

/-- Accumulate `∑_i v_i • decodePacked 130 p_i` in an `Acc8` register. -/
def evalHaffAcc (pow : Pow33) : List ℤ → List ℕ → Acc8 → Acc8
  | v :: vs, p :: ps, acc =>
    let acc' := match v with
      | Int.ofNat 0 => acc
      | Int.ofNat n => addPackedPos pow n 130 p acc
      | Int.negSucc n => addPackedNeg pow (n + 1) 130 p acc
    evalHaffAcc pow vs ps acc'
  | _, _, acc => acc

/-- Check that `acc.getSigned pow i == 0` for all `i < n`. -/
def checkZeroAccB (pow : Pow33) : ℕ → Acc8 → Bool
  | 0, _ => true
  | n + 1, acc => (acc.getSigned pow n == 0) && checkZeroAccB pow n acc

def haffPos : List ℤ → List ℕ → Fin 262 → ℕ
  | v :: vs, p :: ps, s => intPos v * decodePacked 130 p s + haffPos vs ps s
  | _, _, _ => 0

def haffNeg : List ℤ → List ℕ → Fin 262 → ℕ
  | v :: vs, p :: ps, s => intNeg v * decodePacked 130 p s + haffNeg vs ps s
  | _, _, _ => 0

def haffSigned : List ℤ → List ℕ → Fin 262 → ℤ
  | v :: vs, p :: ps, s => v * (decodePacked 130 p s : ℤ) + haffSigned vs ps s
  | _, _, _ => 0

lemma haffPos_sub_haffNeg :
    ∀ (vs : List ℤ) (ps : List ℕ) (s : Fin 262),
      (haffPos vs ps s : ℤ) - (haffNeg vs ps s : ℤ) = haffSigned vs ps s
  | v :: vs, p :: ps, s => by
    simp only [haffPos, haffNeg, haffSigned, Nat.cast_add, Nat.cast_mul]
    have ih := haffPos_sub_haffNeg vs ps s
    have hv := intPos_sub_intNeg v
    nlinarith
  | [], _, _ => by simp [haffPos, haffNeg, haffSigned]
  | _ :: _, [], _ => by simp [haffPos, haffNeg, haffSigned]

private lemma evalHaff_step_models (B : ℕ) (v : ℤ) (p : ℕ) (acc : Acc8) (pos neg : Fin 262 → ℕ)
    (hp : PackedValid 130 p) (hacc : Acc8.Models B acc pos neg) :
    Acc8.Models B
      (match v with
       | Int.ofNat 0 => acc
       | Int.ofNat n => addPackedPos (mkPow33 B) n 130 p acc
       | Int.negSucc n => addPackedNeg (mkPow33 B) (n + 1) 130 p acc)
      (fun s => pos s + intPos v * decodePacked 130 p s)
      (fun s => neg s + intNeg v * decodePacked 130 p s) := by
  cases v with
  | ofNat n =>
    cases n with
    | zero =>
      dsimp only [intPos, intNeg]
      have hp0 : (fun s => pos s + 0 * decodePacked 130 p s) = pos := by funext s; simp
      have hn0 : (fun s => neg s + 0 * decodePacked 130 p s) = neg := by funext s; simp
      rw [hp0, hn0]; exact hacc
    | succ m =>
      dsimp only [intPos, intNeg]
      have h := addPackedPos_models B (m + 1) 130 p acc pos neg hp hacc
      have hn0 : (fun s => neg s + 0 * decodePacked 130 p s) = neg := by funext s; simp
      rw [hn0]; exact h
  | negSucc n =>
    dsimp only [intPos, intNeg]
    have h := addPackedNeg_models B (n + 1) 130 p acc pos neg hp hacc
    have hp0 : (fun s => pos s + 0 * decodePacked 130 p s) = pos := by funext s; simp
    rw [hp0]; exact h

theorem evalHaffAcc_models (B : ℕ) :
    ∀ (vs : List ℤ) (ps : List ℕ) (acc : Acc8) (pos neg : Fin 262 → ℕ),
      (∀ p ∈ ps, PackedValid 130 p) →
      Acc8.Models B acc pos neg →
      Acc8.Models B (evalHaffAcc (mkPow33 B) vs ps acc)
        (fun s => pos s + haffPos vs ps s)
        (fun s => neg s + haffNeg vs ps s)
  | v :: vs, p :: ps, acc, pos, neg, hval, hacc => by
    have hp : PackedValid 130 p := hval p (by simp)
    have hps : ∀ q ∈ ps, PackedValid 130 q := fun q hq => hval q (by simp [hq])
    unfold evalHaffAcc
    dsimp only
    have hstep := evalHaff_step_models B v p acc pos neg hp hacc
    have ih := evalHaffAcc_models B vs ps _ _ _ hps hstep
    have hp_eq : (fun s => (pos s + intPos v * decodePacked 130 p s) + haffPos vs ps s) =
        (fun s => pos s + haffPos (v :: vs) (p :: ps) s) := by
      funext s; exact Nat.add_assoc _ _ _
    have hn_eq : (fun s => (neg s + intNeg v * decodePacked 130 p s) + haffNeg vs ps s) =
        (fun s => neg s + haffNeg (v :: vs) (p :: ps) s) := by
      funext s; exact Nat.add_assoc _ _ _
    rw [← hp_eq, ← hn_eq]
    exact ih
  | [], _, acc, pos, neg, _, hacc => by simpa [evalHaffAcc, haffPos, haffNeg] using hacc
  | _ :: _, [], acc, pos, neg, _, hacc => by simpa [evalHaffAcc, haffPos, haffNeg] using hacc

theorem haffPos_le (M : ℕ) (s : Fin 262) :
    ∀ (vs : List ℤ) (ps : List ℕ),
      (∀ v ∈ vs, v.natAbs ≤ M) →
      haffPos vs ps s ≤ M * (ps.length * (130 * 2 ^ 39))
  | v :: vs, p :: ps, hvs => by
    simp only [haffPos, List.length_cons]
    have hv : intPos v ≤ M := le_trans (intPos_le_natAbs v) (hvs v (by simp))
    have hrest : ∀ u ∈ vs, u.natAbs ≤ M := fun u hu => hvs u (by simp [hu])
    have h1 : intPos v * decodePacked 130 p s ≤ M * (130 * 2 ^ 39) :=
      Nat.mul_le_mul hv (decodePacked_le s 130 p)
    have h2 := haffPos_le M s vs ps hrest
    have hadd : M * ((ps.length + 1) * (130 * 2 ^ 39)) =
        M * (130 * 2 ^ 39) + M * (ps.length * (130 * 2 ^ 39)) := by ring
    omega
  | [], _, _ => by simp [haffPos]
  | _ :: _, [], _ => by simp [haffPos]

theorem haffNeg_le (M : ℕ) (s : Fin 262) :
    ∀ (vs : List ℤ) (ps : List ℕ),
      (∀ v ∈ vs, v.natAbs ≤ M) →
      haffNeg vs ps s ≤ M * (ps.length * (130 * 2 ^ 39))
  | v :: vs, p :: ps, hvs => by
    simp only [haffNeg, List.length_cons]
    have hv : intNeg v ≤ M := le_trans (intNeg_le_natAbs v) (hvs v (by simp))
    have hrest : ∀ u ∈ vs, u.natAbs ≤ M := fun u hu => hvs u (by simp [hu])
    have h1 : intNeg v * decodePacked 130 p s ≤ M * (130 * 2 ^ 39) :=
      Nat.mul_le_mul hv (decodePacked_le s 130 p)
    have h2 := haffNeg_le M s vs ps hrest
    have hadd : M * ((ps.length + 1) * (130 * 2 ^ 39)) =
        M * (130 * 2 ^ 39) + M * (ps.length * (130 * 2 ^ 39)) := by ring
    omega
  | [], _, _ => by simp [haffNeg]
  | _ :: _, [], _ => by simp [haffNeg]

theorem haff_no_overflow_B416 {M len : ℕ} (hM : M ≤ 2 ^ 64) (hlen : len ≤ 262) :
    M * (len * (130 * 2 ^ 39)) < B416 := by
  have h1 : M * (len * (130 * 2 ^ 39)) ≤ 2 ^ 64 * (262 * (130 * 2 ^ 39)) :=
    Nat.mul_le_mul hM (Nat.mul_le_mul_right _ hlen)
  have h2 : 2 ^ 64 * (262 * (130 * 2 ^ 39)) < 2 ^ 120 := by norm_num
  have h3 : 2 ^ 120 ≤ B416 := by
    have h416 : B416 = 2 ^ 416 := rfl
    rw [h416]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_le_of_lt (le_trans h1 (le_of_lt h2)) (lt_of_lt_of_le (by norm_num : 2 ^ 120 < 2 ^ 121)
    (by
      have h416 : B416 = 2 ^ 416 := rfl
      rw [h416]
      exact Nat.pow_le_pow_right (by omega) (by omega)))

theorem checkZeroAccB_sound (pow : Pow33) (acc : Acc8) :
    ∀ (n : ℕ), checkZeroAccB pow n acc = true →
      ∀ (i : ℕ), i < n → acc.getSigned pow i = 0
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [checkZeroAccB, Bool.and_eq_true, beq_iff_eq] at h
    by_cases heq : i = n
    · subst heq; exact h.1
    · exact checkZeroAccB_sound pow acc n h.2 i (by omega)

lemma haffSigned_eq_sum (s : Fin 262) :
    ∀ (vs : List ℤ) (ps : List ℕ) (n : ℕ) (hv : vs.length = n) (hp : ps.length = n),
      haffSigned vs ps s =
      ∑ a : Fin n, (vs[a.1]'(by omega)) * (decodePacked 130 (ps[a.1]'(by omega)) s : ℤ)
  | [], [], 0, _, _ => by simp [haffSigned]
  | v :: vs, p :: ps, n + 1, hv, hp => by
    have hv' : vs.length = n := by simpa using hv
    have hp' : ps.length = n := by simpa using hp
    simp only [haffSigned, Fin.sum_univ_succ]
    rw [haffSigned_eq_sum s vs ps n hv' hp']
    simp
  | [], _, _ + 1, hv, _ => by simp at hv
  | _ :: _, _, 0, hv, _ => by simp at hv
  | _ :: _, [], _ + 1, _, hp => by simp at hp

/-- **Matrix Annihilation Theorem (`(J - Q) * T(swap01) = 0`)**:
If `checkZeroAccB (mkPow33 B416) 262 (evalHaffAcc (mkPow33 B416) vs ps Acc8.zero) = true`,
every `p ∈ ps` is `PackedValid 130`, every `v ∈ vs` has `v.natAbs ≤ 2^64`, and
`T a * S = scale • ∑ c, decodePacked 130 ps[a] c • T c`, then
`(∑ a : Fin 262, ((vs[a] : ℝ) / denom : ℂ) • T a) * S = 0`. -/
theorem mul_swap_eq_zero_of_haff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin 262 → Matrix ι ι ℂ) (S : Matrix ι ι ℂ)
    (vs : List ℤ) (hvs_len : vs.length = 262) (hvs_bd : ∀ v ∈ vs, v.natAbs ≤ 2 ^ 64)
    (ps : List ℕ) (hps_len : ps.length = 262) (hps_val : ∀ p ∈ ps, PackedValid 130 p)
    (scale : ℂ)
    (hT_mul : ∀ a : Fin 262,
      T a * S = scale • ∑ c : Fin 262, ((decodePacked 130 (ps[a.1]'(by omega)) c : ℕ) : ℂ) • T c)
    (hok : checkZeroAccB (mkPow33 B416) 262 (evalHaffAcc (mkPow33 B416) vs ps Acc8.zero) = true)
    (denom : ℂ) :
    (∑ a : Fin 262, (((vs[a.1]'(by omega) : ℤ) : ℂ) / denom) • T a) * S = 0 := by
  have hmod := evalHaffAcc_models B416 vs ps Acc8.zero (fun _ => 0) (fun _ => 0)
    hps_val (Acc8.models_zero B416)
  have hpos : ∀ c : Fin 262, 0 + haffPos vs ps c < B416 := fun c => by
    simp only [zero_add]
    exact lt_of_le_of_lt (haffPos_le (2 ^ 64) c vs ps hvs_bd)
      (haff_no_overflow_B416 (le_refl _) (by omega))
  have hneg : ∀ c : Fin 262, 0 + haffNeg vs ps c < B416 := fun c => by
    simp only [zero_add]
    exact lt_of_le_of_lt (haffNeg_le (2 ^ 64) c vs ps hvs_bd)
      (haff_no_overflow_B416 (le_refl _) (by omega))
  have hzero_coeff : ∀ c : Fin 262,
      ∑ a : Fin 262, ((vs[a.1]'(by omega) : ℤ) : ℂ) *
        ((decodePacked 130 (ps[a.1]'(by omega)) c : ℕ) : ℂ) = 0 := by
    intro c
    have hz := checkZeroAccB_sound (mkPow33 B416) _ 262 hok c.1 c.2
    rw [Acc8.getSigned_eq_of_models hmod hpos hneg c] at hz
    simp only [zero_add] at hz
    rw [haffPos_sub_haffNeg, haffSigned_eq_sum c vs ps 262 hvs_len hps_len] at hz
    have hzc := congr_arg (fun z : ℤ => (z : ℂ)) hz
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_zero] using hzc
  rw [Finset.sum_mul]
  have hstep : ∀ a : Fin 262,
      ((((vs[a.1]'(by omega) : ℤ) : ℂ) / denom) • T a) * S =
      (scale / denom) • ∑ c : Fin 262,
        (((vs[a.1]'(by omega) : ℤ) : ℂ) * ((decodePacked 130 (ps[a.1]'(by omega)) c : ℕ) : ℂ)) • T c := by
    intro a
    rw [Matrix.smul_mul, hT_mul a, smul_smul, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul, smul_smul]
    congr 1; ring
  simp_rw [hstep, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ c : Fin 262,
      ∑ a : Fin 262,
        (((vs[a.1]'(by omega) : ℤ) : ℂ) * ((decodePacked 130 (ps[a.1]'(by omega)) c : ℕ) : ℂ)) • T c = 0 := by
    intro c
    rw [← Finset.sum_smul, hzero_coeff c, zero_smul]
  simp [hinner]

end Entanglement.LowDimK8
