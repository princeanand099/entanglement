/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Reps
import Entanglement.LowDimK8PackSound
import Entanglement.LowDimK8CertLift

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-!
# `Vec8` Positional Extraction Soundness & 262-Orbit Classification (`d = 4, k = 8`)

Provides:
1. `Vec8.Models B v f`: base-`B` positional modeling invariant for `Vec8` (8 limbs × 33 slots).
2. `addMat_eq_add`: exact equivalence `a.addMat pow pm w = a.add pow (matIdx pm) w` for all `pm`.
3. `unpackToVec8_models`: `unpackToVec8 (mkPow33 B) fuel x v` models `f + decodePacked fuel x`.
4. `Vec8.eq_of_models`: injective slot extraction from equal `Vec8` registers under `< B`.
5. `packedStrictIncB` / `packedStrictDecB`: strict key-order checkers implying `PackedValid 130 x`
   and `decodePacked 130 x s < B40` for all `s : Fin 262`.
6. `orbitOfValid8` & `symOp_eq_T8_matIdx`: every valid `(8, 8, 1, 1)` contingency matrix `M`
   is classified by `matIdx (packMat4Fun M) : Fin 262`, giving `symOp 8 4 1 π = T8 ⟨matIdx ..., _⟩`.
-/

open scoped BigOperators

namespace Entanglement.LowDimK8

open Entanglement.SymPower Entanglement.SymPowerComb

/-! ### 1. `Vec8` Positional Modeling Invariant -/

/-- Extract limb `l : Fin 8` of a `Vec8`. -/
def Vec8.limb (v : Vec8) (l : Fin 8) : ℕ :=
  match l.1 with
  | 0 => v.v0 | 1 => v.v1 | 2 => v.v2 | 3 => v.v3
  | 4 => v.v4 | 5 => v.v5 | 6 => v.v6 | _ => v.v7

/-- `Vec8.Models B v f` means each of the 8 limbs of `v` equals `evalLimb B (slotOf f l)`. -/
def Vec8.Models (B : ℕ) (v : Vec8) (f : Fin 262 → ℕ) : Prop :=
  ∀ l : Fin 8, v.limb l = evalLimb B (slotOf f l)

theorem Vec8.zero_models (B : ℕ) : Vec8.Models B Vec8.zero (fun _ => 0) := by
  intro l
  have hz : slotOf (fun _ => 0) l = fun _ => 0 := by funext s; unfold slotOf; split_ifs <;> rfl
  rw [hz, evalLimb_zero]
  fin_cases l <;> rfl

private lemma vec8_add_limb_aux (pow : Pow33) (a : Vec8) (ci w : ℕ) (hci : ci < 262) (l : Fin 8) :
    (a.add pow ci w).limb l =
    a.limb l + if l.1 = ci / 33 then w * pow.get (ci % 33) else 0 := by
  unfold Vec8.add
  dsimp only
  have hdiv : ci / 33 < 8 := by omega
  set k := ci / 33
  interval_cases k <;> fin_cases l <;> simp [Vec8.limb]

private lemma evalLimb_add_single (B : ℕ) (f : Fin 33 → ℕ) (r0 : Fin 33) (w : ℕ) :
    evalLimb B (fun s => f s + if s = r0 then w else 0) = evalLimb B f + w * B ^ r0.1 := by
  rw [evalLimb_add]
  apply congrArg (evalLimb B f + ·)
  unfold evalLimb
  rw [Finset.sum_eq_single r0]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ r0) h

theorem Vec8.add_models (B : ℕ) (a : Vec8) (f : Fin 262 → ℕ) (ci w : ℕ) (hci : ci < 262)
    (ha : Vec8.Models B a f) :
    Vec8.Models B (a.add (mkPow33 B) ci w) (fun s => f s + if s.1 = ci then w else 0) := by
  intro l
  rw [vec8_add_limb_aux (mkPow33 B) a ci w hci l, ha l]
  let l0 : Fin 8 := ⟨ci / 33, by omega⟩
  let r0 : Fin 33 := ⟨ci % 33, Nat.mod_lt _ (by omega)⟩
  by_cases hl : l = l0
  · subst hl
    have hpow : (mkPow33 B).get (ci % 33) = B ^ r0.1 := pow33_get_eq B r0
    have hl0 : l0.1 = ci / 33 := rfl
    simp only [hl0, ↓reduceIte, hpow]
    have hslot : slotOf (fun s => f s + if s.1 = ci then w else 0) l0 =
        fun s => slotOf f l0 s + if s = r0 then w else 0 := by
      funext s
      unfold slotOf
      by_cases hlt : l0.1 * 33 + s.1 < 262
      · simp only [hlt, ↓reduceDIte]
        have hiff : l0.1 * 33 + s.1 = ci ↔ s = r0 := by
          constructor
          · intro h; apply Fin.ext; dsimp only [l0, r0] at h ⊢; omega
          · rintro rfl; dsimp only [l0, r0]; omega
        by_cases hs : s = r0
        · have hidx : l0.1 * 33 + r0.1 = ci := by dsimp only [l0, r0]; omega
          simp [hs, hidx]
        · have hne : l0.1 * 33 + s.1 ≠ ci := fun h => hs (hiff.mp h)
          simp [hs, hne]
      · simp only [hlt, ↓reduceDIte]
        have hne : s ≠ r0 := by
          rintro rfl
          have : l0.1 * 33 + r0.1 = ci := by dsimp only [l0, r0]; omega
          omega
        simp [hne]
    rw [hslot, evalLimb_add_single]
  · have hne_val : l.1 ≠ ci / 33 := fun h => hl (Fin.ext h)
    simp only [hne_val, ↓reduceIte, add_zero]
    have hslot : slotOf (fun s => f s + if s.1 = ci then w else 0) l = slotOf f l := by
      funext s
      unfold slotOf
      by_cases hlt : l.1 * 33 + s.1 < 262
      · simp only [hlt, ↓reduceDIte]
        have hne : l.1 * 33 + s.1 ≠ ci := by
          intro h; apply hne_val
          have hs := s.2; omega
        simp [hne]
      · simp [hlt]
    rw [hslot]

/-! ### 2. `Vec8.addMat` = `Vec8.add ∘ matIdx` & `unpackToVec8` Modeling -/

private theorem ite_eq_app {α β : Type} (p : Prop) [Decidable p] (x y : β) (a b : α) (f : α → β)
    (h1 : x = f a) (h2 : y = f b) :
    (if p then x else y) = f (if p then a else b) := by
  by_cases hp : p <;> simp [hp, h1, h2]

theorem addMat_eq_add (pow : Pow33) (a : Vec8) (pm w : ℕ) :
    a.addMat pow pm w = a.add pow (matIdx pm) w := by
  unfold Vec8.addMat matIdx
  repeat (first | rfl | refine ite_eq_app _ _ _ _ _ (fun k => a.add pow k w) ?_ ?_)

private theorem ite_lt_bound {p : Prop} [Decidable p] {a b n : ℕ} (ha : a < n) (hb : b < n) :
    (if p then a else b) < n := by
  split_ifs <;> assumption

theorem matIdx_lt_262 (pm : ℕ) : matIdx pm < 262 := by
  unfold matIdx
  repeat (first | exact ite_lt_bound (by decide) (by decide) | refine ite_lt_bound ?_ ?_ | decide)

theorem Vec8.addMat_models (B : ℕ) (a : Vec8) (f : Fin 262 → ℕ) (pm w : ℕ)
    (ha : Vec8.Models B a f) :
    Vec8.Models B (a.addMat (mkPow33 B) pm w)
      (fun s => f s + if s.1 = matIdx pm then w else 0) := by
  rw [addMat_eq_add]
  exact Vec8.add_models B a f (matIdx pm) w (matIdx_lt_262 pm) ha

theorem unpackToVec8_models (B : ℕ) :
    ∀ (fuel x : ℕ) (acc : Vec8) (f : Fin 262 → ℕ),
      PackedValid fuel x →
      Vec8.Models B acc f →
      Vec8.Models B (unpackToVec8 (mkPow33 B) fuel x acc)
        (fun s => f s + decodePacked fuel x s)
  | 0, _, acc, f, _, hacc => by simpa [unpackToVec8, decodePacked] using hacc
  | fuel + 1, x, acc, f, hval, hacc => by
    unfold unpackToVec8 decodePacked
    by_cases hx : (x == 0) = true
    · simp only [hx, ↓reduceIte, add_zero]; exact hacc
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      unfold PackedValid at hval
      simp only [hx, Bool.false_eq_true, ↓reduceIte] at hval
      have hstep := Vec8.add_models B acc f (x % P48 % 512) (x % P48 / 512) hval.1 hacc
      have ih := unpackToVec8_models B fuel (x / P48) _ _ hval.2 hstep
      have heq : (fun s : Fin 262 =>
            (f s + if s.1 = x % P48 % 512 then x % P48 / 512 else 0) + decodePacked fuel (x / P48) s) =
          (fun s : Fin 262 =>
            f s + ((if s.1 = x % P48 % 512 then x % P48 / 512 else 0) + decodePacked fuel (x / P48) s)) := by
        funext s; exact Nat.add_assoc _ _ _
      exact heq ▸ ih

theorem Vec8.eq_of_models {B : ℕ} {v : Vec8} {f g : Fin 262 → ℕ}
    (hf : Vec8.Models B v f) (hg : Vec8.Models B v g)
    (hfb : ∀ s : Fin 262, f s < B) (hgb : ∀ s : Fin 262, g s < B) :
    ∀ s : Fin 262, f s = g s := by
  intro s
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hfb s)
  let l : Fin 8 := ⟨s.1 / 33, by omega⟩
  let r : Fin 33 := ⟨s.1 % 33, Nat.mod_lt _ (by omega)⟩
  have heval : evalLimb B (slotOf f l) = evalLimb B (slotOf g l) := (hf l).symm.trans (hg l)
  have hfl : ∀ t : Fin 33, slotOf f l t < B := fun t => by
    unfold slotOf; split_ifs; exact hfb _; exact hBpos
  have hgl : ∀ t : Fin 33, slotOf g l t < B := fun t => by
    unfold slotOf; split_ifs; exact hgb _; exact hBpos
  have hslot := congr_fun (evalLimb_injective B (slotOf f l) (slotOf g l) hfl hgl heval) r
  have hidx : l.1 * 33 + r.1 = s.1 := by dsimp only [l, r]; omega
  unfold slotOf at hslot
  simpa [hidx, s.2] using hslot

/-! ### 3. Strict Key-Order Checkers (`< 2^39 < B40` Guarantee) -/

/-- Check that every remaining packed key `k` satisfies `prev ≤ k < 262` and strictly increases. -/
def packedStrictIncB : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, x, lo =>
    if x == 0 then true
    else
      let k := x % P48 % 512
      (lo ≤ k) && (k < 262) && packedStrictIncB fuel (x / P48) (k + 1)

/-- Check that every remaining packed key `k` satisfies `k < hi` (with `hi ≤ 262`) and strictly decreases. -/
def packedStrictDecB : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | fuel + 1, x, hi =>
    if x == 0 then true
    else
      let k := x % P48 % 512
      (k < hi) && packedStrictDecB fuel (x / P48) k

theorem packedValid_of_strictInc :
    ∀ (fuel x lo : ℕ), packedStrictIncB fuel x lo = true → PackedValid fuel x
  | 0, _, _, _ => trivial
  | fuel + 1, x, lo, h => by
    unfold PackedValid
    unfold packedStrictIncB at h
    by_cases hx : (x == 0) = true
    · simp [hx]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1.2, packedValid_of_strictInc fuel (x / P48) (x % P48 % 512 + 1) h.2⟩

theorem decodePacked_eq_zero_of_strictInc_lt :
    ∀ (fuel x lo : ℕ) (s : Fin 262),
      packedStrictIncB fuel x lo = true → s.1 < lo → decodePacked fuel x s = 0
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, x, lo, s, h, hlt => by
    unfold decodePacked
    unfold packedStrictIncB at h
    by_cases hx : (x == 0) = true
    · simp [hx]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hne : s.1 ≠ x % P48 % 512 := by omega
      have ih := decodePacked_eq_zero_of_strictInc_lt fuel (x / P48) (x % P48 % 512 + 1) s h.2 (by omega)
      simp [hne, ih]

theorem decodePacked_lt_B40_of_strictInc :
    ∀ (fuel x lo : ℕ) (s : Fin 262),
      packedStrictIncB fuel x lo = true → decodePacked fuel x s < B40
  | 0, _, _, _, _ => by unfold decodePacked B40; omega
  | fuel + 1, x, lo, s, h => by
    unfold decodePacked
    unfold packedStrictIncB at h
    by_cases hx : (x == 0) = true
    · simp only [hx, ↓reduceIte]; unfold B40; omega
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      by_cases heq : s.1 = x % P48 % 512
      · have hrest := decodePacked_eq_zero_of_strictInc_lt fuel (x / P48) (x % P48 % 512 + 1) s h.2 (by omega)
        simp only [heq, ↓reduceIte, hrest, add_zero]
        have hmod : x % P48 < P48 := Nat.mod_lt x (by decide)
        have hP : P48 = 512 * 2 ^ 39 := by decide
        have hB : B40 = 2 ^ 40 := by decide
        omega
      · simp only [heq, ↓reduceIte, zero_add]
        exact decodePacked_lt_B40_of_strictInc fuel (x / P48) (x % P48 % 512 + 1) s h.2

theorem packedValid_of_strictDec :
    ∀ (fuel x hi : ℕ), hi ≤ 262 → packedStrictDecB fuel x hi = true → PackedValid fuel x
  | 0, _, _, _, _ => trivial
  | fuel + 1, x, hi, hhi, h => by
    unfold PackedValid
    unfold packedStrictDecB at h
    by_cases hx : (x == 0) = true
    · simp [hx]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨by omega, packedValid_of_strictDec fuel (x / P48) (x % P48 % 512) (by omega) h.2⟩

theorem decodePacked_eq_zero_of_strictDec_ge :
    ∀ (fuel x hi : ℕ) (s : Fin 262),
      packedStrictDecB fuel x hi = true → hi ≤ s.1 → decodePacked fuel x s = 0
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, x, hi, s, h, hge => by
    unfold decodePacked
    unfold packedStrictDecB at h
    by_cases hx : (x == 0) = true
    · simp [hx]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      have hne : s.1 ≠ x % P48 % 512 := by omega
      have ih := decodePacked_eq_zero_of_strictDec_ge fuel (x / P48) (x % P48 % 512) s h.2 (by omega)
      simp [hne, ih]

theorem decodePacked_lt_B40_of_strictDec :
    ∀ (fuel x hi : ℕ) (s : Fin 262),
      packedStrictDecB fuel x hi = true → decodePacked fuel x s < B40
  | 0, _, _, _, _ => by unfold decodePacked B40; omega
  | fuel + 1, x, hi, s, h => by
    unfold decodePacked
    unfold packedStrictDecB at h
    by_cases hx : (x == 0) = true
    · simp only [hx, ↓reduceIte]; unfold B40; omega
    · simp only [hx, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      by_cases heq : s.1 = x % P48 % 512
      · have hrest := decodePacked_eq_zero_of_strictDec_ge fuel (x / P48) (x % P48 % 512) s h.2 (by omega)
        simp only [heq, ↓reduceIte, hrest, add_zero]
        have hmod : x % P48 < P48 := Nat.mod_lt x (by decide)
        have hP : P48 = 512 * 2 ^ 39 := by decide
        have hB : B40 = 2 ^ 40 := by decide
        omega
      · simp only [heq, ↓reduceIte, zero_add]
        exact decodePacked_lt_B40_of_strictDec fuel (x / P48) (x % P48 % 512) s h.2

/-! ### 4. Exhaustive 262-Orbit Classification of Valid `(8, 8, 1, 1)` Matrices -/

/-- Pack a `Mat4` into the row-major base-16 integer used by `matIdx` and `LowDimK8Comb`. -/
def packMat4 (M : Mat4) : ℕ :=
  M.m00 * sh00 + M.m01 * sh10 + M.m02 * sh20 + M.m03 * sh30 +
  M.m10 * sh01 + M.m11 * sh11 + M.m12 * sh21 + M.m13 * sh31 +
  M.m20 * sh02 + M.m21 * sh12 + M.m22 * sh22 + M.m23 * sh32 +
  M.m30 * sh03 + M.m31 * sh13 + M.m32 * sh23 + M.m33 * sh33

/-- Pack a `Fin 4 → Fin 4 → ℕ` matrix into the same base-16 integer. -/
def packMat4Fun (M : Fin 4 → Fin 4 → ℕ) : ℕ :=
  ∑ i : Fin 4, ∑ j : Fin 4, M i j * 16 ^ (4 * i.1 + j.1)

lemma packMat4Fun_mat4ToFun (M : Mat4) :
    packMat4Fun (mat4ToFun M) = packMat4 M := by
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [packMat4Fun, packMat4, Fin.sum_univ_four, mat4ToFun,
    Fin.val_zero, Fin.val_one, Fin.val_two, h3,
    sh00, sh10, sh20, sh30, sh01, sh11, sh21, sh31, sh02, sh12, sh22, sh32, sh03, sh13, sh23, sh33]
  ring

lemma packMat4Fun_add (M₁ M₂ : Fin 4 → Fin 4 → ℕ) :
    packMat4Fun (fun i j => M₁ i j + M₂ i j) = packMat4Fun M₁ + packMat4Fun M₂ := by
  simp only [packMat4Fun, add_mul, Finset.sum_add_distrib]

private def mkMat4FromParams (j2 j3 : Fin 4) (i2 i3 : Fin 2) (m00 : Fin 9) : Option Mat4 :=
  let m20 := if j2.1 == 0 then 1 else 0
  let m21 := if j2.1 == 1 then 1 else 0
  let m22 := if j2.1 == 2 then 1 else 0
  let m23 := if j2.1 == 3 then 1 else 0
  let m30 := if j3.1 == 0 then 1 else 0
  let m31 := if j3.1 == 1 then 1 else 0
  let m32 := if j3.1 == 2 then 1 else 0
  let m33 := if j3.1 == 3 then 1 else 0
  let remC2 := 1 - (m22 + m32)
  let remC3 := 1 - (m23 + m33)
  if m22 + m32 > 1 || m23 + m33 > 1 then none
  else
    let m02 := if i2.1 == 0 then remC2 else 0
    let m12 := if i2.1 == 1 then remC2 else 0
    let m03 := if i3.1 == 0 then remC3 else 0
    let m13 := if i3.1 == 1 then remC3 else 0
    if m00.1 + m02 + m03 > 8 || m00.1 + m20 + m30 > 8 then none
    else
      let m01 := 8 - (m00.1 + m02 + m03)
      let m10 := 8 - (m00.1 + m20 + m30)
      if m10 + m12 + m13 > 8 then none
      else
        let m11 := 8 - (m10 + m12 + m13)
        if m01 + m11 + m21 + m31 == 8 then
          some ⟨m00.1, m01, m02, m03, m10, m11, m12, m13, m20, m21, m22, m23, m30, m31, m32, m33⟩
        else none

private def mat4EqB' (A B : Mat4) : Bool :=
  (A.m00 == B.m00) && (A.m01 == B.m01) && (A.m02 == B.m02) && (A.m03 == B.m03) &&
  (A.m10 == B.m10) && (A.m11 == B.m11) && (A.m12 == B.m12) && (A.m13 == B.m13) &&
  (A.m20 == B.m20) && (A.m21 == B.m21) && (A.m22 == B.m22) && (A.m23 == B.m23) &&
  (A.m30 == B.m30) && (A.m31 == B.m31) && (A.m32 == B.m32) && (A.m33 == B.m33)

private lemma mat4_eq_of_eqB' {A B : Mat4} (h : mat4EqB' A B = true) : A = B := by
  cases A; cases B
  simp only [mat4EqB', Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  subst h0; subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
  subst h8; subst h9; subst h10; subst h11; subst h12; subst h13; subst h14; subst h15
  rfl

private lemma checkAllValid8 :
    ∀ (j2 j3 : Fin 4) (i2 i3 : Fin 2) (m00 : Fin 9),
      (match mkMat4FromParams j2 j3 i2 i3 m00 with
      | none => true
      | some M =>
        let idx := matIdx (packMat4 M)
        if h : idx < mats8.length then mat4EqB' (mats8[idx]'h) M else false) = true := by
  decide +kernel

/-- **Exhaustive 262-Orbit Classification**:
Every `4 × 4` natural-number matrix `M` with row and column sums `(8, 8, 1, 1)` equals
`mat4ToFun (mat8 ⟨matIdx (packMat4Fun M), _⟩)`. -/
theorem orbitOfValid8 (M : Fin 4 → Fin 4 → ℕ)
    (hrow : ∀ i : Fin 4, ∑ j : Fin 4, M i j = blockSize 8 i)
    (hcol : ∀ j : Fin 4, ∑ i : Fin 4, M i j = blockSize 8 j) :
    mat4ToFun (mat8 ⟨matIdx (packMat4Fun M), matIdx_lt_262 _⟩) = M := by
  have hr0 := hrow 0; have hr1 := hrow 1; have hr2 := hrow 2; have hr3 := hrow 3
  have hc0 := hcol 0; have hc1 := hcol 1; have hc2 := hcol 2; have hc3 := hcol 3
  simp only [Fin.sum_univ_four, blockSize] at hr0 hr1 hr2 hr3 hc0 hc1 hc2 hc3
  let Mrec : Mat4 :=
    ⟨M 0 0, M 0 1, M 0 2, M 0 3,
     M 1 0, M 1 1, M 1 2, M 1 3,
     M 2 0, M 2 1, M 2 2, M 2 3,
     M 3 0, M 3 1, M 3 2, M 3 3⟩
  have hMfun : mat4ToFun Mrec = M := by
    funext i j; fin_cases i <;> fin_cases j <;> rfl
  let j2 : Fin 4 :=
    if M 2 0 = 1 then 0 else if M 2 1 = 1 then 1 else if M 2 2 = 1 then 2 else 3
  let j3 : Fin 4 :=
    if M 3 0 = 1 then 0 else if M 3 1 = 1 then 1 else if M 3 2 = 1 then 2 else 3
  let i2 : Fin 2 := if M 1 2 = 1 then 1 else 0
  let i3 : Fin 2 := if M 1 3 = 1 then 1 else 0
  let m00 : Fin 9 := ⟨M 0 0, by omega⟩
  have hmk : mkMat4FromParams j2 j3 i2 i3 m00 = some Mrec := by
    unfold mkMat4FromParams
    have hj2_0 : (if (j2.1 == 0) = true then 1 else 0) = M 2 0 := by dsimp [j2]; split_ifs <;> simp_all <;> omega
    have hj2_1 : (if (j2.1 == 1) = true then 1 else 0) = M 2 1 := by dsimp [j2]; split_ifs <;> simp_all <;> omega
    have hj2_2 : (if (j2.1 == 2) = true then 1 else 0) = M 2 2 := by dsimp [j2]; split_ifs <;> simp_all <;> omega
    have hj2_3 : (if (j2.1 == 3) = true then 1 else 0) = M 2 3 := by dsimp [j2]; split_ifs <;> simp_all <;> omega
    have hj3_0 : (if (j3.1 == 0) = true then 1 else 0) = M 3 0 := by dsimp [j3]; split_ifs <;> simp_all <;> omega
    have hj3_1 : (if (j3.1 == 1) = true then 1 else 0) = M 3 1 := by dsimp [j3]; split_ifs <;> simp_all <;> omega
    have hj3_2 : (if (j3.1 == 2) = true then 1 else 0) = M 3 2 := by dsimp [j3]; split_ifs <;> simp_all <;> omega
    have hj3_3 : (if (j3.1 == 3) = true then 1 else 0) = M 3 3 := by dsimp [j3]; split_ifs <;> simp_all <;> omega
    simp only [hj2_0, hj2_1, hj2_2, hj2_3, hj3_0, hj3_1, hj3_2, hj3_3]
    have hrem2 : 1 - (M 2 2 + M 3 2) = M 0 2 + M 1 2 := by omega
    have hrem3 : 1 - (M 2 3 + M 3 3) = M 0 3 + M 1 3 := by omega
    have hcond1 : (M 2 2 + M 3 2 > 1 || M 2 3 + M 3 3 > 1) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond1, Bool.false_eq_true, ↓reduceIte]
    have hi2_0 : (if (i2.1 == 0) = true then 1 - (M 2 2 + M 3 2) else 0) = M 0 2 := by
      dsimp [i2]; split_ifs <;> simp_all <;> omega
    have hi2_1 : (if (i2.1 == 1) = true then 1 - (M 2 2 + M 3 2) else 0) = M 1 2 := by
      dsimp [i2]; split_ifs <;> simp_all <;> omega
    have hi3_0 : (if (i3.1 == 0) = true then 1 - (M 2 3 + M 3 3) else 0) = M 0 3 := by
      dsimp [i3]; split_ifs <;> simp_all <;> omega
    have hi3_1 : (if (i3.1 == 1) = true then 1 - (M 2 3 + M 3 3) else 0) = M 1 3 := by
      dsimp [i3]; split_ifs <;> simp_all <;> omega
    simp only [hi2_0, hi2_1, hi3_0, hi3_1]
    have hcond2 : (m00.1 + M 0 2 + M 0 3 > 8 || m00.1 + M 2 0 + M 3 0 > 8) = false := by
      simp only [m00, Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
    have hm01 : 8 - (m00.1 + M 0 2 + M 0 3) = M 0 1 := by dsimp [m00]; omega
    have hm10 : 8 - (m00.1 + M 2 0 + M 3 0) = M 1 0 := by dsimp [m00]; omega
    simp only [hm01, hm10]
    have hcond3 : ¬ (M 1 0 + M 1 2 + M 1 3 > 8) := by omega
    simp only [hcond3, ↓reduceIte]
    have hm11 : 8 - (M 1 0 + M 1 2 + M 1 3) = M 1 1 := by omega
    simp only [hm11, hc1, beq_self_eq_true, ↓reduceIte]
    rfl
  have hchk := checkAllValid8 j2 j3 i2 i3 m00
  rw [hmk] at hchk
  dsimp only at hchk
  have hlt : matIdx (packMat4 Mrec) < mats8.length := by
    rw [mats8_length]; exact matIdx_lt_262 _
  simp only [hlt, ↓reduceDIte] at hchk
  have heq : mat8 ⟨matIdx (packMat4 Mrec), matIdx_lt_262 _⟩ = Mrec := mat4_eq_of_eqB' hchk
  have hpm : packMat4Fun M = packMat4 Mrec := by
    rw [← hMfun, packMat4Fun_mat4ToFun]
  rw [hpm, heq, hMfun]

/-- **Universal `symOp` → `T8` Orbit Reduction**:
For any permutation `π : Perm (Fin 18)`, letting `M_π i j := cmat (block4 8) (block4 8) π j i`,
we have `symOp 8 4 1 π = T8 ⟨matIdx (packMat4Fun M_π), _⟩`. -/
theorem symOp_eq_T8_matIdx (π : Equiv.Perm (Fin 18)) :
    let M : Fin 4 → Fin 4 → ℕ := fun i j => cmat (block4 8) (block4 8) π j i
    symOp 8 4 1 π = T8 ⟨matIdx (packMat4Fun M), matIdx_lt_262 _⟩ := by
  intro M
  have hrow : ∀ i : Fin 4, ∑ j : Fin 4, M i j = blockSize 8 i := by
    intro i
    have hsum : ∑ j : Fin 4, (Finset.univ.filter fun x : Fin 18 => block4 8 x = i ∧ block4 8 (π x) = j).card =
        (Finset.univ.filter fun x : Fin 18 => block4 8 x = i).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro j₁ _ j₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        exact hne (hx1.2.2.symm.trans hx2.2.2)
    change ∑ j : Fin 4, (Finset.univ.filter fun x : Fin 18 => block4 8 x = i ∧ block4 8 (π x) = j).card = blockSize 8 i
    rw [hsum, ← Fintype.card_subtype]
    convert card_block4_fiber 8 i
  have hcol : ∀ j : Fin 4, ∑ i : Fin 4, M i j = blockSize 8 j := by
    intro j
    have hsum : ∑ i : Fin 4, (Finset.univ.filter fun x : Fin 18 => block4 8 x = i ∧ block4 8 (π x) = j).card =
        (Finset.univ.filter fun x : Fin 18 => block4 8 (π x) = j).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro i₁ _ i₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_filter] at hx1 hx2
        exact hne (hx1.2.1.symm.trans hx2.2.1)
    change ∑ i : Fin 4, (Finset.univ.filter fun x : Fin 18 => block4 8 x = i ∧ block4 8 (π x) = j).card = blockSize 8 j
    rw [hsum, ← Fintype.card_subtype]
    have hbij : Fintype.card { x : Fin 18 // block4 8 (π x) = j } =
        Fintype.card { y : Fin 18 // block4 8 y = j } :=
      Fintype.card_congr
        { toFun := fun x => ⟨π x.1, x.2⟩
          invFun := fun y => ⟨π⁻¹ y.1, by simp [Equiv.Perm.inv_def, y.2]⟩
          left_inv := fun x => by ext; simp [Equiv.Perm.inv_def]
          right_inv := fun y => by ext; simp [Equiv.Perm.inv_def] }
    rw [hbij]
    convert card_block4_fiber 8 j
  apply symOp_eq_of_cmat_eq
  funext j i
  rw [cmat_rep8, orbitOfValid8 M hrow hcol]

end Entanglement.LowDimK8
