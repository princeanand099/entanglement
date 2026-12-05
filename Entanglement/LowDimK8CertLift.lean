/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Types
import Entanglement.LowDimK8PackSound
import Entanglement.LowDimK8SOSBridge

/-!
# Soundness Lifting from `Acc8` Kernel Certificates to Exact `Fin 262` Algebra

Connects the pure-Core `Pow33` / `Acc8` / `addPackedPos` / `addPackedNeg` / `evalRow` /
`evalChunk` arithmetic in `LowDimK8Types` to exact `Fin 262` signed integer identities:
1. `pow33_get_eq`: `(mkPow33 b).get r.1 = b ^ r.1` for all `r : Fin 33`.
2. `Acc8.Models`: Exact positional representation invariant on all 8 positive and 8 negative limbs.
3. `Acc8.models_zero`, `Acc8.models_add`, `Acc8.models_addPos`, `Acc8.models_addNeg`:
   Homomorphism lemmas showing every `Acc8` step preserves exact slot sums.
4. `Acc8.getSigned_eq_of_models`: Exact signed integer extraction for all `c : Fin 262`.
5. `decodePacked`, `PackedValid`, `addPackedPos_models`, `addPackedNeg_models`:
   Exact soundness of base-`2^48` packed multiplication-table accumulation.
6. `evalRow_models`, `evalChunk_models`:
   Exact soundness of row and chunk SOS accumulation against `dot16`.
7. `checkTotalAcc_sound`:
   Exact `Fin 262` integer identity extraction from boolean `checkTotal` certificates.
-/

open scoped BigOperators

namespace Entanglement.LowDimK8

lemma pow33_get_eq (b : ℕ) (r : Fin 33) : (mkPow33 b).get r.1 = b ^ r.1 := by
  fin_cases r <;> simp [mkPow33, Pow33.get] <;> ring

/-- Extract limb `l : Fin 8` of the positive accumulator. -/
def Acc8.posLimb (a : Acc8) : Fin 8 → ℕ
  | ⟨0, _⟩ => a.p0 | ⟨1, _⟩ => a.p1 | ⟨2, _⟩ => a.p2 | ⟨3, _⟩ => a.p3
  | ⟨4, _⟩ => a.p4 | ⟨5, _⟩ => a.p5 | ⟨6, _⟩ => a.p6 | ⟨7, _⟩ => a.p7

/-- Extract limb `l : Fin 8` of the negative accumulator. -/
def Acc8.negLimb (a : Acc8) : Fin 8 → ℕ
  | ⟨0, _⟩ => a.n0 | ⟨1, _⟩ => a.n1 | ⟨2, _⟩ => a.n2 | ⟨3, _⟩ => a.n3
  | ⟨4, _⟩ => a.n4 | ⟨5, _⟩ => a.n5 | ⟨6, _⟩ => a.n6 | ⟨7, _⟩ => a.n7

/-- Restrict a 262-slot function `f : Fin 262 → ℕ` to limb `l : Fin 8`, slot `r : Fin 33`. -/
def slotOf (f : Fin 262 → ℕ) (l : Fin 8) (r : Fin 33) : ℕ :=
  if h : l.1 * 33 + r.1 < 262 then f ⟨l.1 * 33 + r.1, h⟩ else 0

/-- `Acc8.Models B a pos neg` asserts that all 8 positive and 8 negative limbs of `a`
are exact base-`B` positional encodings of `pos, neg : Fin 262 → ℕ`. -/
def Acc8.Models (B : ℕ) (a : Acc8) (pos neg : Fin 262 → ℕ) : Prop :=
  (∀ l : Fin 8, a.posLimb l = evalLimb B (slotOf pos l)) ∧
  (∀ l : Fin 8, a.negLimb l = evalLimb B (slotOf neg l))

lemma Acc8.models_zero (B : ℕ) : Acc8.Models B Acc8.zero (fun _ => 0) (fun _ => 0) := by
  constructor <;> intro l <;> fin_cases l <;>
    simp [Acc8.posLimb, Acc8.negLimb, Acc8.zero, evalLimb, slotOf]

lemma Acc8.models_add {B : ℕ} {a b : Acc8} {p₁ n₁ p₂ n₂ : Fin 262 → ℕ}
    (ha : Acc8.Models B a p₁ n₁) (hb : Acc8.Models B b p₂ n₂) :
    Acc8.Models B (a.add b) (fun c => p₁ c + p₂ c) (fun c => n₁ c + n₂ c) := by
  have hslot : ∀ (f g : Fin 262 → ℕ) (l : Fin 8),
      slotOf (fun c => f c + g c) l = fun r => slotOf f l r + slotOf g l r := by
    intro f g l; funext r; unfold slotOf; split_ifs <;> simp
  constructor
  · intro l
    have h1 : (a.add b).posLimb l = a.posLimb l + b.posLimb l := by
      fin_cases l <;> rfl
    rw [h1, ha.1 l, hb.1 l, hslot, evalLimb_add]
  · intro l
    have h1 : (a.add b).negLimb l = a.negLimb l + b.negLimb l := by
      fin_cases l <;> rfl
    rw [h1, ha.2 l, hb.2 l, hslot, evalLimb_add]

private lemma addPos_posLimb_aux (pow : Pow33) (a : Acc8) (ci x : ℕ) (k : ℕ)
    (hk : ci / 33 = k) (hlt : k < 8) (l : Fin 8) :
    (a.addPos pow ci x).posLimb l =
    a.posLimb l + if l.1 = k then x * pow.get (ci % 33) else 0 := by
  unfold Acc8.addPos
  dsimp only
  rw [hk]
  fin_cases l <;> interval_cases k <;> simp [Acc8.posLimb]

private lemma addPos_negLimb_aux (pow : Pow33) (a : Acc8) (ci x : ℕ) (k : ℕ)
    (hk : ci / 33 = k) (hlt : k < 8) (l : Fin 8) :
    (a.addPos pow ci x).negLimb l = a.negLimb l := by
  unfold Acc8.addPos
  dsimp only
  rw [hk]
  fin_cases l <;> interval_cases k <;> simp [Acc8.negLimb]

private lemma addNeg_posLimb_aux (pow : Pow33) (a : Acc8) (ci x : ℕ) (k : ℕ)
    (hk : ci / 33 = k) (hlt : k < 8) (l : Fin 8) :
    (a.addNeg pow ci x).posLimb l = a.posLimb l := by
  unfold Acc8.addNeg
  dsimp only
  rw [hk]
  fin_cases l <;> interval_cases k <;> simp [Acc8.posLimb]

private lemma addNeg_negLimb_aux (pow : Pow33) (a : Acc8) (ci x : ℕ) (k : ℕ)
    (hk : ci / 33 = k) (hlt : k < 8) (l : Fin 8) :
    (a.addNeg pow ci x).negLimb l =
    a.negLimb l + if l.1 = k then x * pow.get (ci % 33) else 0 := by
  unfold Acc8.addNeg
  dsimp only
  rw [hk]
  fin_cases l <;> interval_cases k <;> simp [Acc8.negLimb]

lemma Acc8.posLimb_addPos (pow : Pow33) (a : Acc8) (c : Fin 262) (x : ℕ) (l : Fin 8) :
    (a.addPos pow c.1 x).posLimb l =
    a.posLimb l + if l.1 = c.1 / 33 then x * pow.get (c.1 % 33) else 0 :=
  addPos_posLimb_aux pow a c.1 x (c.1 / 33) rfl (by omega) l

lemma Acc8.negLimb_addPos (pow : Pow33) (a : Acc8) (c : Fin 262) (x : ℕ) (l : Fin 8) :
    (a.addPos pow c.1 x).negLimb l = a.negLimb l :=
  addPos_negLimb_aux pow a c.1 x (c.1 / 33) rfl (by omega) l

lemma Acc8.posLimb_addNeg (pow : Pow33) (a : Acc8) (c : Fin 262) (x : ℕ) (l : Fin 8) :
    (a.addNeg pow c.1 x).posLimb l = a.posLimb l :=
  addNeg_posLimb_aux pow a c.1 x (c.1 / 33) rfl (by omega) l

lemma Acc8.negLimb_addNeg (pow : Pow33) (a : Acc8) (c : Fin 262) (x : ℕ) (l : Fin 8) :
    (a.addNeg pow c.1 x).negLimb l =
    a.negLimb l + if l.1 = c.1 / 33 then x * pow.get (c.1 % 33) else 0 :=
  addNeg_negLimb_aux pow a c.1 x (c.1 / 33) rfl (by omega) l

lemma slotOf_add_single (f : Fin 262 → ℕ) (c : Fin 262) (x : ℕ) (l : Fin 8) :
    slotOf (fun s => f s + if s = c then x else 0) l =
    fun r => slotOf f l r + if l.1 = c.1 / 33 ∧ r.1 = c.1 % 33 then x else 0 := by
  funext r
  unfold slotOf
  by_cases hlt : l.1 * 33 + r.1 < 262
  · simp only [hlt, ↓reduceDIte]
    have hiff : (⟨l.1 * 33 + r.1, hlt⟩ : Fin 262) = c ↔ l.1 = c.1 / 33 ∧ r.1 = c.1 % 33 := by
      simp only [Fin.ext_iff]
      have hr : r.1 < 33 := r.2
      omega
    simp [hiff]
  · simp only [hlt, ↓reduceDIte, zero_add]
    symm
    refine ite_eq_right_iff.mpr fun ⟨hl, hr⟩ => ?_
    have : l.1 * 33 + r.1 = c.1 := by omega
    exact absurd (this.symm ▸ c.2) hlt

private lemma evalLimb_single_val (B : ℕ) (r0 : Fin 33) (x : ℕ) :
    evalLimb B (fun r : Fin 33 => if r.1 = r0.1 then x else 0) = x * B ^ r0.1 := by
  unfold evalLimb
  rw [Finset.sum_eq_single r0]
  · simp
  · intro r _ hne
    have hval : r.1 ≠ r0.1 := fun h => hne (Fin.ext h)
    simp [hval]
  · intro h; exact absurd (Finset.mem_univ r0) h

private lemma evalLimb_cond_single (B : ℕ) (l : Fin 8) (c : Fin 262) (x : ℕ) :
    (if l.1 = c.1 / 33 then x * (mkPow33 B).get (c.1 % 33) else 0) =
    evalLimb B (fun r : Fin 33 => if l.1 = c.1 / 33 ∧ r.1 = c.1 % 33 then x else 0) := by
  by_cases hl : l.1 = c.1 / 33
  · simp only [hl, ↓reduceIte, true_and]
    have hr : c.1 % 33 < 33 := Nat.mod_lt _ (by omega)
    have hpow : (mkPow33 B).get (c.1 % 33) = B ^ (c.1 % 33) := pow33_get_eq B ⟨c.1 % 33, hr⟩
    rw [hpow]
    exact (evalLimb_single_val B ⟨c.1 % 33, hr⟩ x).symm
  · simp only [hl, ↓reduceIte, false_and]
    exact (evalLimb_zero B).symm

lemma Acc8.models_addPos {B : ℕ} {a : Acc8} {pos neg : Fin 262 → ℕ}
    (ha : Acc8.Models B a pos neg) (c : Fin 262) (x : ℕ) :
    Acc8.Models B (a.addPos (mkPow33 B) c.1 x) (fun s => pos s + if s = c then x else 0) neg := by
  constructor
  · intro l
    rw [Acc8.posLimb_addPos, ha.1 l, slotOf_add_single, evalLimb_add, evalLimb_cond_single]
  · intro l
    rw [Acc8.negLimb_addPos, ha.2 l]

lemma Acc8.models_addNeg {B : ℕ} {a : Acc8} {pos neg : Fin 262 → ℕ}
    (ha : Acc8.Models B a pos neg) (c : Fin 262) (x : ℕ) :
    Acc8.Models B (a.addNeg (mkPow33 B) c.1 x) pos (fun s => neg s + if s = c then x else 0) := by
  constructor
  · intro l
    rw [Acc8.posLimb_addNeg, ha.1 l]
  · intro l
    rw [Acc8.negLimb_addNeg, ha.2 l, slotOf_add_single, evalLimb_add, evalLimb_cond_single]

private lemma getPos_eq_posLimb_aux (pow : Pow33) (a : Acc8) (ci : ℕ) (k : ℕ)
    (hk : ci / 33 = k) (hlt : k < 8) :
    a.getPos pow ci = (a.posLimb ⟨k, hlt⟩ / pow.get (ci % 33)) % B416 := by
  unfold Acc8.getPos
  dsimp only
  rw [hk]
  interval_cases k <;> simp [Acc8.posLimb]

private lemma getNeg_eq_negLimb_aux (pow : Pow33) (a : Acc8) (ci : ℕ) (k : ℕ)
    (hk : ci / 33 = k) (hlt : k < 8) :
    a.getNeg pow ci = (a.negLimb ⟨k, hlt⟩ / pow.get (ci % 33)) % B416 := by
  unfold Acc8.getNeg
  dsimp only
  rw [hk]
  interval_cases k <;> simp [Acc8.negLimb]

lemma Acc8.getPos_eq_posLimb (pow : Pow33) (a : Acc8) (c : Fin 262) :
    a.getPos pow c.1 = (a.posLimb ⟨c.1 / 33, by omega⟩ / pow.get (c.1 % 33)) % B416 :=
  getPos_eq_posLimb_aux pow a c.1 (c.1 / 33) rfl (by omega)

lemma Acc8.getNeg_eq_negLimb (pow : Pow33) (a : Acc8) (c : Fin 262) :
    a.getNeg pow c.1 = (a.negLimb ⟨c.1 / 33, by omega⟩ / pow.get (c.1 % 33)) % B416 :=
  getNeg_eq_negLimb_aux pow a c.1 (c.1 / 33) rfl (by omega)

/-- **Exact Signed Extraction from `Acc8.Models B416`**:
If `a` models `(pos, neg)` with every slot `< B416`, then `a.getSigned (mkPow33 B416) c.1`
recovers the exact signed integer `(pos c : ℤ) - (neg c : ℤ)`. -/
theorem Acc8.getSigned_eq_of_models {a : Acc8} {pos neg : Fin 262 → ℕ}
    (ha : Acc8.Models B416 a pos neg)
    (hpos : ∀ s : Fin 262, pos s < B416) (hneg : ∀ s : Fin 262, neg s < B416) (c : Fin 262) :
    a.getSigned (mkPow33 B416) c.1 = (pos c : ℤ) - (neg c : ℤ) := by
  have hBpos : 0 < B416 := Nat.pow_pos (by omega)
  let l : Fin 8 := ⟨c.1 / 33, by omega⟩
  let r : Fin 33 := ⟨c.1 % 33, Nat.mod_lt _ (by omega)⟩
  have hslot_pos : ∀ s : Fin 33, slotOf pos l s < B416 := fun s => by
    unfold slotOf; split_ifs with h; exact hpos _; exact hBpos
  have hslot_neg : ∀ s : Fin 33, slotOf neg l s < B416 := fun s => by
    unfold slotOf; split_ifs with h; exact hneg _; exact hBpos
  have hcr : slotOf pos l r = pos c ∧ slotOf neg l r = neg c := by
    have hidx : l.1 * 33 + r.1 = c.1 := by dsimp only [l, r]; omega
    constructor <;> (unfold slotOf; simp [hidx, c.2])
  simp only [Acc8.getSigned, Acc8.getPos_eq_posLimb, Acc8.getNeg_eq_negLimb]
  have hpow : (mkPow33 B416).get (c.1 % 33) = B416 ^ r.1 := pow33_get_eq B416 r
  rw [hpow, ha.1 l, ha.2 l]
  rw [signed_limb_extract_eq B416 (slotOf pos l) (slotOf neg l) hslot_pos hslot_neg r]
  rw [hcr.1, hcr.2]

/-! ### Soundness of Base-`2^48` Packed Multiplication-Table Accumulation -/

/-- Exact mathematical decoding of a base-`P48` packed entry `x` into `Fin 262 → ℕ`
over `fuel` steps (matching `addPackedPos` / `addPackedNeg`). -/
def decodePacked : ℕ → ℕ → Fin 262 → ℕ
  | 0, _, _ => 0
  | fuel + 1, x, s =>
    if x == 0 then 0
    else
      let e := x % P48
      (if s.1 = e % 512 then e / 512 else 0) + decodePacked fuel (x / P48) s

/-- Every unpacked slot index `e % 512` in `x` (over `fuel` steps) is `< 262`. -/
def PackedValid : ℕ → ℕ → Prop
  | 0, _ => True
  | fuel + 1, x =>
    if x == 0 then True
    else (x % P48) % 512 < 262 ∧ PackedValid fuel (x / P48)

theorem addPackedPos_models (B g : ℕ) :
    ∀ (fuel x : ℕ) (acc : Acc8) (pos neg : Fin 262 → ℕ),
      PackedValid fuel x →
      Acc8.Models B acc pos neg →
      Acc8.Models B (addPackedPos (mkPow33 B) g fuel x acc)
        (fun s => pos s + g * decodePacked fuel x s) neg
  | 0, x, acc, pos, neg, _, hacc => by
    simpa [addPackedPos, decodePacked] using hacc
  | fuel + 1, x, acc, pos, neg, hval, hacc => by
    unfold addPackedPos
    by_cases hx : (x == 0) = true
    · simp only [hx, ↓reduceIte]
      have hdec : ∀ s, decodePacked (fuel + 1) x s = 0 := fun s => by simp [decodePacked, hx]
      simpa [hdec] using hacc
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      simp only [PackedValid, hx, Bool.false_eq_true, ↓reduceIte] at hval
      let e := x % P48
      let c : Fin 262 := ⟨e % 512, hval.1⟩
      have hstep : Acc8.Models B (acc.addPos (mkPow33 B) c.1 (g * (e / 512)))
          (fun s => pos s + if s = c then g * (e / 512) else 0) neg :=
        Acc8.models_addPos hacc c (g * (e / 512))
      have ih := addPackedPos_models B g fuel (x / P48)
        (acc.addPos (mkPow33 B) c.1 (g * (e / 512)))
        (fun s => pos s + if s = c then g * (e / 512) else 0) neg hval.2 hstep
      have hfun : (fun s => (pos s + if s = c then g * (e / 512) else 0) +
          g * decodePacked fuel (x / P48) s) =
          (fun s => pos s + g * decodePacked (fuel + 1) x s) := by
        funext s
        simp only [decodePacked, hx, Bool.false_eq_true, ↓reduceIte]
        by_cases hsc : s = c
        · subst hsc; simp only [↓reduceIte, c, e]; ring
        · have hv : s.1 ≠ x % P48 % 512 := fun h => hsc (Fin.ext h)
          simp only [hsc, hv, ↓reduceIte]; ring
      exact hfun ▸ ih

theorem addPackedNeg_models (B g : ℕ) :
    ∀ (fuel x : ℕ) (acc : Acc8) (pos neg : Fin 262 → ℕ),
      PackedValid fuel x →
      Acc8.Models B acc pos neg →
      Acc8.Models B (addPackedNeg (mkPow33 B) g fuel x acc)
        pos (fun s => neg s + g * decodePacked fuel x s)
  | 0, x, acc, pos, neg, _, hacc => by
    simpa [addPackedNeg, decodePacked] using hacc
  | fuel + 1, x, acc, pos, neg, hval, hacc => by
    unfold addPackedNeg
    by_cases hx : (x == 0) = true
    · simp only [hx, ↓reduceIte]
      have hdec : ∀ s, decodePacked (fuel + 1) x s = 0 := fun s => by simp [decodePacked, hx]
      simpa [hdec] using hacc
    · simp only [hx, Bool.false_eq_true, ↓reduceIte]
      simp only [PackedValid, hx, Bool.false_eq_true, ↓reduceIte] at hval
      let e := x % P48
      let c : Fin 262 := ⟨e % 512, hval.1⟩
      have hstep : Acc8.Models B (acc.addNeg (mkPow33 B) c.1 (g * (e / 512)))
          pos (fun s => neg s + if s = c then g * (e / 512) else 0) :=
        Acc8.models_addNeg hacc c (g * (e / 512))
      have ih := addPackedNeg_models B g fuel (x / P48)
        (acc.addNeg (mkPow33 B) c.1 (g * (e / 512)))
        pos (fun s => neg s + if s = c then g * (e / 512) else 0) hval.2 hstep
      have hfun : (fun s => (neg s + if s = c then g * (e / 512) else 0) +
          g * decodePacked fuel (x / P48) s) =
          (fun s => neg s + g * decodePacked (fuel + 1) x s) := by
        funext s
        simp only [decodePacked, hx, Bool.false_eq_true, ↓reduceIte]
        by_cases hsc : s = c
        · subst hsc; simp only [↓reduceIte, c, e]; ring
        · have hv : s.1 ≠ x % P48 % 512 := fun h => hsc (Fin.ext h)
          simp only [hsc, hv, ↓reduceIte]; ring
      exact hfun ▸ ih

/-! ### Exact Signed `evalRow` and `evalChunk` Soundness -/

/-- Exact signed `ℤ` contribution of `evalRow` on slot `s : Fin 262`. -/
def rowSigned (za : ZCol) (isDiag : Bool) : List ZCol → List ℕ → Fin 262 → ℤ
  | zb :: zbs, p :: prest, s =>
    let g0 := dot16 za zb
    let g := if isDiag then g0 else g0 + g0
    g * (decodePacked 130 p s : ℤ) + rowSigned za false zbs prest s
  | _, _, _ => 0

/-- Exact signed `ℤ` contribution of `evalChunk` on slot `s : Fin 262`. -/
def chunkSigned : List ZCol → List (List ℕ) → Fin 262 → ℤ
  | za :: zrest, row :: rrest, s =>
    rowSigned za true (za :: zrest) row s + chunkSigned zrest rrest s
  | _, _, _ => 0

/-- Positive part of an integer as a natural number. -/
def intPos : ℤ → ℕ
  | Int.ofNat n => n
  | Int.negSucc _ => 0

/-- Negative part of an integer as a natural number. -/
def intNeg : ℤ → ℕ
  | Int.ofNat _ => 0
  | Int.negSucc n => n + 1

lemma intPos_sub_intNeg (g : ℤ) : (intPos g : ℤ) - (intNeg g : ℤ) = g := by
  cases g with
  | ofNat n => simp [intPos, intNeg]
  | negSucc n =>
    simp only [intPos, intNeg, Nat.cast_zero, zero_sub]
    rfl

/-- Positive and negative unsigned slot accumulators for `evalRow`. -/
def rowPos (za : ZCol) (isDiag : Bool) : List ZCol → List ℕ → Fin 262 → ℕ
  | zb :: zbs, p :: prest, s =>
    let g := if isDiag then dot16 za zb else dot16 za zb + dot16 za zb
    intPos g * decodePacked 130 p s + rowPos za false zbs prest s
  | _, _, _ => 0

def rowNeg (za : ZCol) (isDiag : Bool) : List ZCol → List ℕ → Fin 262 → ℕ
  | zb :: zbs, p :: prest, s =>
    let g := if isDiag then dot16 za zb else dot16 za zb + dot16 za zb
    intNeg g * decodePacked 130 p s + rowNeg za false zbs prest s
  | _, _, _ => 0

lemma rowPos_sub_rowNeg (za : ZCol) :
    ∀ (isDiag : Bool) (zbs : List ZCol) (ps : List ℕ) (s : Fin 262),
      (rowPos za isDiag zbs ps s : ℤ) - (rowNeg za isDiag zbs ps s : ℤ) =
      rowSigned za isDiag zbs ps s
  | isDiag, zb :: zbs, p :: prest, s => by
    simp only [rowPos, rowNeg, rowSigned, Nat.cast_add, Nat.cast_mul]
    have ih := rowPos_sub_rowNeg za false zbs prest s
    have hg := intPos_sub_intNeg (if isDiag = true then dot16 za zb else dot16 za zb + dot16 za zb)
    nlinarith
  | _, [], _, _ => by simp [rowPos, rowNeg, rowSigned]
  | _, _ :: _, [], _ => by simp [rowPos, rowNeg, rowSigned]

private lemma evalRow_step_models (B : ℕ) (g : ℤ) (p : ℕ) (acc : Acc8) (pos neg : Fin 262 → ℕ)
    (hp : PackedValid 130 p) (hacc : Acc8.Models B acc pos neg) :
    Acc8.Models B
      (match g with
       | Int.ofNat 0 => acc
       | Int.ofNat n => addPackedPos (mkPow33 B) n 130 p acc
       | Int.negSucc n => addPackedNeg (mkPow33 B) (n + 1) 130 p acc)
      (fun s => pos s + intPos g * decodePacked 130 p s)
      (fun s => neg s + intNeg g * decodePacked 130 p s) := by
  cases g with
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

theorem evalRow_models (B : ℕ) (za : ZCol) :
    ∀ (isDiag : Bool) (zbs : List ZCol) (ps : List ℕ) (acc : Acc8) (pos neg : Fin 262 → ℕ),
      (∀ p ∈ ps, PackedValid 130 p) →
      Acc8.Models B acc pos neg →
      Acc8.Models B (evalRow (mkPow33 B) za isDiag zbs ps acc)
        (fun s => pos s + rowPos za isDiag zbs ps s)
        (fun s => neg s + rowNeg za isDiag zbs ps s)
  | isDiag, zb :: zbs, p :: prest, acc, pos, neg, hval, hacc => by
    have hp : PackedValid 130 p := hval p (by simp)
    have hprest : ∀ q ∈ prest, PackedValid 130 q := fun q hq => hval q (by simp [hq])
    unfold evalRow
    dsimp only
    have hstep := evalRow_step_models B
      (if isDiag = true then dot16 za zb else dot16 za zb + dot16 za zb) p acc pos neg hp hacc
    have ih := evalRow_models B za false zbs prest _ _ _ hprest hstep
    have hp_eq : (fun s => (pos s + intPos (if isDiag = true then dot16 za zb else dot16 za zb + dot16 za zb) *
        decodePacked 130 p s) + rowPos za false zbs prest s) =
        (fun s => pos s + rowPos za isDiag (zb :: zbs) (p :: prest) s) := by
      funext s; exact Nat.add_assoc _ _ _
    have hn_eq : (fun s => (neg s + intNeg (if isDiag = true then dot16 za zb else dot16 za zb + dot16 za zb) *
        decodePacked 130 p s) + rowNeg za false zbs prest s) =
        (fun s => neg s + rowNeg za isDiag (zb :: zbs) (p :: prest) s) := by
      funext s; exact Nat.add_assoc _ _ _
    rw [← hp_eq, ← hn_eq]
    exact ih
  | _, [], _, acc, pos, neg, _, hacc => by
    simpa [evalRow, rowPos, rowNeg] using hacc
  | _, _ :: _, [], acc, pos, neg, _, hacc => by
    simpa [evalRow, rowPos, rowNeg] using hacc

/-- Positive and negative unsigned slot accumulators for `evalChunk`. -/
def chunkPos : List ZCol → List (List ℕ) → Fin 262 → ℕ
  | za :: zrest, row :: rrest, s =>
    rowPos za true (za :: zrest) row s + chunkPos zrest rrest s
  | _, _, _ => 0

def chunkNeg : List ZCol → List (List ℕ) → Fin 262 → ℕ
  | za :: zrest, row :: rrest, s =>
    rowNeg za true (za :: zrest) row s + chunkNeg zrest rrest s
  | _, _, _ => 0

lemma chunkPos_sub_chunkNeg :
    ∀ (zs : List ZCol) (rows : List (List ℕ)) (s : Fin 262),
      (chunkPos zs rows s : ℤ) - (chunkNeg zs rows s : ℤ) = chunkSigned zs rows s
  | za :: zrest, row :: rrest, s => by
    simp only [chunkPos, chunkNeg, chunkSigned, Nat.cast_add]
    have h1 := rowPos_sub_rowNeg za true (za :: zrest) row s
    have h2 := chunkPos_sub_chunkNeg zrest rrest s
    linarith
  | [], _, _ => by simp [chunkPos, chunkNeg, chunkSigned]
  | _ :: _, [], _ => by simp [chunkPos, chunkNeg, chunkSigned]

theorem evalChunk_models (B : ℕ) :
    ∀ (zs : List ZCol) (rows : List (List ℕ)) (acc : Acc8) (pos neg : Fin 262 → ℕ),
      (∀ row ∈ rows, ∀ p ∈ row, PackedValid 130 p) →
      Acc8.Models B acc pos neg →
      Acc8.Models B (evalChunk (mkPow33 B) zs rows acc)
        (fun s => pos s + chunkPos zs rows s)
        (fun s => neg s + chunkNeg zs rows s)
  | za :: zrest, row :: rrest, acc, pos, neg, hval, hacc => by
    have hrow : ∀ p ∈ row, PackedValid 130 p := hval row (by simp)
    have hrrest : ∀ r ∈ rrest, ∀ p ∈ r, PackedValid 130 p := fun r hr => hval r (by simp [hr])
    unfold evalChunk
    dsimp only
    have hrowAcc := evalRow_models B za true (za :: zrest) row Acc8.zero
      (fun _ => 0) (fun _ => 0) hrow (Acc8.models_zero B)
    have hadd := Acc8.models_add hacc hrowAcc
    have ih := evalChunk_models B zrest rrest
      (acc.add (evalRow (mkPow33 B) za true (za :: zrest) row Acc8.zero))
      (fun s => pos s + (0 + rowPos za true (za :: zrest) row s))
      (fun s => neg s + (0 + rowNeg za true (za :: zrest) row s))
      hrrest hadd
    have hp_eq : (fun s => (pos s + (0 + rowPos za true (za :: zrest) row s)) +
        chunkPos zrest rrest s) =
        (fun s => pos s + chunkPos (za :: zrest) (row :: rrest) s) := by
      funext s; simp only [chunkPos, zero_add]; exact Nat.add_assoc _ _ _
    have hn_eq : (fun s => (neg s + (0 + rowNeg za true (za :: zrest) row s)) +
        chunkNeg zrest rrest s) =
        (fun s => neg s + chunkNeg (za :: zrest) (row :: rrest) s) := by
      funext s; simp only [chunkNeg, zero_add]; exact Nat.add_assoc _ _ _
    rw [← hp_eq, ← hn_eq]
    exact ih
  | [], _, acc, pos, neg, _, hacc => by
    simpa [evalChunk, chunkPos, chunkNeg] using hacc
  | _ :: _, [], acc, pos, neg, _, hacc => by
    simpa [evalChunk, chunkPos, chunkNeg] using hacc

/-! ### Soundness of `checkTotal` Boolean Verification -/

/-- Generic total-check function matching `checkTotal_QPT` / `checkTotal_JP` / `checkTotal_JM`. -/
def checkTotalAcc (acc : Acc8) (pow : Pow33) : ℕ → List ℤ → Bool
  | _, [] => true
  | c, t :: rest =>
    let u := acc.getSigned pow c + acc.getSigned pow (adj8Nat c)
    (u == t) && checkTotalAcc acc pow (c + 1) rest

theorem checkTotalAcc_sound (acc : Acc8) (pow : Pow33) :
    ∀ (c : ℕ) (ts : List ℤ),
      checkTotalAcc acc pow c ts = true →
      ∀ (i : ℕ) (hi : i < ts.length),
        acc.getSigned pow (c + i) + acc.getSigned pow (adj8Nat (c + i)) = ts[i]
  | _, [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c, t :: rest, hok, i, hi => by
    simp only [checkTotalAcc, Bool.and_eq_true, beq_iff_eq] at hok
    cases i with
    | zero => simpa using hok.1
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have ih := checkTotalAcc_sound acc pow (c + 1) rest hok.2 j hj
      have hidx : c + 1 + j = c + (j + 1) := by omega
      simpa [hidx] using ih

end Entanglement.LowDimK8
