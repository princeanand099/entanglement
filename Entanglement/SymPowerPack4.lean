/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerChannel

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace SymPower

/-- Sum of `List (Fin N × ℤ)` against basis matrices `T`. -/
def intLinComb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (v : List (Fin N × ℤ)) : Matrix ι ι ℂ :=
  v.foldr (fun (a, na) acc => ((na : ℤ) : ℂ) • T a + acc) 0

/-- Forces WHNF evaluation of a `Nat` to a canonical GMP literal before passing it to `f`,
preventing call-by-name re-evaluation inside Lean 4's kernel. -/
def forceNat {α : Type*} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (Nat.add k 1)

lemma forceNat_eq {α : Type*} (n : ℕ) (f : ℕ → α) : forceNat n f = f n := by
  cases n <;> rfl

lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl

/-! ### 2. Base-`2^1152` 4-Bucket Packed GMP `Nat` (`Pack4`) SOS Positivity Engine -/

/-- Packing base `B = 2^1152` (~1.37e346, 18 64-bit GMP limbs per slot), giving 60+ decimal
digits of headroom above all `k = 2` and `k = 3` SOS certificate sums. -/
def packBase : ℕ := Nat.pow (Nat.pow 2 192) 6

lemma packBase_pos : 0 < packBase := by
  unfold packBase
  exact Nat.pow_pos (Nat.pow_pos (by omega))

/-- Precomputed powers `B^0, B^1, ..., B^23` computed once per SOS check. -/
structure Pow24 where
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  b3 : ℕ
  b4 : ℕ
  b5 : ℕ
  b6 : ℕ
  b7 : ℕ
  b8 : ℕ
  b9 : ℕ
  b10 : ℕ
  b11 : ℕ
  b12 : ℕ
  b13 : ℕ
  b14 : ℕ
  b15 : ℕ
  b16 : ℕ
  b17 : ℕ
  b18 : ℕ
  b19 : ℕ
  b20 : ℕ
  b21 : ℕ
  b22 : ℕ
  b23 : ℕ

def mkPow24 (B : ℕ) : Pow24 :=
  forceNat 1 fun p0 =>
  forceNat B fun p1 =>
  forceNat (Nat.mul p1 B) fun p2 =>
  forceNat (Nat.mul p2 B) fun p3 =>
  forceNat (Nat.mul p3 B) fun p4 =>
  forceNat (Nat.mul p4 B) fun p5 =>
  forceNat (Nat.mul p5 B) fun p6 =>
  forceNat (Nat.mul p6 B) fun p7 =>
  forceNat (Nat.mul p7 B) fun p8 =>
  forceNat (Nat.mul p8 B) fun p9 =>
  forceNat (Nat.mul p9 B) fun p10 =>
  forceNat (Nat.mul p10 B) fun p11 =>
  forceNat (Nat.mul p11 B) fun p12 =>
  forceNat (Nat.mul p12 B) fun p13 =>
  forceNat (Nat.mul p13 B) fun p14 =>
  forceNat (Nat.mul p14 B) fun p15 =>
  forceNat (Nat.mul p15 B) fun p16 =>
  forceNat (Nat.mul p16 B) fun p17 =>
  forceNat (Nat.mul p17 B) fun p18 =>
  forceNat (Nat.mul p18 B) fun p19 =>
  forceNat (Nat.mul p19 B) fun p20 =>
  forceNat (Nat.mul p20 B) fun p21 =>
  forceNat (Nat.mul p21 B) fun p22 =>
  forceNat (Nat.mul p22 B) fun p23 =>
    ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11,
     p12, p13, p14, p15, p16, p17, p18, p19, p20, p21, p22, p23⟩

/-- O(log 24) binary-tree lookup of `B^r` for `r < 24` with zero `ite`. -/
def Pow24.get (pow : Pow24) (r : ℕ) : ℕ :=
  match Nat.ble 12 r with
  | false =>
    match Nat.ble 6 r with
    | false =>
      match Nat.ble 3 r with
      | false =>
        match Nat.ble 1 r with
        | false => pow.b0
        | true => match Nat.ble 2 r with | false => pow.b1 | true => pow.b2
      | true =>
        match Nat.ble 4 r with
        | false => pow.b3
        | true => match Nat.ble 5 r with | false => pow.b4 | true => pow.b5
    | true =>
      match Nat.ble 9 r with
      | false =>
        match Nat.ble 7 r with
        | false => pow.b6
        | true => match Nat.ble 8 r with | false => pow.b7 | true => pow.b8
      | true =>
        match Nat.ble 10 r with
        | false => pow.b9
        | true => match Nat.ble 11 r with | false => pow.b10 | true => pow.b11
  | true =>
    match Nat.ble 18 r with
    | false =>
      match Nat.ble 15 r with
      | false =>
        match Nat.ble 13 r with
        | false => pow.b12
        | true => match Nat.ble 14 r with | false => pow.b13 | true => pow.b14
      | true =>
        match Nat.ble 16 r with
        | false => pow.b15
        | true => match Nat.ble 17 r with | false => pow.b16 | true => pow.b17
    | true =>
      match Nat.ble 21 r with
      | false =>
        match Nat.ble 19 r with
        | false => pow.b18
        | true => match Nat.ble 20 r with | false => pow.b19 | true => pow.b20
      | true =>
        match Nat.ble 22 r with
        | false => pow.b21
        | true => match Nat.ble 23 r with | false => pow.b22 | true => pow.b23

def forcePow24 {α : Type*} (p : Pow24) (f : Pow24 → α) : α :=
  match p with
  | ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
     b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23⟩ =>
    f ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11,
       b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23⟩

lemma forcePow24_eq {α : Type*} (p : Pow24) (f : Pow24 → α) : forcePow24 p f = f p := by
  cases p; rfl

lemma Pow24.get_mkPow24 (B r : ℕ) (hr : r < 24) :
    (mkPow24 B).get r = B ^ r := by
  interval_cases r <;> (simp only [mkPow24, Pow24.get, forceNat_eq, nat_mul_eq]; ring)

/-- Exact base-`B` digit extraction lemma. -/
lemma poly_extract {B : ℕ} (hB : 0 < B) :
    ∀ (m : ℕ) (f : Fin m → ℕ),
      (∀ i : Fin m, f i < B) →
      ∀ (k : Fin m),
        ((∑ i : Fin m, f i * B ^ i.1) / B ^ k.1) % B = f k := by
  intro m
  induction m with
  | zero => intro f _ k; exact Fin.elim0 k
  | succ m ih =>
    intro f hf k
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.pow_zero, mul_one, Fin.val_succ, Nat.pow_succ']
    have hmul_sum :
        ∑ j : Fin m, f j.succ * (B * B ^ j.1) = B * ∑ j : Fin m, f j.succ * B ^ j.1 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul_sum]
    cases k using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0)]
    | succ j =>
      simp only [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hf 0), zero_add]
      exact ih (fun x => f x.succ) (fun x => hf x.succ) j

/-- 4-bucket base-`B` packed GMP `Nat` accumulator covering up to `96` coordinates (`4 × 24`),
with separate positive/negative lanes and scalar overflow-bound trackers `totP`, `totN`. -/
structure Pack4 where
  p0 : ℕ
  p1 : ℕ
  p2 : ℕ
  p3 : ℕ
  n0 : ℕ
  n1 : ℕ
  n2 : ℕ
  n3 : ℕ
  totP : ℕ
  totN : ℕ

def forcePack4 {α : Type*} (pk : Pack4) (f : Pack4 → α) : α :=
  match pk with
  | ⟨p0, p1, p2, p3, n0, n1, n2, n3, tp, tn⟩ =>
    f ⟨p0, p1, p2, p3, n0, n1, n2, n3, tp, tn⟩

lemma forcePack4_eq {α : Type*} (pk : Pack4) (f : Pack4 → α) : forcePack4 pk f = f pk := by
  cases pk; rfl

def Pack4.zero : Pack4 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def Pack4.Represents (B : ℕ) (pk : Pack4) (fP fN : Fin 96 → ℕ) : Prop :=
  pk.p0 = ∑ i : Fin 24, fP ⟨i.1, by omega⟩ * B ^ i.1 ∧
  pk.p1 = ∑ i : Fin 24, fP ⟨i.1 + 24, by omega⟩ * B ^ i.1 ∧
  pk.p2 = ∑ i : Fin 24, fP ⟨i.1 + 48, by omega⟩ * B ^ i.1 ∧
  pk.p3 = ∑ i : Fin 24, fP ⟨i.1 + 72, by omega⟩ * B ^ i.1 ∧
  pk.n0 = ∑ i : Fin 24, fN ⟨i.1, by omega⟩ * B ^ i.1 ∧
  pk.n1 = ∑ i : Fin 24, fN ⟨i.1 + 24, by omega⟩ * B ^ i.1 ∧
  pk.n2 = ∑ i : Fin 24, fN ⟨i.1 + 48, by omega⟩ * B ^ i.1 ∧
  pk.n3 = ∑ i : Fin 24, fN ⟨i.1 + 72, by omega⟩ * B ^ i.1 ∧
  (∀ i : Fin 96, fP i ≤ pk.totP) ∧
  (∀ i : Fin 96, fN i ≤ pk.totN)

lemma Pack4.zero_represents (B : ℕ) :
    Pack4.zero.Represents B (fun _ => 0) (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Pack4.zero]

def Pack4.addPos (pk : Pack4) (pow : Pow24) (ci x : ℕ) : Pack4 :=
  match pk with
  | ⟨p0, p1, p2, p3, n0, n1, n2, n3, tp, tn⟩ =>
    forceNat (Nat.add tp x) fun tp' =>
    match Nat.ble 48 ci with
    | false =>
      match Nat.ble 24 ci with
      | false =>
        forceNat (Nat.add p0 (Nat.mul x (pow.get ci))) fun p0' =>
          ⟨p0', p1, p2, p3, n0, n1, n2, n3, tp', tn⟩
      | true =>
        forceNat (Nat.add p1 (Nat.mul x (pow.get (Nat.sub ci 24)))) fun p1' =>
          ⟨p0, p1', p2, p3, n0, n1, n2, n3, tp', tn⟩
    | true =>
      match Nat.ble 72 ci with
      | false =>
        forceNat (Nat.add p2 (Nat.mul x (pow.get (Nat.sub ci 48)))) fun p2' =>
          ⟨p0, p1, p2', p3, n0, n1, n2, n3, tp', tn⟩
      | true =>
        forceNat (Nat.add p3 (Nat.mul x (pow.get (Nat.sub ci 72)))) fun p3' =>
          ⟨p0, p1, p2, p3', n0, n1, n2, n3, tp', tn⟩

def Pack4.addNeg (pk : Pack4) (pow : Pow24) (ci x : ℕ) : Pack4 :=
  match pk with
  | ⟨p0, p1, p2, p3, n0, n1, n2, n3, tp, tn⟩ =>
    forceNat (Nat.add tn x) fun tn' =>
    match Nat.ble 48 ci with
    | false =>
      match Nat.ble 24 ci with
      | false =>
        forceNat (Nat.add n0 (Nat.mul x (pow.get ci))) fun n0' =>
          ⟨p0, p1, p2, p3, n0', n1, n2, n3, tp, tn'⟩
      | true =>
        forceNat (Nat.add n1 (Nat.mul x (pow.get (Nat.sub ci 24)))) fun n1' =>
          ⟨p0, p1, p2, p3, n0, n1', n2, n3, tp, tn'⟩
    | true =>
      match Nat.ble 72 ci with
      | false =>
        forceNat (Nat.add n2 (Nat.mul x (pow.get (Nat.sub ci 48)))) fun n2' =>
          ⟨p0, p1, p2, p3, n0, n1, n2', n3, tp, tn'⟩
      | true =>
        forceNat (Nat.add n3 (Nat.mul x (pow.get (Nat.sub ci 72)))) fun n3' =>
          ⟨p0, p1, p2, p3, n0, n1, n2, n3', tp, tn'⟩

lemma sum_add_ite_pow (B m offset ci x : ℕ) (hoff : offset + m ≤ 96)
    (f : Fin 96 → ℕ) :
    (∑ i : Fin m, (f ⟨i.1 + offset, by omega⟩ + if i.1 + offset = ci then x else 0) * B ^ i.1) =
    (∑ i : Fin m, f ⟨i.1 + offset, by omega⟩ * B ^ i.1) +
      (if offset ≤ ci ∧ ci < offset + m then x * B ^ (ci - offset) else 0) := by
  have h1 : ∀ i : Fin m,
      (f ⟨i.1 + offset, by omega⟩ + if i.1 + offset = ci then x else 0) * B ^ i.1 =
      f ⟨i.1 + offset, by omega⟩ * B ^ i.1 + (if i.1 + offset = ci then x * B ^ i.1 else 0) := by
    intro i; split_ifs <;> ring
  simp_rw [h1, Finset.sum_add_distrib]
  congr 1
  by_cases hr : offset ≤ ci ∧ ci < offset + m
  · rw [if_pos hr]
    rw [Finset.sum_eq_single ⟨ci - offset, by omega⟩]
    · have heq : (ci - offset) + offset = ci := by omega
      simp [heq]
    · intro j _ hj
      have hne : j.1 + offset ≠ ci := by
        intro h; apply hj; ext; dsimp only; omega
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · rw [if_neg hr]
    apply Finset.sum_eq_zero
    intro j _
    have hne : j.1 + offset ≠ ci := by omega
    simp [hne]

lemma Pack4.addPos_represents (B : ℕ) (pk : Pack4) (fP fN : Fin 96 → ℕ)
    (hrep : pk.Represents B fP fN) (ci x : ℕ) (hci : ci < 96) :
    (pk.addPos (mkPow24 B) ci x).Represents B
      (fun i => fP i + if i.1 = ci then x else 0) fN := by
  rcases hrep with ⟨hp0, hp1, hp2, hp3, hn0, hn1, hn2, hn3, htp, htn⟩
  have htot : ∀ i : Fin 96, fP i + (if i.1 = ci then x else 0) ≤ pk.totP + x := by
    intro i; have := htp i; split_ifs <;> omega
  have hs0 : ∑ i : Fin 24, (fP ⟨i.1, by omega⟩ + if i.1 = ci then x else 0) * B ^ i.1 =
      pk.p0 + if ci < 24 then x * B ^ ci else 0 := by
    have h := sum_add_ite_pow B 24 0 ci x (by omega) fP
    simpa [hp0] using h
  have hs1 : ∑ i : Fin 24, (fP ⟨i.1 + 24, by omega⟩ + if i.1 + 24 = ci then x else 0) * B ^ i.1 =
      pk.p1 + if 24 ≤ ci ∧ ci < 48 then x * B ^ (ci - 24) else 0 := by
    have h := sum_add_ite_pow B 24 24 ci x (by omega) fP
    simpa [hp1] using h
  have hs2 : ∑ i : Fin 24, (fP ⟨i.1 + 48, by omega⟩ + if i.1 + 48 = ci then x else 0) * B ^ i.1 =
      pk.p2 + if 48 ≤ ci ∧ ci < 72 then x * B ^ (ci - 48) else 0 := by
    have h := sum_add_ite_pow B 24 48 ci x (by omega) fP
    simpa [hp2] using h
  have hs3 : ∑ i : Fin 24, (fP ⟨i.1 + 72, by omega⟩ + if i.1 + 72 = ci then x else 0) * B ^ i.1 =
      pk.p3 + if 72 ≤ ci ∧ ci < 96 then x * B ^ (ci - 72) else 0 := by
    have h := sum_add_ite_pow B 24 72 ci x (by omega) fP
    simpa [hp3] using h
  rcases pk with ⟨p0, p1, p2, p3, n0, n1, n2, n3, tp, tn⟩
  dsimp only at *
  unfold Pack4.addPos
  simp only [forceNat_eq]
  cases h48 : Nat.ble 48 ci with
  | false =>
    have hlt48 : ci < 48 := by
      have : ¬ 48 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h48; exact Bool.noConfusion h48
      omega
    cases h24 : Nat.ble 24 ci with
    | false =>
      have hlt24 : ci < 24 := by
        have : ¬ 24 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h24; exact Bool.noConfusion h24
        omega
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, hn0, hn1, hn2, hn3, htot, htn⟩
      · simp only [nat_add_eq, nat_mul_eq, Pow24.get_mkPow24 B ci hlt24, hs0, hlt24, ↓reduceIte]
      · simp only [hs1, show ¬ (24 ≤ ci ∧ ci < 48) by omega, ↓reduceIte, add_zero]
      · simp only [hs2, show ¬ (48 ≤ ci ∧ ci < 72) by omega, ↓reduceIte, add_zero]
      · simp only [hs3, show ¬ (72 ≤ ci ∧ ci < 96) by omega, ↓reduceIte, add_zero]
    | true =>
      have hge24 : 24 ≤ ci := Nat.ble_eq.mp h24
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, hn0, hn1, hn2, hn3, htot, htn⟩
      · simp only [hs0, show ¬ ci < 24 by omega, ↓reduceIte, add_zero]
      · simp only [nat_add_eq, nat_mul_eq, nat_sub_eq,
          Pow24.get_mkPow24 B (ci - 24) (by omega), hs1, show 24 ≤ ci ∧ ci < 48 by omega, and_self, ↓reduceIte]
      · simp only [hs2, show ¬ (48 ≤ ci ∧ ci < 72) by omega, ↓reduceIte, add_zero]
      · simp only [hs3, show ¬ (72 ≤ ci ∧ ci < 96) by omega, ↓reduceIte, add_zero]
  | true =>
    have hge48 : 48 ≤ ci := Nat.ble_eq.mp h48
    cases h72 : Nat.ble 72 ci with
    | false =>
      have hlt72 : ci < 72 := by
        have : ¬ 72 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h72; exact Bool.noConfusion h72
        omega
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, hn0, hn1, hn2, hn3, htot, htn⟩
      · simp only [hs0, show ¬ ci < 24 by omega, ↓reduceIte, add_zero]
      · simp only [hs1, show ¬ (24 ≤ ci ∧ ci < 48) by omega, ↓reduceIte, add_zero]
      · simp only [nat_add_eq, nat_mul_eq, nat_sub_eq,
          Pow24.get_mkPow24 B (ci - 48) (by omega), hs2, show 48 ≤ ci ∧ ci < 72 by omega, and_self, ↓reduceIte]
      · simp only [hs3, show ¬ (72 ≤ ci ∧ ci < 96) by omega, ↓reduceIte, add_zero]
    | true =>
      have hge72 : 72 ≤ ci := Nat.ble_eq.mp h72
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, hn0, hn1, hn2, hn3, htot, htn⟩
      · simp only [hs0, show ¬ ci < 24 by omega, ↓reduceIte, add_zero]
      · simp only [hs1, show ¬ (24 ≤ ci ∧ ci < 48) by omega, ↓reduceIte, add_zero]
      · simp only [hs2, show ¬ (48 ≤ ci ∧ ci < 72) by omega, ↓reduceIte, add_zero]
      · simp only [nat_add_eq, nat_mul_eq, nat_sub_eq,
          Pow24.get_mkPow24 B (ci - 72) (by omega), hs3, show 72 ≤ ci ∧ ci < 96 by omega, and_self, ↓reduceIte]

lemma Pack4.addNeg_represents (B : ℕ) (pk : Pack4) (fP fN : Fin 96 → ℕ)
    (hrep : pk.Represents B fP fN) (ci x : ℕ) (hci : ci < 96) :
    (pk.addNeg (mkPow24 B) ci x).Represents B
      fP (fun i => fN i + if i.1 = ci then x else 0) := by
  rcases hrep with ⟨hp0, hp1, hp2, hp3, hn0, hn1, hn2, hn3, htp, htn⟩
  have htot : ∀ i : Fin 96, fN i + (if i.1 = ci then x else 0) ≤ pk.totN + x := by
    intro i; have := htn i; split_ifs <;> omega
  have hs0 : ∑ i : Fin 24, (fN ⟨i.1, by omega⟩ + if i.1 = ci then x else 0) * B ^ i.1 =
      pk.n0 + if ci < 24 then x * B ^ ci else 0 := by
    have h := sum_add_ite_pow B 24 0 ci x (by omega) fN
    simpa [hn0] using h
  have hs1 : ∑ i : Fin 24, (fN ⟨i.1 + 24, by omega⟩ + if i.1 + 24 = ci then x else 0) * B ^ i.1 =
      pk.n1 + if 24 ≤ ci ∧ ci < 48 then x * B ^ (ci - 24) else 0 := by
    have h := sum_add_ite_pow B 24 24 ci x (by omega) fN
    simpa [hn1] using h
  have hs2 : ∑ i : Fin 24, (fN ⟨i.1 + 48, by omega⟩ + if i.1 + 48 = ci then x else 0) * B ^ i.1 =
      pk.n2 + if 48 ≤ ci ∧ ci < 72 then x * B ^ (ci - 48) else 0 := by
    have h := sum_add_ite_pow B 24 48 ci x (by omega) fN
    simpa [hn2] using h
  have hs3 : ∑ i : Fin 24, (fN ⟨i.1 + 72, by omega⟩ + if i.1 + 72 = ci then x else 0) * B ^ i.1 =
      pk.n3 + if 72 ≤ ci ∧ ci < 96 then x * B ^ (ci - 72) else 0 := by
    have h := sum_add_ite_pow B 24 72 ci x (by omega) fN
    simpa [hn3] using h
  rcases pk with ⟨p0, p1, p2, p3, n0, n1, n2, n3, tp, tn⟩
  dsimp only at *
  unfold Pack4.addNeg
  simp only [forceNat_eq]
  cases h48 : Nat.ble 48 ci with
  | false =>
    have hlt48 : ci < 48 := by
      have : ¬ 48 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h48; exact Bool.noConfusion h48
      omega
    cases h24 : Nat.ble 24 ci with
    | false =>
      have hlt24 : ci < 24 := by
        have : ¬ 24 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h24; exact Bool.noConfusion h24
        omega
      dsimp only
      refine ⟨hp0, hp1, hp2, hp3, ?_, ?_, ?_, ?_, htp, htot⟩
      · simp only [nat_add_eq, nat_mul_eq, Pow24.get_mkPow24 B ci hlt24, hs0, hlt24, ↓reduceIte]
      · simp only [hs1, show ¬ (24 ≤ ci ∧ ci < 48) by omega, ↓reduceIte, add_zero]
      · simp only [hs2, show ¬ (48 ≤ ci ∧ ci < 72) by omega, ↓reduceIte, add_zero]
      · simp only [hs3, show ¬ (72 ≤ ci ∧ ci < 96) by omega, ↓reduceIte, add_zero]
    | true =>
      have hge24 : 24 ≤ ci := Nat.ble_eq.mp h24
      dsimp only
      refine ⟨hp0, hp1, hp2, hp3, ?_, ?_, ?_, ?_, htp, htot⟩
      · simp only [hs0, show ¬ ci < 24 by omega, ↓reduceIte, add_zero]
      · simp only [nat_add_eq, nat_mul_eq, nat_sub_eq,
          Pow24.get_mkPow24 B (ci - 24) (by omega), hs1, show 24 ≤ ci ∧ ci < 48 by omega, and_self, ↓reduceIte]
      · simp only [hs2, show ¬ (48 ≤ ci ∧ ci < 72) by omega, ↓reduceIte, add_zero]
      · simp only [hs3, show ¬ (72 ≤ ci ∧ ci < 96) by omega, ↓reduceIte, add_zero]
  | true =>
    have hge48 : 48 ≤ ci := Nat.ble_eq.mp h48
    cases h72 : Nat.ble 72 ci with
    | false =>
      have hlt72 : ci < 72 := by
        have : ¬ 72 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h72; exact Bool.noConfusion h72
        omega
      dsimp only
      refine ⟨hp0, hp1, hp2, hp3, ?_, ?_, ?_, ?_, htp, htot⟩
      · simp only [hs0, show ¬ ci < 24 by omega, ↓reduceIte, add_zero]
      · simp only [hs1, show ¬ (24 ≤ ci ∧ ci < 48) by omega, ↓reduceIte, add_zero]
      · simp only [nat_add_eq, nat_mul_eq, nat_sub_eq,
          Pow24.get_mkPow24 B (ci - 48) (by omega), hs2, show 48 ≤ ci ∧ ci < 72 by omega, and_self, ↓reduceIte]
      · simp only [hs3, show ¬ (72 ≤ ci ∧ ci < 96) by omega, ↓reduceIte, add_zero]
    | true =>
      have hge72 : 72 ≤ ci := Nat.ble_eq.mp h72
      dsimp only
      refine ⟨hp0, hp1, hp2, hp3, ?_, ?_, ?_, ?_, htp, htot⟩
      · simp only [hs0, show ¬ ci < 24 by omega, ↓reduceIte, add_zero]
      · simp only [hs1, show ¬ (24 ≤ ci ∧ ci < 48) by omega, ↓reduceIte, add_zero]
      · simp only [hs2, show ¬ (48 ≤ ci ∧ ci < 72) by omega, ↓reduceIte, add_zero]
      · simp only [nat_add_eq, nat_mul_eq, nat_sub_eq,
          Pow24.get_mkPow24 B (ci - 72) (by omega), hs3, show 72 ≤ ci ∧ ci < 96 by omega, and_self, ↓reduceIte]

/-- Adds `s * row` into `acc`, skipping zero buckets so nonnegative `mulTable` rows
touch only the active positive buckets. -/
def addMulNat (a b s : ℕ) : ℕ :=
  match Nat.beq b 0 with
  | true => a
  | false => Nat.add a (Nat.mul s b)

lemma addMulNat_eq (a b s : ℕ) : addMulNat a b s = a + s * b := by
  unfold addMulNat
  cases hb : Nat.beq b 0 with
  | true => have h0 := Nat.beq_eq.mp hb; simp [h0]
  | false => rfl

def Pack4.addScaledPos (acc row : Pack4) (s : ℕ) : Pack4 :=
  match acc, row with
  | ⟨ap0, ap1, ap2, ap3, an0, an1, an2, an3, atp, atn⟩,
    ⟨rp0, rp1, rp2, rp3, rn0, rn1, rn2, rn3, rtp, rtn⟩ =>
    forceNat (addMulNat ap0 rp0 s) fun p0' =>
    forceNat (addMulNat ap1 rp1 s) fun p1' =>
    forceNat (addMulNat ap2 rp2 s) fun p2' =>
    forceNat (addMulNat ap3 rp3 s) fun p3' =>
    forceNat (addMulNat an0 rn0 s) fun n0' =>
    forceNat (addMulNat an1 rn1 s) fun n1' =>
    forceNat (addMulNat an2 rn2 s) fun n2' =>
    forceNat (addMulNat an3 rn3 s) fun n3' =>
    forceNat (addMulNat atp rtp s) fun tp' =>
    forceNat (addMulNat atn rtn s) fun tn' =>
      ⟨p0', p1', p2', p3', n0', n1', n2', n3', tp', tn'⟩

def Pack4.addScaledNeg (acc row : Pack4) (s : ℕ) : Pack4 :=
  match acc, row with
  | ⟨ap0, ap1, ap2, ap3, an0, an1, an2, an3, atp, atn⟩,
    ⟨rp0, rp1, rp2, rp3, rn0, rn1, rn2, rn3, rtp, rtn⟩ =>
    forceNat (addMulNat ap0 rn0 s) fun p0' =>
    forceNat (addMulNat ap1 rn1 s) fun p1' =>
    forceNat (addMulNat ap2 rn2 s) fun p2' =>
    forceNat (addMulNat ap3 rn3 s) fun p3' =>
    forceNat (addMulNat an0 rp0 s) fun n0' =>
    forceNat (addMulNat an1 rp1 s) fun n1' =>
    forceNat (addMulNat an2 rp2 s) fun n2' =>
    forceNat (addMulNat an3 rp3 s) fun n3' =>
    forceNat (addMulNat atp rtn s) fun tp' =>
    forceNat (addMulNat atn rtp s) fun tn' =>
      ⟨p0', p1', p2', p3', n0', n1', n2', n3', tp', tn'⟩

def Pack4.add (a b : Pack4) : Pack4 :=
  match a, b with
  | ⟨ap0, ap1, ap2, ap3, an0, an1, an2, an3, atp, atn⟩,
    ⟨bp0, bp1, bp2, bp3, bn0, bn1, bn2, bn3, btp, btn⟩ =>
    forceNat (Nat.add ap0 bp0) fun p0' =>
    forceNat (Nat.add ap1 bp1) fun p1' =>
    forceNat (Nat.add ap2 bp2) fun p2' =>
    forceNat (Nat.add ap3 bp3) fun p3' =>
    forceNat (Nat.add an0 bn0) fun n0' =>
    forceNat (Nat.add an1 bn1) fun n1' =>
    forceNat (Nat.add an2 bn2) fun n2' =>
    forceNat (Nat.add an3 bn3) fun n3' =>
    forceNat (Nat.add atp btp) fun tp' =>
    forceNat (Nat.add atn btn) fun tn' =>
      ⟨p0', p1', p2', p3', n0', n1', n2', n3', tp', tn'⟩

lemma sum_add_scaled_pow (B s : ℕ) (f g : Fin 24 → ℕ) :
    (∑ i : Fin 24, f i * B ^ i.1) + s * (∑ i : Fin 24, g i * B ^ i.1) =
    ∑ i : Fin 24, (f i + s * g i) * B ^ i.1 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma Pack4.addScaledPos_represents (B : ℕ) (acc row : Pack4)
    (fP fN gP gN : Fin 96 → ℕ) (s : ℕ)
    (hacc : acc.Represents B fP fN) (hrow : row.Represents B gP gN) :
    (acc.addScaledPos row s).Represents B
      (fun i => fP i + s * gP i) (fun i => fN i + s * gN i) := by
  rcases acc with ⟨ap0', ap1', ap2', ap3', an0', an1', an2', an3', atp', atn'⟩
  rcases row with ⟨rp0', rp1', rp2', rp3', rn0', rn1', rn2', rn3', rtp', rtn'⟩
  rcases hacc with ⟨ap0, ap1, ap2, ap3, an0, an1, an2, an3, atp, atn⟩
  rcases hrow with ⟨rp0, rp1, rp2, rp3, rn0, rn1, rn2, rn3, rtp, rtn⟩
  dsimp only at ap0 ap1 ap2 ap3 an0 an1 an2 an3 atp atn rp0 rp1 rp2 rp3 rn0 rn1 rn2 rn3 rtp rtn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq, ap0, rp0]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq, ap1, rp1]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq, ap2, rp2]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq, ap3, rp3]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq, an0, rn0]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq, an1, rn1]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq, an2, rn2]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq, an3, rn3]; exact sum_add_scaled_pow B s _ _
  · intro i; simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq]
    exact Nat.add_le_add (atp i) (Nat.mul_le_mul_left s (rtp i))
  · intro i; simp only [Pack4.addScaledPos, forceNat_eq, addMulNat_eq]
    exact Nat.add_le_add (atn i) (Nat.mul_le_mul_left s (rtn i))

lemma Pack4.addScaledNeg_represents (B : ℕ) (acc row : Pack4)
    (fP fN gP gN : Fin 96 → ℕ) (s : ℕ)
    (hacc : acc.Represents B fP fN) (hrow : row.Represents B gP gN) :
    (acc.addScaledNeg row s).Represents B
      (fun i => fP i + s * gN i) (fun i => fN i + s * gP i) := by
  rcases acc with ⟨ap0', ap1', ap2', ap3', an0', an1', an2', an3', atp', atn'⟩
  rcases row with ⟨rp0', rp1', rp2', rp3', rn0', rn1', rn2', rn3', rtp', rtn'⟩
  rcases hacc with ⟨ap0, ap1, ap2, ap3, an0, an1, an2, an3, atp, atn⟩
  rcases hrow with ⟨rp0, rp1, rp2, rp3, rn0, rn1, rn2, rn3, rtp, rtn⟩
  dsimp only at ap0 ap1 ap2 ap3 an0 an1 an2 an3 atp atn rp0 rp1 rp2 rp3 rn0 rn1 rn2 rn3 rtp rtn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq, ap0, rn0]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq, ap1, rn1]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq, ap2, rn2]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq, ap3, rn3]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq, an0, rp0]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq, an1, rp1]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq, an2, rp2]; exact sum_add_scaled_pow B s _ _
  · simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq, an3, rp3]; exact sum_add_scaled_pow B s _ _
  · intro i; simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq]
    exact Nat.add_le_add (atp i) (Nat.mul_le_mul_left s (rtn i))
  · intro i; simp only [Pack4.addScaledNeg, forceNat_eq, addMulNat_eq]
    exact Nat.add_le_add (atn i) (Nat.mul_le_mul_left s (rtp i))

lemma Pack4.add_represents (B : ℕ) (a b : Pack4)
    (fP fN gP gN : Fin 96 → ℕ)
    (ha : a.Represents B fP fN) (hb : b.Represents B gP gN) :
    (a.add b).Represents B (fun i => fP i + gP i) (fun i => fN i + gN i) := by
  rcases a with ⟨ap0', ap1', ap2', ap3', an0', an1', an2', an3', atp', atn'⟩
  rcases b with ⟨bp0', bp1', bp2', bp3', bn0', bn1', bn2', bn3', btp', btn'⟩
  rcases ha with ⟨ap0, ap1, ap2, ap3, an0, an1, an2, an3, atp, atn⟩
  rcases hb with ⟨bp0, bp1, bp2, bp3, bn0, bn1, bn2, bn3, btp, btn⟩
  dsimp only at ap0 ap1 ap2 ap3 an0 an1 an2 an3 atp atn bp0 bp1 bp2 bp3 bn0 bn1 bn2 bn3 btp btn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Pack4.add, forceNat_eq, nat_add_eq, ap0, bp0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Pack4.add, forceNat_eq, nat_add_eq, ap1, bp1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Pack4.add, forceNat_eq, nat_add_eq, ap2, bp2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Pack4.add, forceNat_eq, nat_add_eq, ap3, bp3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Pack4.add, forceNat_eq, nat_add_eq, an0, bn0, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Pack4.add, forceNat_eq, nat_add_eq, an1, bn1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Pack4.add, forceNat_eq, nat_add_eq, an2, bn2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Pack4.add, forceNat_eq, nat_add_eq, an3, bn3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  · intro i; simp only [Pack4.add, forceNat_eq, nat_add_eq]; exact Nat.add_le_add (atp i) (btp i)
  · intro i; simp only [Pack4.add, forceNat_eq, nat_add_eq]; exact Nat.add_le_add (atn i) (btn i)

def Pack4.getPN (pk : Pack4) (pow : Pow24) (B : ℕ) (ci : ℕ) : ℕ × ℕ :=
  forcePack4 pk fun pk =>
  match Nat.ble 48 ci with
  | false =>
    match Nat.ble 24 ci with
    | false =>
      forceNat (pow.get ci) fun p =>
        (Nat.mod (Nat.div pk.p0 p) B, Nat.mod (Nat.div pk.n0 p) B)
    | true =>
      forceNat (pow.get (Nat.sub ci 24)) fun p =>
        (Nat.mod (Nat.div pk.p1 p) B, Nat.mod (Nat.div pk.n1 p) B)
  | true =>
    match Nat.ble 72 ci with
    | false =>
      forceNat (pow.get (Nat.sub ci 48)) fun p =>
        (Nat.mod (Nat.div pk.p2 p) B, Nat.mod (Nat.div pk.n2 p) B)
    | true =>
      forceNat (pow.get (Nat.sub ci 72)) fun p =>
        (Nat.mod (Nat.div pk.p3 p) B, Nat.mod (Nat.div pk.n3 p) B)

lemma Pack4.getPN_eq (B : ℕ) (hB : 0 < B) (pk : Pack4) (fP fN : Fin 96 → ℕ)
    (hrep : pk.Represents B fP fN)
    (htp : pk.totP < B) (htn : pk.totN < B) (ci : ℕ) (hci : ci < 96) :
    pk.getPN (mkPow24 B) B ci = (fP ⟨ci, hci⟩, fN ⟨ci, hci⟩) := by
  rcases hrep with ⟨hp0, hp1, hp2, hp3, hn0, hn1, hn2, hn3, hfp, hfn⟩
  have hltP : ∀ i : Fin 96, fP i < B := fun i => lt_of_le_of_lt (hfp i) htp
  have hltN : ∀ i : Fin 96, fN i < B := fun i => lt_of_le_of_lt (hfn i) htn
  unfold Pack4.getPN
  simp only [forcePack4_eq]
  cases h48 : Nat.ble 48 ci with
  | false =>
    have hlt48 : ci < 48 := by
      have : ¬ 48 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h48; exact Bool.noConfusion h48
      omega
    cases h24 : Nat.ble 24 ci with
    | false =>
      have hlt24 : ci < 24 := by
        have : ¬ 24 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h24; exact Bool.noConfusion h24
        omega
      simp only [forceNat_eq, Pow24.get_mkPow24 B ci hlt24]
      apply Prod.ext
      · change (pk.p0 / B ^ ci) % B = fP ⟨ci, hci⟩
        rw [hp0]
        exact poly_extract hB 24 (fun i => fP ⟨i.1, by omega⟩) (fun i => hltP _) ⟨ci, hlt24⟩
      · change (pk.n0 / B ^ ci) % B = fN ⟨ci, hci⟩
        rw [hn0]
        exact poly_extract hB 24 (fun i => fN ⟨i.1, by omega⟩) (fun i => hltN _) ⟨ci, hlt24⟩
    | true =>
      have hge24 : 24 ≤ ci := Nat.ble_eq.mp h24
      simp only [forceNat_eq, nat_sub_eq, Pow24.get_mkPow24 B (ci - 24) (by omega)]
      apply Prod.ext
      · change (pk.p1 / B ^ (ci - 24)) % B = fP ⟨ci, hci⟩
        rw [hp1]
        have h := poly_extract hB 24 (fun i => fP ⟨i.1 + 24, by omega⟩) (fun i => hltP _) ⟨ci - 24, by omega⟩
        have heq : (⟨(ci - 24) + 24, by omega⟩ : Fin 96) = ⟨ci, hci⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at h; exact h
      · change (pk.n1 / B ^ (ci - 24)) % B = fN ⟨ci, hci⟩
        rw [hn1]
        have h := poly_extract hB 24 (fun i => fN ⟨i.1 + 24, by omega⟩) (fun i => hltN _) ⟨ci - 24, by omega⟩
        have heq : (⟨(ci - 24) + 24, by omega⟩ : Fin 96) = ⟨ci, hci⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at h; exact h
  | true =>
    have hge48 : 48 ≤ ci := Nat.ble_eq.mp h48
    cases h72 : Nat.ble 72 ci with
    | false =>
      have hlt72 : ci < 72 := by
        have : ¬ 72 ≤ ci := fun h => by rw [Nat.ble_eq.mpr h] at h72; exact Bool.noConfusion h72
        omega
      simp only [forceNat_eq, nat_sub_eq, Pow24.get_mkPow24 B (ci - 48) (by omega)]
      apply Prod.ext
      · change (pk.p2 / B ^ (ci - 48)) % B = fP ⟨ci, hci⟩
        rw [hp2]
        have h := poly_extract hB 24 (fun i => fP ⟨i.1 + 48, by omega⟩) (fun i => hltP _) ⟨ci - 48, by omega⟩
        have heq : (⟨(ci - 48) + 48, by omega⟩ : Fin 96) = ⟨ci, hci⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at h; exact h
      · change (pk.n2 / B ^ (ci - 48)) % B = fN ⟨ci, hci⟩
        rw [hn2]
        have h := poly_extract hB 24 (fun i => fN ⟨i.1 + 48, by omega⟩) (fun i => hltN _) ⟨ci - 48, by omega⟩
        have heq : (⟨(ci - 48) + 48, by omega⟩ : Fin 96) = ⟨ci, hci⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at h; exact h
    | true =>
      have hge72 : 72 ≤ ci := Nat.ble_eq.mp h72
      simp only [forceNat_eq, nat_sub_eq, Pow24.get_mkPow24 B (ci - 72) (by omega)]
      apply Prod.ext
      · change (pk.p3 / B ^ (ci - 72)) % B = fP ⟨ci, hci⟩
        rw [hp3]
        have h := poly_extract hB 24 (fun i => fP ⟨i.1 + 72, by omega⟩) (fun i => hltP _) ⟨ci - 72, by omega⟩
        have heq : (⟨(ci - 72) + 72, by omega⟩ : Fin 96) = ⟨ci, hci⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at h; exact h
      · change (pk.n3 / B ^ (ci - 72)) % B = fN ⟨ci, hci⟩
        rw [hn3]
        have h := poly_extract hB 24 (fun i => fN ⟨i.1 + 72, by omega⟩) (fun i => hltN _) ⟨ci - 72, by omega⟩
        have heq : (⟨(ci - 72) + 72, by omega⟩ : Fin 96) = ⟨ci, hci⟩ := Fin.ext (by dsimp only; omega)
        rw [heq] at h; exact h

/-! ### 3. Pure-Nat Gram Row & Multiplication Table Accumulation -/

def natVecCoeff (v : List (ℕ × ℕ)) (aIdx : ℕ) : ℕ :=
  v.foldl (fun acc (i, n) => match Nat.beq i aIdx with | true => Nat.add acc n | false => acc) 0

lemma natVecCoeff_foldl_add (v : List (ℕ × ℕ)) (aIdx init : ℕ) :
    v.foldl (fun acc (i, n) => match Nat.beq i aIdx with | true => Nat.add acc n | false => acc) init =
    init + natVecCoeff v aIdx := by
  induction v generalizing init with
  | nil => simp [natVecCoeff]
  | cons p rest ih =>
    rcases p with ⟨i, n⟩
    simp only [natVecCoeff, List.foldl_cons]
    cases Nat.beq i aIdx with
    | true => rw [ih (Nat.add init n), ih (Nat.add 0 n)]; simp [nat_add_eq, Nat.add_assoc]
    | false => exact ih init

lemma natVecCoeff_cons (p : ℕ × ℕ) (rest : List (ℕ × ℕ)) (aIdx : ℕ) :
    natVecCoeff (p :: rest) aIdx = (if p.1 = aIdx then p.2 else 0) + natVecCoeff rest aIdx := by
  rcases p with ⟨i, n⟩
  simp only [natVecCoeff, List.foldl_cons]
  cases h : Nat.beq i aIdx with
  | true =>
    have heq : i = aIdx := Nat.beq_eq.mp h
    dsimp only
    rw [natVecCoeff_foldl_add, if_pos heq, nat_add_eq, zero_add]
    rfl
  | false =>
    have hne : i ≠ aIdx := fun heq => by rw [Nat.beq_eq.mpr heq] at h; exact Bool.noConfusion h
    rw [if_neg hne, zero_add]

def natPairCoeff (vP vN : List (ℕ × ℕ)) (aIdx : ℕ) : ℤ :=
  (natVecCoeff vP aIdx : ℤ) - (natVecCoeff vN aIdx : ℤ)

def gramEntryNat (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (aIdx bIdx : ℕ) : ℤ :=
  gTerms.foldl (fun acc (w, vP, vN) =>
    acc + (w : ℤ) * natPairCoeff vP vN aIdx * natPairCoeff vP vN bIdx) 0

lemma gramEntryNat_foldl_add (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (aIdx bIdx : ℕ) (init : ℤ) :
    terms.foldl (fun acc (w, vP, vN) =>
      acc + (w : ℤ) * natPairCoeff vP vN aIdx * natPairCoeff vP vN bIdx) init =
    init + gramEntryNat terms aIdx bIdx := by
  induction terms generalizing init with
  | nil => simp [gramEntryNat]
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    simp only [gramEntryNat, List.foldl_cons]
    rw [ih, ih (0 + _), zero_add, add_assoc]

lemma gramEntryNat_cons (w : ℕ) (vP vN : List (ℕ × ℕ))
    (rest : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (aIdx bIdx : ℕ) :
    gramEntryNat ((w, vP, vN) :: rest) aIdx bIdx =
    (w : ℤ) * natPairCoeff vP vN aIdx * natPairCoeff vP vN bIdx + gramEntryNat rest aIdx bIdx := by
  simp only [gramEntryNat, List.foldl_cons, zero_add]
  exact gramEntryNat_foldl_add rest aIdx bIdx _

lemma gramEntryNat_comm (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (aIdx bIdx : ℕ) :
    gramEntryNat terms aIdx bIdx = gramEntryNat terms bIdx aIdx := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    rcases t with ⟨w, vP, vN⟩
    simp only [gramEntryNat, List.foldl_cons]
    rw [gramEntryNat_foldl_add, gramEntryNat_foldl_add, ih]
    ring

def gramRowStepPack4 (pow : Pow24) (aIdx : ℕ) (row : Pack4)
    (t : ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) : Pack4 :=
  match t with
  | (w, vP, vN) =>
    forceNat (natVecCoeff vP aIdx) fun vaP =>
    forceNat (natVecCoeff vN aIdx) fun vaN =>
    match Nat.beq vaP vaN with
    | true => row
    | false =>
      match Nat.ble vaN vaP with
      | true =>
        forceNat (Nat.mul w (Nat.sub vaP vaN)) fun wva =>
          let r1 := vP.foldl (fun r (bIdx, nb) =>
            match Nat.ble aIdx bIdx with
            | true => r.addPos pow bIdx (Nat.mul wva nb)
            | false => r) row
          vN.foldl (fun r (bIdx, nb) =>
            match Nat.ble aIdx bIdx with
            | true => r.addNeg pow bIdx (Nat.mul wva nb)
            | false => r) r1
      | false =>
        forceNat (Nat.mul w (Nat.sub vaN vaP)) fun wva =>
          let r1 := vP.foldl (fun r (bIdx, nb) =>
            match Nat.ble aIdx bIdx with
            | true => r.addNeg pow bIdx (Nat.mul wva nb)
            | false => r) row
          vN.foldl (fun r (bIdx, nb) =>
            match Nat.ble aIdx bIdx with
            | true => r.addPos pow bIdx (Nat.mul wva nb)
            | false => r) r1

def gramRowPack4 (pow : Pow24)
    (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) (aIdx : ℕ) : Pack4 :=
  gTerms.foldl (gramRowStepPack4 pow aIdx) Pack4.zero

lemma gramRowPack4_spec (B N : ℕ) (hN : N ≤ 96)
    (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hg_bnd : ∀ t ∈ gTerms, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N))
    (aIdx : ℕ) :
    ∃ fP fN : Fin 96 → ℕ,
      (gramRowPack4 (mkPow24 B) gTerms aIdx).Represents B fP fN ∧
      ∀ bIdx : ℕ, ∀ hb : bIdx < N, aIdx ≤ bIdx →
        (fP ⟨bIdx, by omega⟩ : ℤ) - (fN ⟨bIdx, by omega⟩ : ℤ) = gramEntryNat gTerms aIdx bIdx := by
  have hv_pos : ∀ (v : List (ℕ × ℕ)) (hv : ∀ p ∈ v, p.1 < N) (r : Pack4)
      (fP fN : Fin 96 → ℕ) (c : ℕ),
      r.Represents B fP fN →
      ∃ gP : Fin 96 → ℕ,
        (v.foldl (fun r (bIdx, nb) =>
          match Nat.ble aIdx bIdx with
          | true => r.addPos (mkPow24 B) bIdx (Nat.mul c nb)
          | false => r) r).Represents B gP fN ∧
        ∀ bIdx : ℕ, ∀ hb : bIdx < N, aIdx ≤ bIdx →
          (gP ⟨bIdx, by omega⟩ : ℤ) - (fN ⟨bIdx, by omega⟩ : ℤ) =
            ((fP ⟨bIdx, by omega⟩ : ℤ) - (fN ⟨bIdx, by omega⟩ : ℤ)) +
            (c : ℤ) * (natVecCoeff v bIdx : ℤ) := by
    intro v hv r fP fN c hr
    induction v generalizing r fP with
    | nil => exact ⟨fP, hr, fun _ _ _ => by simp [natVecCoeff]⟩
    | cons p rest ih =>
      rcases p with ⟨x, nx⟩
      have hx : x < N := hv (x, nx) (by simp)
      have hrest : ∀ q ∈ rest, q.1 < N := fun q hq => hv q (by simp [hq])
      simp only [List.foldl_cons]
      cases hax : Nat.ble aIdx x with
      | true =>
        have hr' := Pack4.addPos_represents B r fP fN hr x (Nat.mul c nx) (by omega)
        obtain ⟨gP, hgP, hget⟩ := ih hrest _ _ hr'
        refine ⟨gP, hgP, fun bIdx hb hab => ?_⟩
        rw [hget bIdx hb hab, natVecCoeff_cons]
        by_cases hxb : x = bIdx
        · subst hxb; simp only [↓reduceIte, nat_mul_eq]; push_cast; ring
        · have hne : bIdx ≠ x := Ne.symm hxb
          simp only [hxb, hne, ↓reduceIte]; push_cast; ring
      | false =>
        have hlt : ¬ aIdx ≤ x := fun h => by rw [Nat.ble_eq.mpr h] at hax; exact Bool.noConfusion hax
        obtain ⟨gP, hgP, hget⟩ := ih hrest r fP hr
        refine ⟨gP, hgP, fun bIdx hb hab => ?_⟩
        rw [hget bIdx hb hab, natVecCoeff_cons]
        have hxb : x ≠ bIdx := fun h => hlt (h ▸ hab)
        simp only [hxb, ↓reduceIte, zero_add]
  have hv_neg : ∀ (v : List (ℕ × ℕ)) (hv : ∀ p ∈ v, p.1 < N) (r : Pack4)
      (fP fN : Fin 96 → ℕ) (c : ℕ),
      r.Represents B fP fN →
      ∃ gN : Fin 96 → ℕ,
        (v.foldl (fun r (bIdx, nb) =>
          match Nat.ble aIdx bIdx with
          | true => r.addNeg (mkPow24 B) bIdx (Nat.mul c nb)
          | false => r) r).Represents B fP gN ∧
        ∀ bIdx : ℕ, ∀ hb : bIdx < N, aIdx ≤ bIdx →
          (fP ⟨bIdx, by omega⟩ : ℤ) - (gN ⟨bIdx, by omega⟩ : ℤ) =
            ((fP ⟨bIdx, by omega⟩ : ℤ) - (fN ⟨bIdx, by omega⟩ : ℤ)) -
            (c : ℤ) * (natVecCoeff v bIdx : ℤ) := by
    intro v hv r fP fN c hr
    induction v generalizing r fN with
    | nil => exact ⟨fN, hr, fun _ _ _ => by simp [natVecCoeff]⟩
    | cons p rest ih =>
      rcases p with ⟨x, nx⟩
      have hx : x < N := hv (x, nx) (by simp)
      have hrest : ∀ q ∈ rest, q.1 < N := fun q hq => hv q (by simp [hq])
      simp only [List.foldl_cons]
      cases hax : Nat.ble aIdx x with
      | true =>
        have hr' := Pack4.addNeg_represents B r fP fN hr x (Nat.mul c nx) (by omega)
        obtain ⟨gN, hgN, hget⟩ := ih hrest _ _ hr'
        refine ⟨gN, hgN, fun bIdx hb hab => ?_⟩
        rw [hget bIdx hb hab, natVecCoeff_cons]
        by_cases hxb : x = bIdx
        · subst hxb; simp only [↓reduceIte, nat_mul_eq]; push_cast; ring
        · have hne : bIdx ≠ x := Ne.symm hxb
          simp only [hxb, hne, ↓reduceIte]; push_cast; ring
      | false =>
        have hlt : ¬ aIdx ≤ x := fun h => by rw [Nat.ble_eq.mpr h] at hax; exact Bool.noConfusion hax
        obtain ⟨gN, hgN, hget⟩ := ih hrest r fN hr
        refine ⟨gN, hgN, fun bIdx hb hab => ?_⟩
        rw [hget bIdx hb hab, natVecCoeff_cons]
        have hxb : x ≠ bIdx := fun h => hlt (h ▸ hab)
        simp only [hxb, ↓reduceIte, zero_add]
  have hfold : ∀ (terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
      (ht_bnd : ∀ t ∈ terms, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N))
      (row : Pack4) (fP fN : Fin 96 → ℕ),
      row.Represents B fP fN →
      ∃ gP gN : Fin 96 → ℕ,
        (terms.foldl (gramRowStepPack4 (mkPow24 B) aIdx) row).Represents B gP gN ∧
        ∀ bIdx : ℕ, ∀ hb : bIdx < N, aIdx ≤ bIdx →
          (gP ⟨bIdx, by omega⟩ : ℤ) - (gN ⟨bIdx, by omega⟩ : ℤ) =
            ((fP ⟨bIdx, by omega⟩ : ℤ) - (fN ⟨bIdx, by omega⟩ : ℤ)) +
            gramEntryNat terms aIdx bIdx := by
    intro terms ht_bnd row fP fN hrow
    induction terms generalizing row fP fN with
    | nil => exact ⟨fP, fN, hrow, fun _ _ _ => by simp [gramEntryNat]⟩
    | cons t rest ih =>
      rcases t with ⟨w, vP, vN⟩
      have hb_cur := ht_bnd (w, vP, vN) (by simp)
      have hb_rest : ∀ u ∈ rest, (∀ p ∈ u.2.1, p.1 < N) ∧ (∀ p ∈ u.2.2, p.1 < N) :=
        fun u hu => ht_bnd u (by simp [hu])
      simp only [List.foldl_cons, gramRowStepPack4, forceNat_eq]
      simp_rw [gramEntryNat_cons]
      cases heq : Nat.beq (natVecCoeff vP aIdx) (natVecCoeff vN aIdx) with
      | true =>
        have heq' : natVecCoeff vP aIdx = natVecCoeff vN aIdx := Nat.beq_eq.mp heq
        obtain ⟨gP, gN, hrep, hget⟩ := ih hb_rest row fP fN hrow
        refine ⟨gP, gN, hrep, fun bIdx hb hab => ?_⟩
        rw [hget bIdx hb hab]; simp only [natPairCoeff, heq']; ring
      | false =>
        cases hle : Nat.ble (natVecCoeff vN aIdx) (natVecCoeff vP aIdx) with
        | true =>
          have hle' : natVecCoeff vN aIdx ≤ natVecCoeff vP aIdx := Nat.ble_eq.mp hle
          let wva := Nat.mul w (Nat.sub (natVecCoeff vP aIdx) (natVecCoeff vN aIdx))
          obtain ⟨fP1, hr1, hget1⟩ := hv_pos vP hb_cur.1 row fP fN wva hrow
          obtain ⟨fN2, hr2, hget2⟩ := hv_neg vN hb_cur.2 _ fP1 fN wva hr1
          obtain ⟨gP, gN, hrep, hget⟩ := ih hb_rest _ fP1 fN2 hr2
          refine ⟨gP, gN, hrep, fun bIdx hb hab => ?_⟩
          rw [hget bIdx hb hab, hget2 bIdx hb hab, hget1 bIdx hb hab]
          have hwva : (wva : ℤ) = (w : ℤ) * natPairCoeff vP vN aIdx := by
            simp only [wva, natPairCoeff, nat_mul_eq, nat_sub_eq]
            rw [Nat.cast_mul, Nat.cast_sub hle']
          rw [hwva]; simp only [natPairCoeff]; ring
        | false =>
          have hlt' : natVecCoeff vP aIdx ≤ natVecCoeff vN aIdx := by
            have : ¬ natVecCoeff vN aIdx ≤ natVecCoeff vP aIdx := fun h => by
              rw [Nat.ble_eq.mpr h] at hle; exact Bool.noConfusion hle
            omega
          let wva := Nat.mul w (Nat.sub (natVecCoeff vN aIdx) (natVecCoeff vP aIdx))
          obtain ⟨fN1, hr1, hget1⟩ := hv_neg vP hb_cur.1 row fP fN wva hrow
          obtain ⟨fP2, hr2, hget2⟩ := hv_pos vN hb_cur.2 _ fP fN1 wva hr1
          obtain ⟨gP, gN, hrep, hget⟩ := ih hb_rest _ fP2 fN1 hr2
          refine ⟨gP, gN, hrep, fun bIdx hb hab => ?_⟩
          rw [hget bIdx hb hab, hget2 bIdx hb hab, hget1 bIdx hb hab]
          have hwva : (wva : ℤ) = -((w : ℤ) * natPairCoeff vP vN aIdx) := by
            simp only [wva, natPairCoeff, nat_mul_eq, nat_sub_eq]
            rw [Nat.cast_mul, Nat.cast_sub hlt']; ring
          rw [hwva]; simp only [natPairCoeff]; ring
  obtain ⟨fP, fN, hrep, hget⟩ := hfold gTerms hg_bnd Pack4.zero (fun _ => 0) (fun _ => 0) (Pack4.zero_represents B)
  refine ⟨fP, fN, hrep, fun bIdx hb hab => ?_⟩
  rw [hget bIdx hb hab]; simp

/-- Packs a single `mulTable` row into a `Pack4` with small (1-limb) coefficients so the
large scalar `s` is factored out and multiplied at most 4 times per `(a, b)` pair. -/
def mulRowPoly {N : ℕ} (pow : Pow24) (pairs : List (Fin N × ℤ)) : Pack4 :=
  pairs.foldl (fun pk (c, mc) =>
    match mc with
    | .ofNat 0 => pk
    | .ofNat (m + 1) => forceNat c.1 fun ci => pk.addPos pow ci (Nat.add m 1)
    | .negSucc m => forceNat c.1 fun ci => pk.addNeg pow ci (Nat.add m 1)) Pack4.zero

lemma mulRowPoly_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (hN : N ≤ 96) (T : Fin N → Matrix ι ι ℂ) (pairs : List (Fin N × ℤ)) :
    ∃ gP gN : Fin 96 → ℕ,
      (mulRowPoly (mkPow24 B) pairs).Represents B gP gN ∧
      ∑ c : Fin N, (((gP ⟨c.1, by omega⟩ : ℤ) - (gN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
        intLinComb T pairs := by
  have hfold : ∀ (ps : List (Fin N × ℤ)) (pk : Pack4) (fP fN : Fin 96 → ℕ),
      pk.Represents B fP fN →
      ∃ gP gN : Fin 96 → ℕ,
        (ps.foldl (fun pk (c, mc) =>
          match mc with
          | .ofNat 0 => pk
          | .ofNat (m + 1) => forceNat c.1 fun ci => pk.addPos (mkPow24 B) ci (Nat.add m 1)
          | .negSucc m => forceNat c.1 fun ci => pk.addNeg (mkPow24 B) ci (Nat.add m 1)) pk).Represents B gP gN ∧
        ∑ c : Fin N, (((gP ⟨c.1, by omega⟩ : ℤ) - (gN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
          (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
          intLinComb T ps := by
    intro ps
    induction ps with
    | nil => intro pk fP fN hpk; exact ⟨fP, fN, hpk, by simp [intLinComb]⟩
    | cons p rest ih =>
      intro pk fP fN hpk
      rcases p with ⟨c0, mc⟩
      simp only [List.foldl_cons]
      have hlin : intLinComb T ((c0, mc) :: rest) = ((mc : ℤ) : ℂ) • T c0 + intLinComb T rest := rfl
      rw [hlin]
      cases mc with
      | ofNat m =>
        cases m with
        | zero =>
          obtain ⟨gP, gN, hrep, hsum⟩ := ih pk fP fN hpk
          refine ⟨gP, gN, hrep, ?_⟩
          rw [hsum]; simp
        | succ m =>
          dsimp only
          rw [forceNat_eq]
          have hpk' := Pack4.addPos_represents B pk fP fN hpk c0.1 (Nat.add m 1) (by omega)
          obtain ⟨gP, gN, hrep, hsum⟩ := ih _ _ _ hpk'
          refine ⟨gP, gN, hrep, ?_⟩
          rw [hsum]
          have hstep :
              ∑ c : Fin N, ((((fP ⟨c.1, by omega⟩ + if c.1 = c0.1 then Nat.add m 1 else 0 : ℕ) : ℤ) -
                (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
              (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
                ((Int.ofNat (m + 1) : ℤ) : ℂ) • T c0 := by
            have hterm : ∀ c : Fin N,
                ((((fP ⟨c.1, by omega⟩ + if c.1 = c0.1 then Nat.add m 1 else 0 : ℕ) : ℤ) -
                  (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
                (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c +
                  (if c = c0 then ((Int.ofNat (m + 1) : ℤ) : ℂ) • T c0 else 0) := by
              intro c
              by_cases hc : c = c0
              · subst hc; simp only [↓reduceIte, nat_add_eq, Int.ofNat_eq_natCast]; push_cast
                rw [← add_smul]; congr 1; ring
              · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
                simp [hc, hne]
            simp_rw [hterm, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single c0]
            · simp
            · intro c _ hne; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          rw [hstep]; abel
      | negSucc m =>
        dsimp only
        rw [forceNat_eq]
        have hpk' := Pack4.addNeg_represents B pk fP fN hpk c0.1 (Nat.add m 1) (by omega)
        obtain ⟨gP, gN, hrep, hsum⟩ := ih _ _ _ hpk'
        refine ⟨gP, gN, hrep, ?_⟩
        rw [hsum]
        have hstep :
            ∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) -
              ((fN ⟨c.1, by omega⟩ + if c.1 = c0.1 then Nat.add m 1 else 0 : ℕ) : ℤ)) : ℂ) • T c =
            (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
              ((Int.negSucc m : ℤ) : ℂ) • T c0 := by
          have hterm : ∀ c : Fin N,
              (((fP ⟨c.1, by omega⟩ : ℤ) -
                ((fN ⟨c.1, by omega⟩ + if c.1 = c0.1 then Nat.add m 1 else 0 : ℕ) : ℤ)) : ℂ) • T c =
              (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c +
                (if c = c0 then ((Int.negSucc m : ℤ) : ℂ) • T c0 else 0) := by
            intro c
            by_cases hc : c = c0
            · subst hc; simp only [↓reduceIte, nat_add_eq, Int.negSucc_eq]; push_cast
              rw [← add_smul]; congr 1; ring
            · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
              simp [hc, hne]
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single c0]
          · simp
          · intro c _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hstep]; abel
  obtain ⟨gP, gN, hrep, hsum⟩ := hfold pairs Pack4.zero (fun _ => 0) (fun _ => 0) (Pack4.zero_represents B)
  refine ⟨gP, gN, hrep, ?_⟩
  rw [hsum]; simp

def addMulRowPack4 {N : ℕ} (pow : Pow24) (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (a b : Fin N) (acc2 : Pack4) (gp gn : ℕ) : Pack4 :=
  match Nat.beq gp gn with
  | true => acc2
  | false =>
    match Nat.ble gn gp with
    | true =>
      let d := Nat.sub gp gn
      forceNat (match Nat.beq a.1 b.1 with | true => d | false => Nat.mul 2 d) fun s =>
        acc2.addScaledPos (mulRowPoly pow (mulTable (adj a) b)) s
    | false =>
      let d := Nat.sub gn gp
      forceNat (match Nat.beq a.1 b.1 with | true => d | false => Nat.mul 2 d) fun s =>
        acc2.addScaledNeg (mulRowPoly pow (mulTable (adj a) b)) s

lemma addMulRowPack4_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (hN : N ≤ 96) (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (a b : Fin N) (acc : Pack4) (fP fN : Fin 96 → ℕ) (gp gn : ℕ)
    (hacc : acc.Represents B fP fN) :
    ∃ gP gN : Fin 96 → ℕ,
      (addMulRowPack4 (mkPow24 B) adj mulTable a b acc gp gn).Represents B gP gN ∧
      ∑ c : Fin N, (((gP ⟨c.1, by omega⟩ : ℤ) - (gN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
        (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
          (if a.1 = b.1 then (((gp : ℤ) - (gn : ℤ) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
           else ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)) := by
  unfold addMulRowPack4
  cases heq : Nat.beq gp gn with
  | true =>
    have h0 : gp = gn := Nat.beq_eq.mp heq
    refine ⟨fP, fN, hacc, ?_⟩
    subst h0; simp
  | false =>
    obtain ⟨rP, rN, hrow, hrsum⟩ := mulRowPoly_spec B hN T (mulTable (adj a) b)
    cases hle : Nat.ble gn gp with
    | true =>
      have hle' : gn ≤ gp := Nat.ble_eq.mp hle
      simp only [forceNat_eq]
      let s := match Nat.beq a.1 b.1 with | true => Nat.sub gp gn | false => Nat.mul 2 (Nat.sub gp gn)
      have hrep' := Pack4.addScaledPos_represents B acc _ fP fN rP rN s hacc hrow
      refine ⟨_, _, hrep', ?_⟩
      have hsum :
          ∑ c : Fin N, ((((fP ⟨c.1, by omega⟩ + s * rP ⟨c.1, by omega⟩ : ℕ) : ℤ) -
            ((fN ⟨c.1, by omega⟩ + s * rN ⟨c.1, by omega⟩ : ℕ) : ℤ)) : ℂ) • T c =
          (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
            ((s : ℤ) : ℂ) • ∑ c : Fin N, (((rP ⟨c.1, by omega⟩ : ℤ) - (rN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul, ← add_smul]; congr 1; push_cast; ring
      rw [hsum, hrsum]
      congr 1
      cases hab : Nat.beq a.1 b.1 with
      | true =>
        have hab' : a.1 = b.1 := Nat.beq_eq.mp hab
        rw [if_pos hab']
        have hs : (s : ℤ) = (gp : ℤ) - (gn : ℤ) := by
          simp only [s, hab, nat_sub_eq, Nat.cast_sub hle']
        rw [hs]
      | false =>
        have hab' : a.1 ≠ b.1 := fun h => by rw [Nat.beq_eq.mpr h] at hab; exact Bool.noConfusion hab
        rw [if_neg hab']
        have hs : (s : ℤ) = 2 * ((gp : ℤ) - (gn : ℤ)) := by
          simp only [s, hab, nat_mul_eq, nat_sub_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hle']
        rw [hs]
    | false =>
      have hlt' : gp ≤ gn := by
        have : ¬ gn ≤ gp := fun h => by rw [Nat.ble_eq.mpr h] at hle; exact Bool.noConfusion hle
        omega
      simp only [forceNat_eq]
      let s := match Nat.beq a.1 b.1 with | true => Nat.sub gn gp | false => Nat.mul 2 (Nat.sub gn gp)
      have hrep' := Pack4.addScaledNeg_represents B acc _ fP fN rP rN s hacc hrow
      refine ⟨_, _, hrep', ?_⟩
      have hsum :
          ∑ c : Fin N, ((((fP ⟨c.1, by omega⟩ + s * rN ⟨c.1, by omega⟩ : ℕ) : ℤ) -
            ((fN ⟨c.1, by omega⟩ + s * rP ⟨c.1, by omega⟩ : ℕ) : ℤ)) : ℂ) • T c =
          (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
            ((-(s : ℤ) : ℤ) : ℂ) • ∑ c : Fin N, (((rP ⟨c.1, by omega⟩ : ℤ) - (rN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c := by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [smul_smul, ← add_smul]; congr 1; push_cast; ring
      rw [hsum, hrsum]
      congr 1
      cases hab : Nat.beq a.1 b.1 with
      | true =>
        have hab' : a.1 = b.1 := Nat.beq_eq.mp hab
        rw [if_pos hab']
        have hs : -(s : ℤ) = (gp : ℤ) - (gn : ℤ) := by
          simp only [s, hab, nat_sub_eq, Nat.cast_sub hlt']; ring
        rw [hs]
      | false =>
        have hab' : a.1 ≠ b.1 := fun h => by rw [Nat.beq_eq.mpr h] at hab; exact Bool.noConfusion hab
        rw [if_neg hab']
        have hs : -(s : ℤ) = 2 * ((gp : ℤ) - (gn : ℤ)) := by
          simp only [s, hab, nat_mul_eq, nat_sub_eq, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hlt']; ring
        rw [hs]

/-- Folds over one 24-slot base-`B` bucket `(p, n)` starting at index `bIdx`, short-circuiting
as soon as both `p = 0` and `n = 0` or `bIdx ≥ N`. -/
def foldBucketPack4 (N aIdx B : ℕ) (f : Pack4 → ℕ → ℕ → ℕ → Pack4) :
    ℕ → ℕ → ℕ → ℕ → Pack4 → Pack4
  | 0, _, _, _, acc => acc
  | k + 1, bIdx, p, n, acc =>
    match Nat.ble N bIdx with
    | true => acc
    | false =>
      match Nat.beq p 0 with
      | true =>
        match Nat.beq n 0 with
        | true => acc
        | false =>
          forceNat (Nat.div n B) fun n' =>
          match Nat.ble aIdx bIdx with
          | true =>
            forceNat (Nat.mod n B) fun gn =>
              foldBucketPack4 N aIdx B f k (Nat.add bIdx 1) 0 n' (f acc bIdx 0 gn)
          | false =>
            foldBucketPack4 N aIdx B f k (Nat.add bIdx 1) 0 n' acc
      | false =>
        forceNat (Nat.div p B) fun p' =>
        forceNat (Nat.div n B) fun n' =>
        match Nat.ble aIdx bIdx with
        | true =>
          forceNat (Nat.mod p B) fun gp =>
          forceNat (Nat.mod n B) fun gn =>
            foldBucketPack4 N aIdx B f k (Nat.add bIdx 1) p' n' (f acc bIdx gp gn)
        | false =>
          foldBucketPack4 N aIdx B f k (Nat.add bIdx 1) p' n' acc

lemma foldBucketPack4_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (hB : 0 < B) (hN : N ≤ 96) (T : Fin N → Matrix ι ι ℂ)
    (aIdx : ℕ) (f : Pack4 → ℕ → ℕ → ℕ → Pack4) (G : ℕ → ℕ → ℕ → Matrix ι ι ℂ)
    (hG0 : ∀ bIdx, G bIdx 0 0 = 0)
    (hf : ∀ (acc : Pack4) (fP fN : Fin 96 → ℕ) (bIdx gp gn : ℕ),
      bIdx < N → aIdx ≤ bIdx → acc.Represents B fP fN →
      ∃ gP gN : Fin 96 → ℕ,
        (f acc bIdx gp gn).Represents B gP gN ∧
        ∑ c : Fin N, (((gP ⟨c.1, by omega⟩ : ℤ) - (gN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
          (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
          G bIdx gp gn) :
    ∀ (k bIdx : ℕ) (vP vN : Fin k → ℕ),
      (∀ j, vP j < B) → (∀ j, vN j < B) →
      ∀ (acc : Pack4) (fP fN : Fin 96 → ℕ),
        acc.Represents B fP fN →
        ∃ gP gN : Fin 96 → ℕ,
          (foldBucketPack4 N aIdx B f k bIdx
            (∑ j : Fin k, vP j * B ^ j.1) (∑ j : Fin k, vN j * B ^ j.1) acc).Represents B gP gN ∧
          ∑ c : Fin N, (((gP ⟨c.1, by omega⟩ : ℤ) - (gN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
            (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
            ∑ j : Fin k, if bIdx + j.1 < N ∧ aIdx ≤ bIdx + j.1 then G (bIdx + j.1) (vP j) (vN j) else 0 := by
  intro k
  induction k with
  | zero =>
    intro bIdx vP vN _ _ acc fP fN hacc
    exact ⟨fP, fN, hacc, by simp [foldBucketPack4]⟩
  | succ k ih =>
    intro bIdx vP vN hvP hvN acc fP fN hacc
    let p := ∑ j : Fin (k + 1), vP j * B ^ j.1
    let n := ∑ j : Fin (k + 1), vN j * B ^ j.1
    have hp_split : p = vP 0 + B * ∑ j : Fin k, vP j.succ * B ^ j.1 := by
      dsimp only [p]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.pow_zero, mul_one, Fin.val_succ, Nat.pow_succ']
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hn_split : n = vN 0 + B * ∑ j : Fin k, vN j.succ * B ^ j.1 := by
      dsimp only [n]
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Nat.pow_zero, mul_one, Fin.val_succ, Nat.pow_succ']
      congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hp_mod : p % B = vP 0 := by
      rw [hp_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hvP 0)]
    have hp_div : p / B = ∑ j : Fin k, vP j.succ * B ^ j.1 := by
      rw [hp_split, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hvP 0), zero_add]
    have hn_mod : n % B = vN 0 := by
      rw [hn_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hvN 0)]
    have hn_div : n / B = ∑ j : Fin k, vN j.succ * B ^ j.1 := by
      rw [hn_split, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt (hvN 0), zero_add]
    change ∃ gP gN : Fin 96 → ℕ,
      (foldBucketPack4 N aIdx B f (k + 1) bIdx p n acc).Represents B gP gN ∧ _
    unfold foldBucketPack4
    cases hNb : Nat.ble N bIdx with
    | true =>
      have hge : N ≤ bIdx := Nat.ble_eq.mp hNb
      refine ⟨fP, fN, hacc, ?_⟩
      have hzero : ∑ j : Fin (k + 1),
          (if bIdx + j.1 < N ∧ aIdx ≤ bIdx + j.1 then G (bIdx + j.1) (vP j) (vN j) else 0) = 0 := by
        apply Finset.sum_eq_zero; intro j _
        rw [if_neg (by omega)]
      rw [hzero, add_zero]
    | false =>
      have hltN : bIdx < N := by
        have : ¬ N ≤ bIdx := fun h => by rw [Nat.ble_eq.mpr h] at hNb; exact Bool.noConfusion hNb
        omega
      have hsum_succ :
          ∑ j : Fin (k + 1),
            (if bIdx + j.1 < N ∧ aIdx ≤ bIdx + j.1 then G (bIdx + j.1) (vP j) (vN j) else 0) =
          (if aIdx ≤ bIdx then G bIdx (vP 0) (vN 0) else 0) +
          ∑ j : Fin k,
            (if (bIdx + 1) + j.1 < N ∧ aIdx ≤ (bIdx + 1) + j.1
             then G ((bIdx + 1) + j.1) (vP j.succ) (vN j.succ) else 0) := by
        rw [Fin.sum_univ_succ]
        congr 1
        · simp [hltN]
        · refine Finset.sum_congr rfl fun j _ => ?_
          have hidx : bIdx + j.succ.1 = (bIdx + 1) + j.1 := by simp [Fin.val_succ]; omega
          rw [hidx]
      rw [hsum_succ]
      cases hp0 : Nat.beq p 0 with
      | true =>
        have hp_zero : p = 0 := Nat.beq_eq.mp hp0
        have hvP_all : ∀ j : Fin (k + 1), vP j = 0 := by
          intro j
          have h := poly_extract hB (k + 1) vP hvP j
          change (p / B ^ j.1) % B = vP j at h
          rw [hp_zero, Nat.zero_div, Nat.zero_mod] at h
          exact h.symm
        cases hn0 : Nat.beq n 0 with
        | true =>
          have hn_zero : n = 0 := Nat.beq_eq.mp hn0
          have hvN_all : ∀ j : Fin (k + 1), vN j = 0 := by
            intro j
            have h := poly_extract hB (k + 1) vN hvN j
            change (n / B ^ j.1) % B = vN j at h
            rw [hn_zero, Nat.zero_div, Nat.zero_mod] at h
            exact h.symm
          refine ⟨fP, fN, hacc, ?_⟩
          have hz1 : (if aIdx ≤ bIdx then G bIdx (vP 0) (vN 0) else 0) = 0 := by
            rw [hvP_all 0, hvN_all 0, hG0]; split_ifs <;> rfl
          have hz2 : ∑ j : Fin k,
              (if (bIdx + 1) + j.1 < N ∧ aIdx ≤ (bIdx + 1) + j.1
               then G ((bIdx + 1) + j.1) (vP j.succ) (vN j.succ) else 0) = 0 := by
            apply Finset.sum_eq_zero; intro j _
            rw [hvP_all j.succ, hvN_all j.succ, hG0]; split_ifs <;> rfl
          rw [hz1, hz2, add_zero, add_zero]
        | false =>
          have hp_sum0 : ∑ j : Fin k, vP j.succ * B ^ j.1 = 0 := by
            apply Finset.sum_eq_zero; intro j _; rw [hvP_all j.succ, zero_mul]
          simp only [forceNat_eq, nat_add_eq]
          cases hab : Nat.ble aIdx bIdx with
          | true =>
            have hab' : aIdx ≤ bIdx := Nat.ble_eq.mp hab
            have hmod_n : Nat.mod n B = vN 0 := hn_mod
            have hdiv_n : Nat.div n B = ∑ j : Fin k, vN j.succ * B ^ j.1 := hn_div
            obtain ⟨mP, mN, hmrep, hmsum⟩ := hf acc fP fN bIdx 0 (vN 0) hltN hab' hacc
            obtain ⟨gP, gN, hgrep, hgsum⟩ := ih (bIdx + 1) (fun j => vP j.succ) (fun j => vN j.succ)
              (fun j => hvP j.succ) (fun j => hvN j.succ) _ mP mN hmrep
            rw [hp_sum0] at hgrep
            refine ⟨gP, gN, ?_, ?_⟩
            · dsimp only; rw [hmod_n, hdiv_n]; exact hgrep
            · rw [hgsum, hmsum, if_pos hab', hvP_all 0, add_assoc]
          | false =>
            have hab' : ¬ aIdx ≤ bIdx := fun h => by rw [Nat.ble_eq.mpr h] at hab; exact Bool.noConfusion hab
            have hdiv_n : Nat.div n B = ∑ j : Fin k, vN j.succ * B ^ j.1 := hn_div
            obtain ⟨gP, gN, hgrep, hgsum⟩ := ih (bIdx + 1) (fun j => vP j.succ) (fun j => vN j.succ)
              (fun j => hvP j.succ) (fun j => hvN j.succ) acc fP fN hacc
            rw [hp_sum0] at hgrep
            refine ⟨gP, gN, ?_, ?_⟩
            · dsimp only; rw [hdiv_n]; exact hgrep
            · rw [hgsum, if_neg hab', zero_add]
      | false =>
        simp only [forceNat_eq, nat_add_eq]
        have hdiv_p : Nat.div p B = ∑ j : Fin k, vP j.succ * B ^ j.1 := hp_div
        have hdiv_n : Nat.div n B = ∑ j : Fin k, vN j.succ * B ^ j.1 := hn_div
        cases hab : Nat.ble aIdx bIdx with
        | true =>
          have hab' : aIdx ≤ bIdx := Nat.ble_eq.mp hab
          have hmod_p : Nat.mod p B = vP 0 := hp_mod
          have hmod_n : Nat.mod n B = vN 0 := hn_mod
          rw [hmod_p, hmod_n, hdiv_p, hdiv_n]
          obtain ⟨mP, mN, hmrep, hmsum⟩ := hf acc fP fN bIdx (vP 0) (vN 0) hltN hab' hacc
          obtain ⟨gP, gN, hgrep, hgsum⟩ := ih (bIdx + 1) (fun j => vP j.succ) (fun j => vN j.succ)
            (fun j => hvP j.succ) (fun j => hvN j.succ) _ mP mN hmrep
          refine ⟨gP, gN, hgrep, ?_⟩
          rw [hgsum, hmsum, if_pos hab', add_assoc]
        | false =>
          have hab' : ¬ aIdx ≤ bIdx := fun h => by rw [Nat.ble_eq.mpr h] at hab; exact Bool.noConfusion hab
          rw [hdiv_p, hdiv_n]
          obtain ⟨gP, gN, hgrep, hgsum⟩ := ih (bIdx + 1) (fun j => vP j.succ) (fun j => vN j.succ)
            (fun j => hvP j.succ) (fun j => hvN j.succ) acc fP fN hacc
          refine ⟨gP, gN, hgrep, ?_⟩
          rw [hgsum, if_neg hab', zero_add]

def sumRangePack4 (N : ℕ) (f : ℕ → Bool × Pack4) : ℕ → ℕ → Bool × Pack4
  | 0, lo =>
    match Nat.ble N lo with
    | true => (true, Pack4.zero)
    | false => f lo
  | d + 1, lo =>
    match Nat.ble N lo with
    | true => (true, Pack4.zero)
    | false =>
      let hi := Nat.add lo (Nat.pow 2 d)
      match Nat.ble N hi with
      | true => sumRangePack4 N f d lo
      | false =>
        match sumRangePack4 N f d lo with
        | (false, _) => (false, Pack4.zero)
        | (true, l) =>
          match sumRangePack4 N f d hi with
          | (false, _) => (false, Pack4.zero)
          | (true, r) => (true, l.add r)

lemma sumRangePack4_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℕ) (hN : N ≤ 96) (T : Fin N → Matrix ι ι ℂ)
    (f : ℕ → Bool × Pack4) (g : ℕ → Matrix ι ι ℂ)
    (hg_oob : ∀ i : ℕ, N ≤ i → g i = 0)
    (hf : ∀ i : ℕ, i < N → (f i).1 = true →
      ∃ fP fN : Fin 96 → ℕ,
        (f i).2.Represents B fP fN ∧
        ∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c = g i)
    (d lo : ℕ) :
    (sumRangePack4 N f d lo).1 = true →
    ∃ fP fN : Fin 96 → ℕ,
      (sumRangePack4 N f d lo).2.Represents B fP fN ∧
      ∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
        ∑ k : Fin (2 ^ d), g (lo + k.1) := by
  induction d generalizing lo with
  | zero =>
    intro hok
    unfold sumRangePack4 at hok ⊢
    cases hlo : Nat.ble N lo with
    | true =>
      have hge : N ≤ lo := Nat.ble_eq.mp hlo
      refine ⟨fun _ => 0, fun _ => 0, Pack4.zero_represents B, ?_⟩
      simp [hg_oob lo hge]
    | false =>
      have hlt : lo < N := by
        have : ¬ N ≤ lo := fun h => by rw [Nat.ble_eq.mpr h] at hlo; exact Bool.noConfusion hlo
        omega
      rw [hlo] at hok
      dsimp only at hok ⊢
      obtain ⟨fP, fN, hrep, hsum⟩ := hf lo hlt hok
      exact ⟨fP, fN, hrep, by simpa using hsum⟩
  | succ d ih =>
    intro hok
    unfold sumRangePack4 at hok ⊢
    have hsplit : ∑ k : Fin (2 ^ (d + 1)), g (lo + k.1) =
        (∑ k : Fin (2 ^ d), g (lo + k.1)) + ∑ k : Fin (2 ^ d), g (lo + 2 ^ d + k.1) := by
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have hcast := Fintype.sum_equiv (finCongr hpow)
        (fun k : Fin (2 ^ (d + 1)) => g (lo + k.1))
        (fun k : Fin (2 ^ d + 2 ^ d) => g (lo + k.1))
        (fun _ => rfl)
      rw [hcast, Fin.sum_univ_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [Fin.natAdd, Nat.add_assoc]
    cases hlo : Nat.ble N lo with
    | true =>
      have hge : N ≤ lo := Nat.ble_eq.mp hlo
      refine ⟨fun _ => 0, fun _ => 0, Pack4.zero_represents B, ?_⟩
      have hzero : ∑ k : Fin (2 ^ (d + 1)), g (lo + k.1) = 0 :=
        Finset.sum_eq_zero fun k _ => hg_oob (lo + k.1) (by omega)
      simp [hzero]
    | false =>
      rw [hlo] at hok
      dsimp only at hok ⊢
      cases hhi : Nat.ble N (Nat.add lo (Nat.pow 2 d)) with
      | true =>
        have hge : N ≤ lo + 2 ^ d := Nat.ble_eq.mp hhi
        rw [hhi] at hok
        dsimp only at hok ⊢
        obtain ⟨fP, fN, hrep, hsum⟩ := ih lo hok
        refine ⟨fP, fN, hrep, ?_⟩
        rw [hsplit, hsum]
        have hzero : ∑ k : Fin (2 ^ d), g (lo + 2 ^ d + k.1) = 0 :=
          Finset.sum_eq_zero fun k _ => hg_oob _ (by omega)
        rw [hzero, add_zero]
      | false =>
        rw [hhi] at hok
        dsimp only at hok ⊢
        cases hl : sumRangePack4 N f d lo with
        | mk okl l =>
          rw [hl] at hok
          cases okl with
          | false => exact absurd hok Bool.false_ne_true
          | true =>
            cases hr : sumRangePack4 N f d (Nat.add lo (Nat.pow 2 d)) with
            | mk okr r =>
              rw [hr] at hok
              cases okr with
              | false => exact absurd hok Bool.false_ne_true
              | true =>
                obtain ⟨lP, lN, hlrep, hlsum⟩ := ih lo (by rw [hl])
                obtain ⟨rP, rN, hrrep, hrsum⟩ := ih (lo + 2 ^ d) (by
                  change (sumRangePack4 N f d (Nat.add lo (Nat.pow 2 d))).1 = true
                  rw [hr])
                rw [hl] at hlrep
                have hrrep' : r.Represents B rP rN := by
                  change (sumRangePack4 N f d (Nat.add lo (Nat.pow 2 d))).2.Represents B rP rN at hrrep
                  rw [hr] at hrrep; exact hrrep
                refine ⟨fun i => lP i + rP i, fun i => lN i + rN i,
                  Pack4.add_represents B l r lP lN rP rN hlrep hrrep', ?_⟩
                rw [hsplit, ← hlsum, ← hrsum, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [← add_smul]; congr 1; push_cast; ring


end SymPower

end Entanglement
