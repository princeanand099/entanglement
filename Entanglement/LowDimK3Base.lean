/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core
import Entanglement.LowDimK3Ver0
import Entanglement.LowDimK3Ver1
import Entanglement.LowDimK3Ver2
import Entanglement.LowDimK3Ver3

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace LowDimK3

open SymPower

private lemma verifyCanonRow3_all (a : Fin 92) : verifyCanonRow3 a = true := by
  if h0 : a.1 < 12 then
    have h := verifyCanonRow3_part0 ⟨a.1, h0⟩
    have heq : (⟨a.1 + 0, by omega⟩ : Fin 92) = a := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 28 then
    have h := verifyCanonRow3_part1 ⟨a.1 - 12, by omega⟩
    have heq : (⟨a.1 - 12 + 12, by omega⟩ : Fin 92) = a := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 43 then
    have h := verifyCanonRow3_part2 ⟨a.1 - 28, by omega⟩
    have heq : (⟨a.1 - 28 + 28, by omega⟩ : Fin 92) = a := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_part3 ⟨a.1 - 43, by omega⟩
    have heq : (⟨a.1 - 43 + 43, by omega⟩ : Fin 92) = a := Fin.ext (by dsimp only; omega)
    rw [heq] at h; exact h

private lemma getBit36_eq_true (m : ℕ) (i : Fin 36) :
    getBit36 m i.1 = true ↔ (m / 2 ^ i.1) % 2 = 1 := by
  simp only [getBit36, beq_iff_eq]

private lemma getBit36_eq_false (m : ℕ) (i : Fin 36) :
    getBit36 m i.1 = false ↔ (m / 2 ^ i.1) % 2 = 0 := by
  simp only [getBit36, beq_eq_false_iff_ne]
  omega

private lemma div_two_pow_mod_two_add_pow (m t i : ℕ) (h0 : (m / 2 ^ t) % 2 = 0) :
    ((m + 2 ^ t) / 2 ^ i) % 2 = if i = t then 1 else (m / 2 ^ i) % 2 := by
  by_cases hit : i = t
  · subst hit
    rw [if_pos rfl, Nat.add_div_right _ (Nat.two_pow_pos i)]
    omega
  · rw [if_neg hit]
    by_cases hlt : i < t
    · have hpow : 2 ^ t = (2 * 2 ^ (t - i - 1)) * 2 ^ i := by
        have h1 : t = (t - i - 1) + 1 + i := by omega
        conv_lhs => rw [h1, Nat.pow_add, Nat.pow_succ]
        ring
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
      omega
    · have hti : t < i := by omega
      have hpow : 2 ^ i = 2 ^ t * 2 ^ (i - t) := by
        rw [← Nat.pow_add]; congr 1; omega
      have h2pos : 0 < 2 ^ (i - t) := Nat.two_pow_pos _
      have h2dvd : 2 ∣ 2 ^ (i - t) := by
        have : i - t = (i - t - 1) + 1 := by omega
        rw [this, Nat.pow_succ]; exact dvd_mul_left 2 _
      have hr_div : (m % 2 ^ i) / 2 ^ t = (m / 2 ^ t) % 2 ^ (i - t) := by
        have hdm := Nat.div_add_mod m (2 ^ i)
        have h1 : m / 2 ^ t = (m % 2 ^ i) / 2 ^ t + 2 ^ (i - t) * (m / 2 ^ i) := by
          have : m = m % 2 ^ i + 2 ^ t * (2 ^ (i - t) * (m / 2 ^ i)) := by
            rw [← mul_assoc, ← hpow]; omega
          conv_lhs => rw [this]
          rw [Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
        have hlt' : (m % 2 ^ i) / 2 ^ t < 2 ^ (i - t) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t), mul_comm, ← hpow]
          exact Nat.mod_lt m (Nat.two_pow_pos i)
        rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
      have hr_even : ((m % 2 ^ i) / 2 ^ t) % 2 = 0 := by
        rw [hr_div, Nat.mod_mod_of_dvd _ h2dvd]; exact h0
      have hr_lt : (m % 2 ^ i) / 2 ^ t < 2 ^ (i - t) := by
        rw [hr_div]; exact Nat.mod_lt _ h2pos
      have hr_le : (m % 2 ^ i) / 2 ^ t + 1 < 2 ^ (i - t) := by
        rcases h2dvd with ⟨k, hk⟩; omega
      have hrem_lt : m % 2 ^ i + 2 ^ t < 2 ^ i := by
        have hdm := Nat.div_add_mod (m % 2 ^ i) (2 ^ t)
        have hmt := Nat.mod_lt (m % 2 ^ i) (Nat.two_pow_pos t)
        have hmul : 2 ^ t * (m % 2 ^ i / 2 ^ t + 2) ≤ 2 ^ t * 2 ^ (i - t) :=
          Nat.mul_le_mul_left (2 ^ t) (by omega)
        have hlt2 : m % 2 ^ i + 2 ^ t < 2 ^ t * 2 ^ (i - t) := by
          have : 2 ^ t * (m % 2 ^ i / 2 ^ t + 2) = 2 ^ t * (m % 2 ^ i / 2 ^ t) + 2 ^ t + 2 ^ t := by ring
          omega
        rwa [← hpow] at hlt2
      have hdiv_eq : (m + 2 ^ t) / 2 ^ i = m / 2 ^ i := by
        have hdm := Nat.div_add_mod m (2 ^ i)
        have h1 : m + 2 ^ t = (m % 2 ^ i + 2 ^ t) + 2 ^ i * (m / 2 ^ i) := by omega
        rw [h1, Nat.add_mul_div_left _ _ (Nat.two_pow_pos i), Nat.div_eq_of_lt hrem_lt, zero_add]
      rw [hdiv_eq]

private lemma getBit36_setBit36 (m : ℕ) (t i : Fin 36) :
    getBit36 (setBit36 m t.1) i.1 = (getBit36 m i.1 || decide (t = i)) := by
  unfold setBit36
  by_cases h0 : (m / 2 ^ t.1) % 2 = 0
  · simp only [h0, beq_self_eq_true, ↓reduceIte]
    cases hbi : getBit36 m i.1 with
    | true =>
      rw [Bool.true_or, getBit36_eq_true, div_two_pow_mod_two_add_pow m t.1 i.1 h0]
      split_ifs with h
      · rfl
      · exact (getBit36_eq_true m i).mp hbi
    | false =>
      rw [Bool.false_or]
      by_cases hti : t = i
      · subst hti; simp only [decide_true]
        rw [getBit36_eq_true, div_two_pow_mod_two_add_pow m t.1 t.1 h0, if_pos rfl]
      · simp only [hti, decide_false]
        rw [getBit36_eq_false, div_two_pow_mod_two_add_pow m t.1 i.1 h0,
          if_neg (fun heq => hti (Fin.ext heq.symm))]
        exact (getBit36_eq_false m i).mp hbi
  · have h1 : (m / 2 ^ t.1) % 2 = 1 := by omega
    have hneq : ((m / 2 ^ t.1) % 2 == 0) = false := by simp [h1]
    simp only [hneq, Bool.false_eq_true, ↓reduceIte]
    by_cases hti : t = i
    · subst hti; simp only [decide_true, Bool.or_true]
      exact (getBit36_eq_true m t).mpr h1
    · simp only [hti, decide_false, Bool.or_false]

private lemma setBit36_lt (m : ℕ) (t : Fin 36) (hm : m < 2 ^ 36) :
    setBit36 m t.1 < 2 ^ 36 := by
  unfold setBit36
  dsimp only
  split_ifs with h0
  · rw [beq_iff_eq] at h0
    have hpow : 2 ^ 36 = 2 ^ t.1 * 2 ^ (36 - t.1) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2dvd : 2 ∣ 2 ^ (36 - t.1) := by
      have : 36 - t.1 = (36 - t.1 - 1) + 1 := by omega
      rw [this, Nat.pow_succ]; exact dvd_mul_left 2 _
    have hdiv_lt : m / 2 ^ t.1 < 2 ^ (36 - t.1) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos t.1), mul_comm, ← hpow]; exact hm
    have hle : m / 2 ^ t.1 + 1 < 2 ^ (36 - t.1) := by
      rcases h2dvd with ⟨k, hk⟩; omega
    have hdm := Nat.div_add_mod m (2 ^ t.1)
    have hmt := Nat.mod_lt m (Nat.two_pow_pos t.1)
    rw [hpow]
    nlinarith
  · exact hm

private lemma foldl_setBit36_bit {α : Type*} (l : List α) (f : α → Fin 36) (init : ℕ) (i : Fin 36) :
    getBit36 (l.foldl (fun acc x => setBit36 acc (f x).1) init) i.1 =
    (getBit36 init i.1 || l.any (fun x => decide (f x = i))) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih, getBit36_setBit36, Bool.or_assoc]

private lemma foldl_setBit36_lt {α : Type*} (l : List α) (f : α → Fin 36) (init : ℕ)
    (hinit : init < 2 ^ 36) :
    l.foldl (fun acc x => setBit36 acc (f x).1) init < 2 ^ 36 := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih _ (setBit36_lt init (f x) hinit)

private lemma orbitMask3Fast_eq (a b : Fin 92) (hRep : Fin 36) :
    orbitMask3Fast (rStab3Arr.getD a.1 #[]).toList (lStab3Arr.getD b.1 #[]).toList hRep.1 =
    orbitMask3 a b hRep := by
  unfold orbitMask3Fast orbitMask3
  dsimp only
  refine congrFun (congrFun (congrArg List.foldl ?_) 0) _
  funext acc rc
  have hhr0 : s3MulNat (hRep.1 / 6) ((rc / 216) % 6) =
      (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1).1 :=
    s3MulNat_eq ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1
  have hrh1 : s3MulNat ((rc / 36) % 6) (hRep.1 % 6) =
      (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩).1 :=
    s3MulNat_eq (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩
  refine congrFun (congrFun (congrArg List.foldl ?_) acc) _
  funext acc2 lc
  rw [hhr0, hrh1]
  have h1 : s3MulNat ((lc / 216) % 6) (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1).1 =
      (s3Mul (unpackQuad lc).1 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1)).1 :=
    s3MulNat_eq (unpackQuad lc).1 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1)
  have h2 : s3MulNat (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩).1 ((lc / 36) % 6) =
      (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1).1 :=
    s3MulNat_eq (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1
  rw [h1, h2]

private lemma orbitMask3_lt (a b : Fin 92) (hRep : Fin 36) :
    orbitMask3 a b hRep < 2 ^ 36 := by
  unfold orbitMask3
  dsimp only
  have houter : ∀ (rs : List ℕ) (init : ℕ), init < 2 ^ 36 →
      rs.foldl (fun acc rc =>
        let (r0, r1, _, _) := unpackQuad rc
        let hr0 := s3Mul ⟨hRep.1 / 6, by omega⟩ r0
        let rh1 := s3Mul r1 ⟨hRep.1 % 6, by omega⟩
        (lStab3Arr.getD b.1 #[]).toList.foldl (fun acc2 lc =>
          let (l0, l1, _, _) := unpackQuad lc
          let t := (s3Mul l0 hr0).1 * 6 + (s3Mul rh1 l1).1
          setBit36 acc2 t) acc) init < 2 ^ 36 := by
    intro rs
    induction rs with
    | nil => intro init h; exact h
    | cons rc rest ih =>
      intro init hinit
      simp only [List.foldl_cons]
      apply ih
      let f : ℕ → Fin 36 := fun lc =>
        let (l0, l1, _, _) := unpackQuad lc
        ⟨(s3Mul l0 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1)).1 * 6 +
         (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) l1).1, by
          have h1 := (s3Mul l0 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1)).isLt
          have h2 := (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) l1).isLt
          omega⟩
      exact foldl_setBit36_lt (lStab3Arr.getD b.1 #[]).toList f init hinit
  exact houter _ 0 (by decide)

private lemma getBit36_orbitMask3 (a b : Fin 92) (hRep h : Fin 36)
    (hb : getBit36 (orbitMask3 a b hRep) h.1 = true) :
    ∃ rc ∈ (rStab3Arr.getD a.1 #[]).toList,
      ∃ lc ∈ (lStab3Arr.getD b.1 #[]).toList,
        s3Mul (unpackQuad lc).1 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1) = ⟨h.1 / 6, by omega⟩ ∧
        s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1 = ⟨h.1 % 6, by omega⟩ := by
  unfold orbitMask3 at hb
  dsimp only at hb
  have houter : ∀ (rs : List ℕ) (init : ℕ),
      getBit36 (rs.foldl (fun acc rc =>
        let (r0, r1, _, _) := unpackQuad rc
        let hr0 := s3Mul ⟨hRep.1 / 6, by omega⟩ r0
        let rh1 := s3Mul r1 ⟨hRep.1 % 6, by omega⟩
        (lStab3Arr.getD b.1 #[]).toList.foldl (fun acc2 lc =>
          let (l0, l1, _, _) := unpackQuad lc
          let t := (s3Mul l0 hr0).1 * 6 + (s3Mul rh1 l1).1
          setBit36 acc2 t) acc) init) h.1 = true →
      getBit36 init h.1 = true ∨
      ∃ rc ∈ rs, ∃ lc ∈ (lStab3Arr.getD b.1 #[]).toList,
        (s3Mul (unpackQuad lc).1 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1)).1 * 6 +
        (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1).1 = h.1 := by
    intro rs
    induction rs with
    | nil => intro init hbit; exact Or.inl hbit
    | cons rc rest ih =>
      intro init hbit
      simp only [List.foldl_cons] at hbit
      rcases ih _ hbit with hinit' | ⟨rc', hrc', lc, hlc, heq⟩
      · let f : ℕ → Fin 36 := fun lc =>
          let (l0, l1, _, _) := unpackQuad lc
          ⟨(s3Mul l0 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1)).1 * 6 +
           (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) l1).1, by
            have h1 := (s3Mul l0 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1)).isLt
            have h2 := (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) l1).isLt
            omega⟩
        have hstep := foldl_setBit36_bit (lStab3Arr.getD b.1 #[]).toList f init h
        change getBit36 ((lStab3Arr.getD b.1 #[]).toList.foldl (fun acc2 lc => setBit36 acc2 (f lc).1) init) h.1 = true at hinit'
        rw [hstep, Bool.or_eq_true] at hinit'
        rcases hinit' with h0 | hany
        · exact Or.inl h0
        · rw [List.any_eq_true] at hany
          rcases hany with ⟨lc, hlc, hdec⟩
          rw [decide_eq_true_eq] at hdec
          exact Or.inr ⟨rc, List.mem_cons_self, lc, hlc, congr_arg Fin.val hdec⟩
      · exact Or.inr ⟨rc', List.mem_cons_of_mem _ hrc', lc, hlc, heq⟩
  rcases houter _ 0 hb with h0 | ⟨rc, hrc, lc, hlc, heq⟩
  · exfalso
    have hz : getBit36 0 h.1 = false := by
      rw [getBit36_eq_false]; simp
    rw [hz] at h0; exact absurd h0 (by decide)
  · refine ⟨rc, hrc, lc, hlc, ?_, ?_⟩
    · apply Fin.ext
      dsimp only
      have hlt := (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1).isLt
      omega
    · apply Fin.ext
      dsimp only
      have hlt := (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1).isLt
      omega

private lemma div_two_pow_mod_two_add_of_disjoint : ∀ (i a b : ℕ),
    (∀ j, (a / 2 ^ j) % 2 = 1 → (b / 2 ^ j) % 2 = 0) →
    ((a + b) / 2 ^ i) % 2 = (a / 2 ^ i) % 2 + (b / 2 ^ i) % 2 := by
  intro i
  induction i with
  | zero =>
    intro a b h
    have h0 := h 0
    simp only [Nat.pow_zero, Nat.div_one] at h0 ⊢
    omega
  | succ i ih =>
    intro a b h
    have h0 := h 0
    simp only [Nat.pow_zero, Nat.div_one] at h0
    have hdiv2 : (a + b) / 2 = a / 2 + b / 2 := by omega
    have hstep : ∀ x, x / 2 ^ (i + 1) = (x / 2) / 2 ^ i := by
      intro x; rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
    rw [hstep (a + b), hstep a, hstep b, hdiv2]
    apply ih (a / 2) (b / 2)
    intro j hj
    have hj' := h (j + 1)
    simp only [Nat.pow_succ', ← Nat.div_div_eq_div_mul] at hj'
    exact hj' hj

private lemma checkDisjAndCount36Aux_spec :
    ∀ (n acc m cnt : ℕ),
      checkDisjAndCount36Aux acc m n cnt = true →
      (∀ i < n, getBit36 m i = true → getBit36 acc i = false) ∧
      (List.range n).countP (fun i => getBit36 m i) = cnt := by
  intro n
  induction n with
  | zero =>
    intro acc m cnt h
    simp only [checkDisjAndCount36Aux, beq_iff_eq] at h
    exact ⟨fun i hi => by omega, by simp [h]⟩
  | succ n ih =>
    intro acc m cnt h
    unfold checkDisjAndCount36Aux at h
    have hshift : ∀ (x i : ℕ), getBit36 (x / 2) i = getBit36 x (i + 1) := by
      intro x i; simp only [getBit36, Nat.pow_succ', Nat.div_div_eq_div_mul]
    have hrange : (List.range (n + 1)).countP (fun i => getBit36 m i) =
        (if getBit36 m 0 = true then 1 else 0) +
        (List.range n).countP (fun i => getBit36 (m / 2) i) := by
      rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
      have hcomp : (fun i => getBit36 m i) ∘ Nat.succ = fun i => getBit36 (m / 2) i := by
        funext i; exact (hshift m i).symm
      rw [hcomp]
      cases getBit36 m 0 <;> simp [Nat.add_comm]
    by_cases hbm : m % 2 = 1
    · have hbm_t : (m % 2 == 1) = true := by simp [hbm]
      rw [if_pos hbm_t] at h
      by_cases hba : acc % 2 = 1
      · have hba_t : (acc % 2 == 1) = true := by simp [hba]
        rw [if_pos hba_t] at h; exact absurd h (by decide)
      · have hba_f : (acc % 2 == 1) = false := by simp [hba]
        rw [if_neg (by simp [hba_f])] at h
        by_cases hcz : cnt = 0
        · rw [if_pos (by simp [hcz])] at h; exact absurd h (by decide)
        · rw [if_neg (by simp [hcz])] at h
          rcases ih (acc / 2) (m / 2) (cnt - 1) h with ⟨hdisj, hcnt⟩
          have hg0 : getBit36 m 0 = true := by simp [getBit36, hbm]
          have ha0 : getBit36 acc 0 = false := by simp [getBit36, hba]
          refine ⟨fun i hi hmi => ?_, ?_⟩
          · cases i with
            | zero => exact ha0
            | succ j =>
              rw [← hshift acc j]
              exact hdisj j (by omega) (by rw [hshift m j]; exact hmi)
          · simp only [hrange, hg0, ↓reduceIte, hcnt]; omega
    · have hbm_f : (m % 2 == 1) = false := by simp [hbm]
      rw [if_neg (by simp [hbm_f])] at h
      rcases ih (acc / 2) (m / 2) cnt h with ⟨hdisj, hcnt⟩
      have hg0 : getBit36 m 0 = false := by simp [getBit36, hbm]
      refine ⟨fun i hi hmi => ?_, ?_⟩
      · cases i with
        | zero => rw [hg0] at hmi; exact absurd hmi (by decide)
        | succ j =>
          rw [← hshift acc j]
          exact hdisj j (by omega) (by rw [hshift m j]; exact hmi)
      · simp only [hrange, hg0, Bool.false_eq_true, ↓reduceIte, zero_add, hcnt]

private lemma getBit36_add_of_disjoint (acc m : ℕ) (hm : m < 2 ^ 36)
    (hdisj : ∀ i : Fin 36, getBit36 m i.1 = true → getBit36 acc i.1 = false) (i : Fin 36) :
    getBit36 (acc + m) i.1 = (getBit36 acc i.1 || getBit36 m i.1) := by
  have hall : ∀ j, (m / 2 ^ j) % 2 = 1 → (acc / 2 ^ j) % 2 = 0 := by
    intro j hj
    by_cases hj36 : j < 36
    · have := hdisj ⟨j, hj36⟩ ((getBit36_eq_true m ⟨j, hj36⟩).mpr hj)
      exact (getBit36_eq_false acc ⟨j, hj36⟩).mp this
    · have hpow : 2 ^ 36 ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
      have : m / 2 ^ j = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hm hpow)
      rw [this] at hj; omega
  have hsum := div_two_pow_mod_two_add_of_disjoint i.1 m acc hall
  rw [add_comm m acc] at hsum
  cases ha : getBit36 acc i.1 with
  | true =>
    have ha1 := (getBit36_eq_true acc i).mp ha
    have hm0 : (m / 2 ^ i.1) % 2 = 0 := by
      by_contra hne
      have hm1 : (m / 2 ^ i.1) % 2 = 1 := by omega
      have := hall i.1 hm1; omega
    rw [Bool.true_or, getBit36_eq_true, hsum]; omega
  | false =>
    have ha0 := (getBit36_eq_false acc i).mp ha
    rw [Bool.false_or]
    cases hb : getBit36 m i.1 with
    | true =>
      have hm1 := (getBit36_eq_true m i).mp hb
      rw [getBit36_eq_true, hsum]; omega
    | false =>
      have hm0 := (getBit36_eq_false m i).mp hb
      rw [getBit36_eq_false, hsum]; omega

private lemma checkOrbitMasks3_disjoint (a b : Fin 92) (acc : ℕ) (l : List ℕ)
    (hchk : checkOrbitMasks3 a b acc l = true) (h : Fin 36) (hacc : getBit36 acc h.1 = true) :
    ∀ code ∈ l, getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 = false := by
  induction l generalizing acc with
  | nil => intro code hc; cases hc
  | cons code rest ih =>
    simp only [checkOrbitMasks3, checkOrbitMasks3Fast, Bool.and_eq_true] at hchk
    rw [orbitMask3Fast_eq a b (unpackRep3 code).1] at hchk
    rcases hchk with ⟨hstep, hrest⟩
    rcases checkDisjAndCount36Aux_spec 36 acc (orbitMask3 a b (unpackRep3 code).1)
      (unpackRep3 code).2.2.2 hstep with ⟨hdisj, _⟩
    have htb : getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 = false := by
      cases hm : getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 with
      | false => rfl
      | true =>
        have hf := hdisj h.1 h.isLt hm
        rw [hacc] at hf; exact absurd hf (by decide)
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hmem
    · exact htb
    · apply ih (acc + orbitMask3 a b (unpackRep3 code).1) hrest
      · rw [getBit36_add_of_disjoint acc _ (orbitMask3_lt a b _) (fun i hi => hdisj i.1 i.isLt hi) h,
          hacc, Bool.true_or]
      · exact hmem

private lemma checkOrbitMasks3_mult (a b : Fin 92) (acc : ℕ) (l : List ℕ)
    (hchk : checkOrbitMasks3 a b acc l = true) :
    ∀ code ∈ l, (List.finRange 36).countP (fun h => getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1) =
      (unpackRep3 code).2.2.2 := by
  have hfr : (List.finRange 36).map Fin.val = List.range 36 := by decide
  induction l generalizing acc with
  | nil => intro code hc; cases hc
  | cons code rest ih =>
    simp only [checkOrbitMasks3, checkOrbitMasks3Fast, Bool.and_eq_true] at hchk
    rw [orbitMask3Fast_eq a b (unpackRep3 code).1] at hchk
    rcases hchk with ⟨hstep, hrest⟩
    rcases checkDisjAndCount36Aux_spec 36 acc (orbitMask3 a b (unpackRep3 code).1)
      (unpackRep3 code).2.2.2 hstep with ⟨_, hcnt⟩
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hmem
    · have hmap : (List.finRange 36).countP (fun h => getBit36 (orbitMask3 a b (unpackRep3 c').1) h.1) =
          ((List.finRange 36).map Fin.val).countP (fun i => getBit36 (orbitMask3 a b (unpackRep3 c').1) i) := by
        rw [List.countP_map]; rfl
      rw [hmap, hfr, hcnt]
    · exact ih _ hrest c' hmem

private lemma checkOrbitMasks3_find_and_sum (a b : Fin 92) (acc : ℕ) (l : List ℕ)
    (hchk : checkOrbitMasks3 a b acc l = true) (h : Fin 36) (hacc : getBit36 acc h.1 = false)
    (F : ℕ → ℚ) :
    ∃ code0 ∈ l,
      getBit36 (orbitMask3 a b (unpackRep3 code0).1) h.1 = true ∧
      l.find? (fun code => getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1) = some code0 ∧
      (l.map fun code => if getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 = true then F code else 0).sum = F code0 := by
  induction l generalizing acc with
  | nil =>
    simp only [checkOrbitMasks3, checkOrbitMasks3Fast, beq_iff_eq] at hchk
    have hfull : ∀ x : Fin 36, getBit36 68719476735 x.1 = true := by decide
    rw [hchk, hfull h] at hacc
    exact absurd hacc (by decide)
  | cons code rest ih =>
    simp only [checkOrbitMasks3, checkOrbitMasks3Fast, Bool.and_eq_true] at hchk
    rw [orbitMask3Fast_eq a b (unpackRep3 code).1] at hchk
    rcases hchk with ⟨hstep, hrest⟩
    rcases checkDisjAndCount36Aux_spec 36 acc (orbitMask3 a b (unpackRep3 code).1)
      (unpackRep3 code).2.2.2 hstep with ⟨hdisj, _⟩
    cases hm : getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 with
    | true =>
      refine ⟨code, List.mem_cons_self, hm, ?_, ?_⟩
      · simp [List.find?_cons, hm]
      · simp only [List.map_cons, List.sum_cons, hm, ↓reduceIte]
        have hzero : (rest.map fun c' =>
            if getBit36 (orbitMask3 a b (unpackRep3 c').1) h.1 = true then F c' else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          rcases List.mem_map.mp hy with ⟨c', hc', rfl⟩
          have hdisj' := checkOrbitMasks3_disjoint a b (acc + orbitMask3 a b (unpackRep3 code).1) rest hrest h
            (by rw [getBit36_add_of_disjoint acc _ (orbitMask3_lt a b _) (fun i hi => hdisj i.1 i.isLt hi) h,
              hm, Bool.or_true]) c' hc'
          simp [hdisj']
        rw [hzero, add_zero]
    | false =>
      have hacc' : getBit36 (acc + orbitMask3 a b (unpackRep3 code).1) h.1 = false := by
        rw [getBit36_add_of_disjoint acc _ (orbitMask3_lt a b _) (fun i hi => hdisj i.1 i.isLt hi) h,
          hacc, hm]; rfl
      rcases ih (acc + orbitMask3 a b (unpackRep3 code).1) hrest hacc' with ⟨code0, hmem, hbit, hfind, hsum⟩
      refine ⟨code0, List.mem_cons_of_mem _ hmem, hbit, ?_, ?_⟩
      · simp [List.find?_cons, hm, hfind]
      · simp only [List.map_cons, List.sum_cons, hm, Bool.false_eq_true, ↓reduceIte, zero_add, hsum]

private lemma nat_poly_coeff_eq {B : ℕ} (hB : 0 < B) :
    ∀ (n : ℕ) (f g : Fin n → ℕ),
      (∀ i, f i < B) → (∀ i, g i < B) →
      ∑ i : Fin n, f i * B ^ i.1 = ∑ i : Fin n, g i * B ^ i.1 →
      ∀ i : Fin n, f i = g i := by
  intro n
  induction n with
  | zero => intro f g _ _ _ i; exact Fin.elim0 i
  | succ n ih =>
    intro f g hf hg heq i
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at heq
    simp only [Fin.val_zero, Nat.pow_zero, mul_one, Fin.val_succ, Nat.pow_succ'] at heq
    have hmul_sum : ∀ h : Fin n → ℕ,
        ∑ j : Fin n, h j * (B * B ^ j.1) = B * ∑ j : Fin n, h j * B ^ j.1 := by
      intro h; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [hmul_sum, hmul_sum] at heq
    have h0 : f 0 = g 0 := by
      have hmod := congr_arg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hmod
      exact hmod
    have hrest : ∑ j : Fin n, f j.succ * B ^ j.1 = ∑ j : Fin n, g j.succ * B ^ j.1 := by
      have hdiv := congr_arg (· / B) heq
      rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hf 0), Nat.div_eq_of_lt (hg 0), zero_add, zero_add] at hdiv
      exact hdiv
    refine Fin.cases h0 (fun j => ih (fun k => f k.succ) (fun k => g k.succ)
      (fun k => hf k.succ) (fun k => hg k.succ) hrest j) i

private lemma foldl_poly_sum {α : Type*} (l : List α) (idx : α → Fin 92) (val : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + val x * polyBase3 ^ (idx x).1) init =
    init + ∑ c : Fin 92, (l.foldl (fun acc x => if idx x == c then acc + val x else acc) 0) * polyBase3 ^ c.1 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (init + val x * polyBase3 ^ (idx x).1)]
    have hshift : ∀ (l' : List α) (c : Fin 92) (a0 : ℕ),
        l'.foldl (fun acc y => if idx y == c then acc + val y else acc) a0 =
        a0 + l'.foldl (fun acc y => if idx y == c then acc + val y else acc) 0 := by
      intro l' c
      induction l' with
      | nil => intro a0; simp
      | cons y ys ihy =>
        intro a0
        simp only [List.foldl_cons]
        split_ifs
        · rw [ihy (a0 + val y), ihy (0 + val y), zero_add, add_assoc]
        · exact ihy a0
    have hsplit :
        ∑ c : Fin 92, (xs.foldl (fun acc y => if idx y == c then acc + val y else acc)
          (if idx x == c then 0 + val x else 0)) * polyBase3 ^ c.1 =
        val x * polyBase3 ^ (idx x).1 +
        ∑ c : Fin 92, (xs.foldl (fun acc y => if idx y == c then acc + val y else acc) 0) * polyBase3 ^ c.1 := by
      have h1 : ∀ c : Fin 92,
          (xs.foldl (fun acc y => if idx y == c then acc + val y else acc)
            (if idx x == c then 0 + val x else 0)) * polyBase3 ^ c.1 =
          (if idx x = c then val x * polyBase3 ^ c.1 else 0) +
          (xs.foldl (fun acc y => if idx y == c then acc + val y else acc) 0) * polyBase3 ^ c.1 := by
        intro c
        rw [hshift xs c]
        by_cases hEq : idx x = c
        · simp [hEq, add_mul]
        · have hbf : (idx x == c) = false := beq_false_of_ne hEq
          simp [hEq, hbf]
      simp_rw [h1, Finset.sum_add_distrib]
      rw [Finset.sum_ite_eq (Finset.univ : Finset (Fin 92)) (idx x) (fun c => val x * polyBase3 ^ c.1)]
      simp
    rw [hsplit, add_assoc]

private lemma foldl_rhs_nat_eq_foldr_int (muls : List ℕ) (c : Fin 92) (init : ℕ) :
    ((muls.foldl (fun acc code =>
      if (⟨code % 92, Nat.mod_lt _ (by omega)⟩ : Fin 92) == c then acc + code / 92 else acc) init : ℕ) : ℤ) =
    (init : ℤ) + muls.foldr (fun code (acc : ℤ) =>
      let p := unpackMul3 code
      if p.1 == c then p.2 + acc else acc) 0 := by
  induction muls generalizing init with
  | nil => simp
  | cons code rest ih =>
    simp only [List.foldl_cons, List.foldr_cons]
    have hlt : code % 92 < 92 := Nat.mod_lt _ (by omega)
    have hunp : unpackMul3 code = (⟨code % 92, hlt⟩, ((code / 92 : ℕ) : ℤ)) := by
      unfold unpackMul3; simp [hlt]
    rw [hunp]
    split_ifs with hEq
    · rw [ih (init + code / 92), Nat.cast_add]; ring
    · rw [ih init]

private lemma foldl_rhs_le_total (muls : List ℕ) (c : Fin 92) (init1 init2 : ℕ) (hle : init1 ≤ init2) :
    muls.foldl (fun acc code =>
      if (⟨code % 92, Nat.mod_lt _ (by omega)⟩ : Fin 92) == c then acc + code / 92 else acc) init1 ≤
    muls.foldl (fun acc code => acc + code / 92) init2 := by
  induction muls generalizing init1 init2 with
  | nil => exact hle
  | cons code rest ih =>
    simp only [List.foldl_cons]
    split_ifs
    · exact ih _ _ (by omega)
    · exact ih _ _ (by omega)

private lemma foldl_lhs_le_bound (sa sb : ℕ) (hsa : sa ≤ 36) (hsb : sb ≤ 36)
    (reps : List ℕ) (c : Fin 92) (init : ℕ) :
    reps.foldl (fun acc code =>
      let (_, c0, L0, m0) := unpackRep3 code
      if c0 == c then acc + m0 * ((36 * sa * sb * 5 ^ L0) / scale3Arr.getD c.1 1) else acc) init ≤
    init + (reps.map fun code => (unpackRep3 code).2.2.2).sum * (36 * 36 * 36 * 5 ^ 8) := by
  induction reps generalizing init with
  | nil => simp
  | cons code rest ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, add_mul]
    have hL : (unpackRep3 code).2.2.1 ≤ 8 := by
      unfold unpackRep3; dsimp only; omega
    have hpow : 5 ^ (unpackRep3 code).2.2.1 ≤ 5 ^ 8 := Nat.pow_le_pow_right (by omega) hL
    have hterm : (36 * sa * sb * 5 ^ (unpackRep3 code).2.2.1) / scale3Arr.getD c.1 1 ≤ 36 * 36 * 36 * 5 ^ 8 := by
      calc (36 * sa * sb * 5 ^ (unpackRep3 code).2.2.1) / scale3Arr.getD c.1 1
          ≤ 36 * sa * sb * 5 ^ (unpackRep3 code).2.2.1 := Nat.div_le_self _ _
        _ ≤ 36 * 36 * 36 * 5 ^ 8 := by
            have h1 : 36 * sa ≤ 36 * 36 := Nat.mul_le_mul_left 36 hsa
            have h2 : 36 * sa * sb ≤ 36 * 36 * 36 := Nat.mul_le_mul h1 hsb
            exact Nat.mul_le_mul h2 hpow
    split_ifs
    · have hih := ih (init + (unpackRep3 code).2.2.2 * ((36 * sa * sb * 5 ^ (unpackRep3 code).2.2.1) / scale3Arr.getD c.1 1))
      have hm : (unpackRep3 code).2.2.2 * ((36 * sa * sb * 5 ^ (unpackRep3 code).2.2.1) / scale3Arr.getD c.1 1) ≤
          (unpackRep3 code).2.2.2 * (36 * 36 * 36 * 5 ^ 8) := Nat.mul_le_mul_left _ hterm
      exact le_trans hih (by omega)
    · have hih := ih init
      exact le_trans hih (by omega)

private lemma list_sum_map_ite_const {α : Type*} (l : List α) (p : α → Bool) (v : ℚ) :
    (l.map fun x => if p x = true then v else 0).sum = ((l.countP p : ℕ) : ℚ) * v := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
    cases p x <;> simp <;> ring

private lemma list_sum_map_add {α : Type*} (l : List α) (f g : α → ℚ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma checkRepsWit3_spec (p1f p1b pbf pbb : Nat) (l : List Nat) (w : Nat)
    (h : checkRepsWit3 p1f p1b pbf pbb l w = true) :
    ∀ code ∈ l, ∃ wit : Nat,
      let (hRep, c, L, _) := unpackRep3 code
      verifySingleHStepWitNat 3 6 s3FwdPack s3BwdPack p1f p1b pbf pbb
        (repFwd3Nat c.1) (repBwd3Nat c.1) (hRep.1 / 6) (hRep.1 % 6) L wit = true := by
  induction l generalizing w with
  | nil => intro code hc; cases hc
  | cons code rest ih =>
    simp only [checkRepsWit3, Bool.and_eq_true] at h
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hmem
    · exact ⟨w % 1296, h.1⟩
    · exact ih (w / 1296) h.2 c' hmem

private lemma T3_mul_canon (a b : Fin 92) (hc : isCanonPair3 a b = true) :
    T3 a * T3 b = ((1 / 1296 : ℚ) : ℂ) • intLinComb T3 (mulTable3 a b) := by
  have hrow := verifyCanonRow3_all a
  simp only [verifyCanonRow3, List.all_eq_true, List.mem_finRange, true_implies] at hrow
  have hrow_b := hrow b
  simp only [hc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at hrow_b
  rcases hrow_b with ⟨⟨hreps_b, hpart_b⟩, ⟨hbnd_b, hsum_eq⟩⟩
  rw [decide_eq_true_eq] at hbnd_b
  rw [beq_iff_eq] at hsum_eq
  change checkOrbitMasks3 a b 0 (canonRepsRaw3 a b).toList = true at hpart_b
  have hstep : ∀ h : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      symProj 3 5 * (wbOp (d := 5) (symDual 3) (repPerm3 a) *
        (wbOp (d := 5) (symDual 3) (embedH 3 h.1 h.2) * wbOp (d := 5) (symDual 3) (repPerm3 b))) *
        symProj 3 5 =
      ((5 : ℂ) ^ (orbitOut3 a b (h3Equiv h)).2) •
        (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b (h3Equiv h)).1) * symProj 3 5) := by
    intro h
    let hi := h3Equiv h
    have h0b : getBit36 0 hi.1 = false := by rw [getBit36_eq_false]; simp
    rcases checkOrbitMasks3_find_and_sum a b 0 (canonRepsRaw3 a b).toList hpart_b hi h0b (fun _ => 0) with
      ⟨code, hcode_mem, hbit, hfind, _⟩
    have hrepCode : orbitRepCode3 a b hi = code := by
      unfold orbitRepCode3; rw [hfind]; rfl
    have hout : orbitOut3 a b hi = ((unpackRep3 code).2.1, (unpackRep3 code).2.2.1) := by
      unfold orbitOut3; rw [hrepCode]
    rw [hout]
    obtain ⟨wit, hrep_ok⟩ := checkRepsWit3_spec (repFwd3Nat a.1) (repBwd3Nat a.1)
      (repFwd3Nat b.1) (repBwd3Nat b.1) (canonRepsRaw3 a b).toList (canonWitRaw3 a b) hreps_b code hcode_mem
    dsimp only at hrep_ok
    rw [repFwd3Nat_eq a, repBwd3Nat_eq a, repFwd3Nat_eq b, repBwd3Nat_eq b,
      repFwd3Nat_eq (unpackRep3 code).2.1, repBwd3Nat_eq (unpackRep3 code).2.1] at hrep_ok
    have hbase := symProj_wbOp_mul_of_verifySingleHStepWitNat (d := 5) (by omega) (by omega)
      s3Perm repPerm3 s3FwdPack s3BwdPack repFwd3Pack repBwd3Pack
      s3FwdPack_eq s3BwdPack_eq repFwd3Pack_eq repBwd3Pack_eq
      a b (unpackRep3 code).2.1
      ⟨(unpackRep3 code).1.1 / 6, by omega⟩ ⟨(unpackRep3 code).1.1 % 6, by omega⟩
      (unpackRep3 code).2.2.1 wit hrep_ok
    rcases getBit36_orbitMask3 a b (unpackRep3 code).1 hi hbit with ⟨rc, hrc_mem, lc, hlc_mem, heq0, heq1⟩
    have hr_stab : isRStab (repPerm3 a) (s3Perm (unpackQuad rc).1) (s3Perm (unpackQuad rc).2.1)
        (s3Perm (unpackQuad rc).2.2.1) (s3Perm (unpackQuad rc).2.2.2) = true := by
      have hR := rStab3_ok
      simp only [checkRStabAll, List.all_eq_true, List.mem_finRange, true_implies] at hR
      exact hR a rc hrc_mem
    have hl_stab : isLStab (repPerm3 b) (s3Perm (unpackQuad lc).1) (s3Perm (unpackQuad lc).2.1)
        (s3Perm (unpackQuad lc).2.2.1) (s3Perm (unpackQuad lc).2.2.2) = true := by
      have hL := lStab3_ok
      simp only [checkLStabAll, List.all_eq_true, List.mem_finRange, true_implies] at hL
      exact hL b lc hlc_mem
    have hp_eq : h = (s3Perm (unpackQuad lc).1 * (h3Equiv.symm (unpackRep3 code).1).1 * s3Perm (unpackQuad rc).1,
        s3Perm (unpackQuad rc).2.1 * (h3Equiv.symm (unpackRep3 code).1).2 * s3Perm (unpackQuad lc).2.1) := by
      have hh0 : h.1 = (h3Equiv.symm hi).1 := by simp [hi]
      have hh1 : h.2 = (h3Equiv.symm hi).2 := by simp [hi]
      apply Prod.ext
      · rw [hh0]; simp only [h3Equiv, Equiv.coe_fn_symm_mk]
        rw [s3Perm_mul, s3Perm_mul]; congr 1
        have hassoc : ∀ x y z : Fin 6, s3Mul x (s3Mul y z) = s3Mul (s3Mul x y) z := by decide
        have := hassoc (unpackQuad lc).1 ⟨(unpackRep3 code).1.1 / 6, by omega⟩ (unpackQuad rc).1
        rw [← this, heq0]
      · rw [hh1]; simp only [h3Equiv, Equiv.coe_fn_symm_mk]
        rw [s3Perm_mul, s3Perm_mul]; congr 1
        exact heq1.symm
    rw [hp_eq]
    rw [symProj_wbOp_mul_orbit_eq (repPerm3 a) (repPerm3 b)
      (h3Equiv.symm (unpackRep3 code).1).1 (h3Equiv.symm (unpackRep3 code).1).2
      (s3Perm (unpackQuad rc).1) (s3Perm (unpackQuad rc).2.1)
      (s3Perm (unpackQuad rc).2.2.1) (s3Perm (unpackQuad rc).2.2.2)
      (s3Perm (unpackQuad lc).1) (s3Perm (unpackQuad lc).2.1)
      (s3Perm (unpackQuad lc).2.2.1) (s3Perm (unpackQuad lc).2.2.2) hr_stab hl_stab]
    exact hbase
  have hmul := symOp_mul_eq_sum_H (k := 3) (d := 5) (scale3 a) (scale3 b) (repPerm3 a) (repPerm3 b)
  simp only [T3] at hmul ⊢
  rw [hmul]
  simp_rw [hstep]
  have hre :
      ∑ h : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
        ((5 : ℂ) ^ (orbitOut3 a b (h3Equiv h)).2) •
          (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b (h3Equiv h)).1) * symProj 3 5) =
      ∑ c : Fin 92,
        ((∑ h : Fin 36,
          if (orbitOut3 a b h).1 = c then ((5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c else 0 : ℚ) : ℂ) •
          symOp 3 5 (scale3 c) (repPerm3 c) := by
    rw [Fintype.sum_equiv h3Equiv _ (fun h : Fin 36 =>
      ((5 : ℂ) ^ (orbitOut3 a b h).2) •
        (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b h).1) * symProj 3 5)) (fun _ => rfl)]
    have hsplit : ∀ h : Fin 36,
        ((5 : ℂ) ^ (orbitOut3 a b h).2) •
          (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b h).1) * symProj 3 5) =
        ∑ c : Fin 92,
          (((if (orbitOut3 a b h).1 = c then ((5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c else 0 : ℚ)) : ℂ) •
            symOp 3 5 (scale3 c) (repPerm3 c) := by
      intro h
      rw [Finset.sum_eq_single (orbitOut3 a b h).1]
      · simp only [↓reduceIte, symOp, smul_smul]
        congr 1
        have hsc : ((scale3 (orbitOut3 a b h).1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast scale3_ne_zero _
        push_cast; field_simp [hsc]
      · intro c _ hc; simp [Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Rat.cast_sum, Finset.sum_smul]
  rw [hre, Finset.smul_sum]
  have hlin : intLinComb T3 (mulTable3 a b) =
      ∑ c : Fin 92,
        (((mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 : ℤ) : ℂ) • T3 c := by
    induction (mulTable3 a b) with
    | nil => simp [intLinComb]
    | cons p rest ih =>
      rcases p with ⟨c0, m0⟩
      simp only [intLinComb, List.foldr_cons] at ih ⊢
      rw [ih]
      have hs : ((m0 : ℤ) : ℂ) • T3 c0 =
          ∑ c : Fin 92, (if c0 = c then ((m0 : ℤ) : ℂ) else 0) • T3 c := by
        rw [Finset.sum_eq_single c0]; · simp
        · intro c _ hc; simp [Ne.symm hc]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : c0 = c
      · subst h; simp only [↓reduceIte, ← add_smul]; congr 1; push_cast; ring
      · simp [h]
  rw [hlin, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [T3, smul_smul]
  congr 1
  have hsc_dvd : ∀ x : Fin 92, scale3Arr.getD x.1 1 ∣ 36 := by decide
  have hfold_eq : ∀ (l : List ℕ) (init : ℕ),
      ((l.foldl (fun acc code =>
        let (_, c0, L0, m0) := unpackRep3 code
        if c0 == c then
          acc + m0 * ((36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ L0) / scale3Arr.getD c.1 1)
        else acc) init : ℕ) : ℚ) =
      (init : ℚ) + (l.map fun code =>
        let (_, c0, L0, m0) := unpackRep3 code
        (m0 : ℚ) * (if c0 = c then
          (36 * scale3 a * scale3 b * (5 : ℚ) ^ L0) / scale3 c
        else 0)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons code rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases hEq : (unpackRep3 code).2.1 = c
      · simp only [hEq, beq_self_eq_true, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
        have hdvd : scale3Arr.getD c.1 1 ∣
            (36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ (unpackRep3 code).2.2.1) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hsc_dvd c) _) _) _
        have hne : scale3Arr.getD c.1 1 ≠ 0 :=
          Nat.cast_ne_zero.mp (scale3_ne_zero c)
        rw [Nat.cast_div hdvd (by exact_mod_cast hne)]
        simp only [scale3]; push_cast; ring
      · have hbeq : ((unpackRep3 code).2.1 == c) = false := beq_false_of_ne hEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hEq, mul_zero]; ring
  have hmult_sum : ((canonRepsRaw3 a b).toList.map fun code => (unpackRep3 code).2.2.2).sum = 36 := by
    have hq36 : (((canonRepsRaw3 a b).toList.map fun code => (unpackRep3 code).2.2.2).sum : ℚ) = 36 := by
      have hterm1 : ∀ h : Fin 36,
          (1 : ℚ) = ((canonRepsRaw3 a b).toList.map fun code =>
            if getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 = true then (1 : ℚ) else 0).sum := by
        intro h
        have h0b : getBit36 0 h.1 = false := by rw [getBit36_eq_false]; simp
        rcases checkOrbitMasks3_find_and_sum a b 0 (canonRepsRaw3 a b).toList hpart_b h h0b (fun _ => 1) with
          ⟨_, _, _, _, hsum⟩
        exact hsum.symm
      have h36 : (36 : ℚ) = ∑ h : Fin 36,
          ((canonRepsRaw3 a b).toList.map fun code =>
            if getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 = true then (1 : ℚ) else 0).sum := by
        calc (36 : ℚ) = ∑ _h : Fin 36, (1 : ℚ) := by norm_num
          _ = _ := Finset.sum_congr rfl fun h _ => hterm1 h
      rw [h36, Fin.sum_univ_def]
      have hswap1 : ∀ (rs : List ℕ) (G : Fin 36 → ℕ → ℚ),
          ((List.finRange 36).map fun h => (rs.map fun r => G h r).sum).sum =
          (rs.map fun r => ((List.finRange 36).map fun h => G h r).sum).sum := by
        intro rs G
        induction rs with
        | nil => simp
        | cons x xs ih => simp only [List.map_cons, List.sum_cons, list_sum_map_add, ih]
      rw [hswap1]
      rw [Nat.cast_list_sum, List.map_map]
      congr 1
      refine List.map_congr_left fun code hcode => ?_
      rw [list_sum_map_ite_const (List.finRange 36)
        (fun h => getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1) 1,
        checkOrbitMasks3_mult a b 0 (canonRepsRaw3 a b).toList hpart_b code hcode]
      simp
    exact_mod_cast hq36
  have hc_int : (((canonRepsRaw3 a b).toList.foldl (fun acc code =>
      let (_, c0, L0, m0) := unpackRep3 code
      if c0 == c then
        acc + m0 * ((36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ L0) / scale3Arr.getD c.1 1)
      else acc) 0 : ℕ) : ℤ) =
      (mulRawCanon3 a b).toList.foldr (fun code (acc : ℤ) =>
        let p := unpackMul3 code
        if p.1 == c then p.2 + acc else acc) 0 := by
    have hsc_le : ∀ x : Fin 92, scale3Arr.getD x.1 1 ≤ 36 := by decide
    have hlhs_poly : accumLhs3 (scale3Nat a.1) (scale3Nat b.1) (canonRepsRaw3 a b).toList =
        ∑ d : Fin 92,
          ((canonRepsRaw3 a b).toList.foldl (fun acc code =>
            let (_, c0, L0, m0) := unpackRep3 code
            if c0 == d then
              acc + m0 * ((36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ L0) / scale3Arr.getD d.1 1)
            else acc) 0) * polyBase3 ^ d.1 := by
      unfold accumLhs3
      rw [scale3Nat_eq a, scale3Nat_eq b]
      have hf := foldl_poly_sum (canonRepsRaw3 a b).toList
        (fun code => (unpackRep3 code).2.1)
        (fun code =>
          let (_, c0, L0, m0) := unpackRep3 code
          m0 * ((36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ L0) / scale3Arr.getD c0.1 1)) 0
      have hfn : (canonRepsRaw3 a b).toList.foldl (fun acc code =>
          let (_, c0, L0, m0) := unpackRep3 code
          let sc := scale3Nat c0.1
          let v := m0 * ((36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ L0) / sc)
          acc + v * polyBase3 ^ c0.1) 0 =
          (canonRepsRaw3 a b).toList.foldl (fun acc code =>
            acc + (let (_, c0, L0, m0) := unpackRep3 code
              m0 * ((36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ L0) / scale3Arr.getD c0.1 1)) *
              polyBase3 ^ (unpackRep3 code).2.1.1) 0 := by
        refine congrFun (congrFun (congrArg List.foldl ?_) 0) _
        funext acc code; dsimp only; rw [scale3Nat_eq (unpackRep3 code).2.1]
      rw [hfn, hf, zero_add]
      refine Finset.sum_congr rfl fun d _ => ?_
      congr 1
      refine congrFun (congrFun (congrArg List.foldl ?_) 0) _
      funext acc code; dsimp only
      by_cases hEq : (unpackRep3 code).2.1 = d
      · simp [hEq]
      · have hbf : ((unpackRep3 code).2.1 == d) = false := beq_false_of_ne hEq
        simp [hbf]
    have hrhs_poly : accumRhs3 (mulRawCanon3 a b).toList =
        ∑ d : Fin 92,
          ((mulRawCanon3 a b).toList.foldl (fun acc code =>
            if (⟨code % 92, Nat.mod_lt _ (by omega)⟩ : Fin 92) == d then acc + code / 92 else acc) 0) *
          polyBase3 ^ d.1 := by
      unfold accumRhs3
      have hf := foldl_poly_sum (mulRawCanon3 a b).toList
        (fun code => (⟨code % 92, Nat.mod_lt _ (by omega)⟩ : Fin 92))
        (fun code => code / 92) 0
      simpa using hf
    rw [hlhs_poly, hrhs_poly] at hsum_eq
    have hcoeff := nat_poly_coeff_eq (B := polyBase3) (by decide) 92 _ _
      (fun d => by
        have hle := foldl_lhs_le_bound (scale3Arr.getD a.1 1) (scale3Arr.getD b.1 1)
          (hsc_le a) (hsc_le b) (canonRepsRaw3 a b).toList d 0
        rw [hmult_sum, zero_add] at hle
        exact lt_of_le_of_lt hle (by decide))
      (fun d => lt_of_le_of_lt (foldl_rhs_le_total (mulRawCanon3 a b).toList d 0 0 (le_refl 0)) hbnd_b)
      hsum_eq c
    rw [hcoeff]
    have hr := foldl_rhs_nat_eq_foldr_int (mulRawCanon3 a b).toList c 0
    rw [hr, Nat.cast_zero, zero_add]
  let F : ℕ → ℚ := fun code =>
    let (_, c0, L0, _) := unpackRep3 code
    if c0 = c then (36 * scale3 a * scale3 b * (5 : ℚ) ^ L0) / scale3 c else 0
  have hpart_sum :
      ∑ h : Fin 36, F (orbitRepCode3 a b h) =
      ((canonRepsRaw3 a b).toList.map fun code =>
        ((unpackRep3 code).2.2.2 : ℚ) * F code).sum := by
    have hterm : ∀ h : Fin 36,
        F (orbitRepCode3 a b h) =
        ((canonRepsRaw3 a b).toList.map fun code =>
          if getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 = true then F code else 0).sum := by
      intro h
      have h0b : getBit36 0 h.1 = false := by rw [getBit36_eq_false]; simp
      rcases checkOrbitMasks3_find_and_sum a b 0 (canonRepsRaw3 a b).toList hpart_b h h0b F with
        ⟨code0, _, _, hfind, hsum⟩
      have hrc : orbitRepCode3 a b h = code0 := by unfold orbitRepCode3; rw [hfind]; rfl
      rw [hrc, hsum]
    simp_rw [hterm, Fin.sum_univ_def]
    have hswap : ∀ (rs : List ℕ) (G : Fin 36 → ℕ → ℚ),
        ((List.finRange 36).map fun h => (rs.map fun r => G h r).sum).sum =
        (rs.map fun r => ((List.finRange 36).map fun h => G h r).sum).sum := by
      intro rs G
      induction rs with
      | nil => simp
      | cons x xs ih => simp only [List.map_cons, List.sum_cons, list_sum_map_add, ih]
    rw [hswap (canonRepsRaw3 a b).toList
      (fun h code => if getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1 = true then F code else 0)]
    congr 1
    refine List.map_congr_left fun code hcode => ?_
    rw [list_sum_map_ite_const (List.finRange 36)
      (fun h => getBit36 (orbitMask3 a b (unpackRep3 code).1) h.1) (F code)]
    have hpop := checkOrbitMasks3_mult a b 0 (canonRepsRaw3 a b).toList hpart_b code hcode
    rw [hpop]
  have hc_q : (((mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 : ℤ) : ℚ) =
      ∑ h : Fin 36,
        if (orbitOut3 a b h).1 = c then
          (36 * scale3 a * scale3 b * (5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c
        else 0 := by
    have hfold_ml : (mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 =
        (mulRawCanon3 a b).toList.foldr (fun code (acc : ℤ) =>
          let p := unpackMul3 code
          if p.1 == c then p.2 + acc else acc) 0 := by
      simp only [mulTable3, hc, ↓reduceIte, List.foldr_map]
      congr 1; funext code acc; simp [beq_iff_eq]
    rw [hfold_ml, ← hc_int, Int.cast_natCast, hfold_eq, Nat.cast_zero, zero_add]
    exact hpart_sum.symm
  have hq :
      ((scale3 a * scale3 b / ((Nat.factorial 3 : ℚ) * (Nat.factorial 3 : ℚ))) *
        ∑ h : Fin 36, if (orbitOut3 a b h).1 = c then ((5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c else 0) =
      (1 / 1296 : ℚ) * (((mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 : ℤ) : ℚ) := by
    rw [hc_q, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    by_cases hEq : (orbitOut3 a b h).1 = c
    · simp only [hEq, ↓reduceIte, show Nat.factorial 3 = 6 by decide, Nat.cast_ofNat]; ring
    · simp [hEq]
  have hqc := congr_arg (fun q : ℚ => (q : ℂ)) hq
  simpa [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_sum] using hqc

lemma T3_mul (a b : Fin 92) :
    T3 a * T3 b = ((1 / 1296 : ℚ) : ℂ) • intLinComb T3 (mulTable3 a b) := by
  by_cases hc : isCanonPair3 a b = true
  · exact T3_mul_canon a b hc
  · have hadj_inv : ∀ x : Fin 92, adj3 (adj3 x) = x := by decide
    have hcanon_sym : isCanonPair3 (adj3 b) (adj3 a) = true := by
      simp only [isCanonPair3, decide_eq_true_eq, hadj_inv] at hc ⊢; omega
    have hmul_sym := T3_mul_canon (adj3 b) (adj3 a) hcanon_sym
    have hlhs : T3 a * T3 b = (T3 (adj3 b) * T3 (adj3 a))ᴴ := by
      rw [Matrix.conjTranspose_mul, T3_adj, T3_adj, hadj_inv, hadj_inv]
    rw [hlhs, hmul_sym, Matrix.conjTranspose_smul]
    have hstar : star (((1 / 1296 : ℚ) : ℂ)) = ((1 / 1296 : ℚ) : ℂ) := by
      simp only [Complex.star_def, map_ratCast]
    rw [hstar]
    congr 1
    have hmt : mulTable3 a b = (mulTable3 (adj3 b) (adj3 a)).map fun p => (adj3 p.1, p.2) := by
      simp only [mulTable3, hc, hcanon_sym, Bool.false_eq_true, ↓reduceIte]
    rw [hmt]
    induction (mulTable3 (adj3 b) (adj3 a)) with
    | nil => simp [intLinComb]
    | cons p rest ih =>
      simp only [intLinComb] at ih ⊢
      simp only [List.map_cons, List.foldr_cons, Matrix.conjTranspose_add,
        Matrix.conjTranspose_smul, ih, T3_adj, Complex.star_def, map_intCast]

lemma T3_canonical_4 :
    symOp 3 5 1 1 = T3 ⟨91, by omega⟩ ∧
    symOp 3 5 3 (Equiv.swap ⟨0, by omega⟩ ⟨6, by omega⟩) = T3 ⟨68, by omega⟩ ∧
    symOp 3 5 3 (Equiv.swap ⟨3, by omega⟩ ⟨7, by omega⟩) = T3 ⟨86, by omega⟩ ∧
    symOp 3 5 ((3 : ℚ) ^ 2) (Equiv.swap ⟨0, by omega⟩ ⟨6, by omega⟩ * Equiv.swap ⟨3, by omega⟩ ⟨7, by omega⟩) =
      T3 ⟨66, by omega⟩ ∧
    symOp 3 5 1 (swap01Perm 3) = T3 ⟨24, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact symOp3_eq_of_checkDoubleCosetEq 1 _ _ (by decide)
  · exact symOp3_eq_of_checkDoubleCosetEq 3 _ _ (by decide)
  · exact symOp3_eq_of_checkDoubleCosetEq 3 _ _ (by decide)
  · exact symOp3_eq_of_checkDoubleCosetEq 9 _ _ (by decide)
  · exact symOp3_eq_of_checkDoubleCosetEq 1 _ _ (by decide)

end LowDimK3

end Entanglement
