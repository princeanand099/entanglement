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
  if h0 : a.1 < 23 then
    have h := verifyCanonRow3_part0 ⟨a.1, h0⟩
    have heq : (⟨a.1 + 0, by omega⟩ : Fin 92) = a := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 46 then
    have h := verifyCanonRow3_part1 ⟨a.1 - 23, by omega⟩
    have heq : (⟨a.1 - 23 + 23, by omega⟩ : Fin 92) = a := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 69 then
    have h := verifyCanonRow3_part2 ⟨a.1 - 46, by omega⟩
    have heq : (⟨a.1 - 46 + 46, by omega⟩ : Fin 92) = a := Fin.ext (by omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_part3 ⟨a.1 - 69, by omega⟩
    have heq : (⟨a.1 - 69 + 69, by omega⟩ : Fin 92) = a := Fin.ext (by omega)
    rw [heq] at h; exact h

private lemma find?_ex_of_any {α : Type*} (l : List α) (p : α → Bool)
    (hex : ∃ r ∈ l, p r = true) :
    ∃ r ∈ l, p r = true ∧ l.find? p = some r := by
  cases hf : l.find? p with
  | none =>
    exfalso
    rcases hex with ⟨r, hr, hp⟩
    have := List.find?_eq_none.mp hf r hr
    rw [hp] at this; exact absurd this (by decide)
  | some r =>
    exact ⟨r, List.mem_of_find?_eq_some hf, List.find?_some hf, rfl⟩

private lemma T3_mul_canon (a b : Fin 92) (hc : isCanonPair3 a b = true) :
    T3 a * T3 b = ((1 / 1296 : ℚ) : ℂ) • intLinComb T3 (mulTable3 a b) := by
  have hrow := verifyCanonRow3_all a
  simp only [verifyCanonRow3, List.all_eq_true, List.mem_finRange, true_implies] at hrow
  have hrow_b := hrow b
  simp only [hc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    List.any_eq_true, beq_iff_eq] at hrow_b
  rcases hrow_b with ⟨⟨hreps_b, hcov⟩, hsum_c⟩
  have horb_eq : ∀ h, orbitOut3With (canonRepsOf a b) a b h = orbitOut3 a b h := fun _ => rfl
  simp only [List.foldl_map, horb_eq] at hsum_c
  have hstep : ∀ h : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      symProj 3 5 * (wbOp (d := 5) (symDual 3) (repPerm3 a) *
        (wbOp (d := 5) (symDual 3) (embedH 3 h.1 h.2) * wbOp (d := 5) (symDual 3) (repPerm3 b))) *
        symProj 3 5 =
      ((5 : ℂ) ^ (orbitOut3 a b (h3Equiv h)).2) •
        (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b (h3Equiv h)).1) * symProj 3 5) := by
    intro h
    let hi := h3Equiv h
    have hex := hcov hi
    have hfind : ∃ r ∈ canonRepsOf a b, inOrbit3 a b r.1 hi = true ∧
        (canonRepsOf a b).find? (fun r => inOrbit3 a b r.1 hi) = some r :=
      find?_ex_of_any (canonRepsOf a b) (fun r => inOrbit3 a b r.1 hi) hex
    rcases hfind with ⟨⟨hRep, c0, L0⟩, hmem, horb, hfeq⟩
    have hout : orbitOut3 a b hi = (c0, L0) := by unfold orbitOut3 orbitOut3With; rw [hfeq]
    rw [hout]
    have hrep_ok := hreps_b (hRep, c0, L0) hmem
    have hbase := symProj_wbOp_mul_of_verifySingleHStep (d := 5) repPerm3 a b c0
      (h3Equiv.symm hRep).1 (h3Equiv.symm hRep).2 L0 hrep_ok
    -- Extract stabilizer elements from `horb`
    simp only [inOrbit3, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at horb
    rcases horb with ⟨rc, hrc_mem, lc, hlc_mem, heq0, heq1⟩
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
    have hp_eq : h = (s3Perm (unpackQuad lc).1 * (h3Equiv.symm hRep).1 * s3Perm (unpackQuad rc).1,
        s3Perm (unpackQuad rc).2.1 * (h3Equiv.symm hRep).2 * s3Perm (unpackQuad lc).2.1) := by
      have hh0 : h.1 = (h3Equiv.symm hi).1 := by simp [hi]
      have hh1 : h.2 = (h3Equiv.symm hi).2 := by simp [hi]
      apply Prod.ext
      · rw [hh0]; simp only [h3Equiv, Equiv.coe_fn_symm_mk]
        rw [s3Perm_mul, s3Perm_mul]; congr 1
        have hassoc : ∀ x y z : Fin 6, s3Mul x (s3Mul y z) = s3Mul (s3Mul x y) z := by decide
        have := hassoc (unpackQuad lc).1 ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1
        rw [← this, heq0]
      · rw [hh1]; simp only [h3Equiv, Equiv.coe_fn_symm_mk]
        rw [s3Perm_mul, s3Perm_mul]; congr 1
        have hassoc : ∀ x y z : Fin 6, s3Mul x (s3Mul y z) = s3Mul (s3Mul x y) z := by decide
        have := hassoc (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩ (unpackQuad lc).2.1
        rw [← this, heq1]
    rw [hp_eq]
    rw [symProj_wbOp_mul_orbit_eq (repPerm3 a) (repPerm3 b)
      (h3Equiv.symm hRep).1 (h3Equiv.symm hRep).2
      (s3Perm (unpackQuad rc).1) (s3Perm (unpackQuad rc).2.1)
      (s3Perm (unpackQuad rc).2.2.1) (s3Perm (unpackQuad rc).2.2.2)
      (s3Perm (unpackQuad lc).1) (s3Perm (unpackQuad lc).2.1)
      (s3Perm (unpackQuad lc).2.2.1) (s3Perm (unpackQuad lc).2.2.2) hr_stab hl_stab]
    exact hbase
  -- Now apply `symOp_mul_eq_sum_H` directly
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
  have hfold_eq : ∀ (l : List (Fin 36)) (init : ℕ),
      (l.foldl (fun acc h =>
        if (orbitOut3 a b h).1 == c then
          acc + (36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ (orbitOut3 a b h).2) / scale3Arr.getD c.1 1
        else acc) init : ℚ) =
      (init : ℚ) + (l.map fun h =>
        if (orbitOut3 a b h).1 = c then
          (36 * scale3 a * scale3 b * (5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c
        else 0).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons h rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      by_cases hEq : (orbitOut3 a b h).1 = c
      · simp only [hEq, beq_self_eq_true, ↓reduceIte, Nat.cast_add]
        have hdvd : scale3Arr.getD c.1 1 ∣
            (36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ (orbitOut3 a b h).2) :=
          dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hsc_dvd c) _) _) _
        have hne : scale3Arr.getD c.1 1 ≠ 0 := by
          have h0 := scale3_ne_zero c; simp only [scale3, Nat.cast_eq_zero] at h0; exact h0
        rw [Nat.cast_div hdvd (by exact_mod_cast hne)]
        simp only [scale3]; push_cast; ring
      · have hbeq : ((orbitOut3 a b h).1 == c) = false := beq_false_of_ne hEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hEq]; ring
  have hc_int : (((List.finRange 36).foldl (fun acc h =>
      if (orbitOut3 a b h).1 == c then
        acc + (36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ (orbitOut3 a b h).2) / scale3Arr.getD c.1 1
      else acc) 0 : ℕ) : ℤ) =
      (mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 == c then p.2 + acc else acc) 0 := hsum_c c
  have hc_q : (((mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 : ℤ) : ℚ) =
      ∑ h : Fin 36,
        if (orbitOut3 a b h).1 = c then
          (36 * scale3 a * scale3 b * (5 : ℚ) ^ (orbitOut3 a b h).2) / scale3 c
        else 0 := by
    have h1 : (mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 = c then p.2 + acc else acc) 0 =
        (mulTable3 a b).foldr (fun p (acc : ℤ) => if p.1 == c then p.2 + acc else acc) 0 := by
      congr 1; funext p acc; simp [beq_iff_eq]
    rw [h1, ← hc_int, Int.cast_natCast, hfold_eq, Nat.cast_zero, zero_add]
    rw [Fin.sum_univ_def]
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
