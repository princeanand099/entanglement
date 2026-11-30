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
    have heq : (⟨a.1 + 0, by omega⟩ : Fin 92) = a := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h1 : a.1 < 28 then
    have h := verifyCanonRow3_part1 ⟨a.1 - 12, by omega⟩
    have heq : (⟨a.1 - 12 + 12, by omega⟩ : Fin 92) = a := Fin.ext (by omega)
    rw [heq] at h; exact h
  else if h2 : a.1 < 43 then
    have h := verifyCanonRow3_part2 ⟨a.1 - 28, by omega⟩
    have heq : (⟨a.1 - 28 + 28, by omega⟩ : Fin 92) = a := Fin.ext (by omega)
    rw [heq] at h; exact h
  else
    have h := verifyCanonRow3_part3 ⟨a.1 - 43, by omega⟩
    have heq : (⟨a.1 - 43 + 43, by omega⟩ : Fin 92) = a := Fin.ext (by omega)
    rw [heq] at h; exact h

private lemma testBit_one_shiftLeft (k i : ℕ) : (1 <<< k).testBit i = decide (k = i) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  by_cases h : k = i <;> simp [h, eq_comm]

private lemma testBit_foldl_lor {α : Type*} (l : List α) (f : α → ℕ) (init i : ℕ) :
    (l.foldl (fun acc x => acc ||| f x) init).testBit i =
    (init.testBit i || l.any (fun x => (f x).testBit i)) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.any_cons, ih, Nat.testBit_lor, Bool.or_assoc]

private lemma testBit_orbitMask3 (a b : Fin 92) (hRep h : Fin 36)
    (hb : (orbitMask3 a b hRep).testBit h.1 = true) :
    ∃ rc ∈ (rStab3Arr.getD a.1 #[]).toList,
      ∃ lc ∈ (lStab3Arr.getD b.1 #[]).toList,
        s3Mul (unpackQuad lc).1 (s3Mul ⟨hRep.1 / 6, by omega⟩ (unpackQuad rc).1) = ⟨h.1 / 6, by omega⟩ ∧
        s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1 = ⟨h.1 % 6, by omega⟩ := by
  unfold orbitMask3 at hb
  dsimp only at hb
  rw [testBit_foldl_lor, Nat.testBit_zero, Bool.false_or] at hb
  simp only [List.any_eq_true] at hb
  rcases hb with ⟨rc, hrc_mem, hinner⟩
  rw [testBit_foldl_lor, Nat.testBit_zero, Bool.false_or] at hinner
  simp only [List.any_eq_true] at hinner
  rcases hinner with ⟨lc, hlc_mem, hbit⟩
  rw [testBit_one_shiftLeft, decide_eq_true_eq] at hbit
  refine ⟨rc, hrc_mem, lc, hlc_mem, ?_, ?_⟩
  · apply Fin.ext
    have hlt := (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1).isLt
    omega
  · apply Fin.ext
    have hlt := (s3Mul (s3Mul (unpackQuad rc).2.1 ⟨hRep.1 % 6, by omega⟩) (unpackQuad lc).2.1).isLt
    omega

private lemma checkOrbitMasks3_disjoint (a b : Fin 92) (acc : ℕ) (l : List ℕ)
    (hchk : checkOrbitMasks3 a b acc l = true) (h : Fin 36) (hacc : acc.testBit h.1 = true) :
    ∀ code ∈ l, (orbitMask3 a b (unpackRep3 code).1).testBit h.1 = false := by
  induction l generalizing acc with
  | nil => intro code hc; cases hc
  | cons code rest ih =>
    simp only [checkOrbitMasks3, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hdisj, _⟩, hrest⟩
    have htb : (acc &&& orbitMask3 a b (unpackRep3 code).1).testBit h.1 = false := by
      rw [hdisj, Nat.testBit_zero]
    rw [Nat.testBit_land, hacc, Bool.true_and] at htb
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hmem
    · exact htb
    · apply ih (acc ||| orbitMask3 a b (unpackRep3 code).1) hrest
      · rw [Nat.testBit_lor, hacc, Bool.true_or]
      · exact hmem

private lemma checkOrbitMasks3_mult (a b : Fin 92) (acc : ℕ) (l : List ℕ)
    (hchk : checkOrbitMasks3 a b acc l = true) :
    ∀ code ∈ l, popcount36 (orbitMask3 a b (unpackRep3 code).1) = (unpackRep3 code).2.2.2 := by
  induction l generalizing acc with
  | nil => intro code hc; cases hc
  | cons code rest ih =>
    simp only [checkOrbitMasks3, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨_, hpop⟩, hrest⟩
    intro c' hc'
    rcases List.mem_cons.mp hc' with rfl | hmem
    · exact hpop
    · exact ih _ hrest c' hmem

private lemma checkOrbitMasks3_find_and_sum (a b : Fin 92) (acc : ℕ) (l : List ℕ)
    (hchk : checkOrbitMasks3 a b acc l = true) (h : Fin 36) (hacc : acc.testBit h.1 = false)
    (F : ℕ → ℚ) :
    ∃ code0 ∈ l,
      (orbitMask3 a b (unpackRep3 code0).1).testBit h.1 = true ∧
      l.find? (fun code => (orbitMask3 a b (unpackRep3 code).1).testBit h.1) = some code0 ∧
      (l.map fun code => if (orbitMask3 a b (unpackRep3 code).1).testBit h.1 = true then F code else 0).sum = F code0 := by
  induction l generalizing acc with
  | nil =>
    simp only [checkOrbitMasks3, beq_iff_eq] at hchk
    have hfull : ∀ x : Fin 36, (68719476735 : ℕ).testBit x.1 = true := by decide
    rw [hchk, hfull h] at hacc
    exact absurd hacc (by decide)
  | cons code rest ih =>
    simp only [checkOrbitMasks3, Bool.and_eq_true, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨hdisj, _⟩, hrest⟩
    cases hm : (orbitMask3 a b (unpackRep3 code).1).testBit h.1 with
    | true =>
      refine ⟨code, List.mem_cons_self, hm, ?_, ?_⟩
      · simp [List.find?_cons, hm]
      · simp only [List.map_cons, List.sum_cons, hm, ↓reduceIte]
        have hzero : (rest.map fun c' =>
            if (orbitMask3 a b (unpackRep3 c').1).testBit h.1 = true then F c' else 0).sum = 0 := by
          apply List.sum_eq_zero
          intro y hy
          rcases List.mem_map.mp hy with ⟨c', hc', rfl⟩
          have hdisj' := checkOrbitMasks3_disjoint a b (acc ||| orbitMask3 a b (unpackRep3 code).1) rest hrest h
            (by rw [Nat.testBit_lor, hm, Bool.or_true]) c' hc'
          simp [hdisj']
        rw [hzero, add_zero]
    | false =>
      have hacc' : (acc ||| orbitMask3 a b (unpackRep3 code).1).testBit h.1 = false := by
        rw [Nat.testBit_lor, hacc, hm]; rfl
      rcases ih (acc ||| orbitMask3 a b (unpackRep3 code).1) hrest hacc' with ⟨code0, hmem, hbit, hfind, hsum⟩
      refine ⟨code0, List.mem_cons_of_mem _ hmem, hbit, ?_, ?_⟩
      · simp [List.find?_cons, hm, hfind]
      · simp only [List.map_cons, List.sum_cons, hm, Bool.false_eq_true, ↓reduceIte, zero_add, hsum]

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

private lemma T3_mul_canon (a b : Fin 92) (hc : isCanonPair3 a b = true) :
    T3 a * T3 b = ((1 / 1296 : ℚ) : ℂ) • intLinComb T3 (mulTable3 a b) := by
  have hrow := verifyCanonRow3_all a
  simp only [verifyCanonRow3, List.all_eq_true, List.mem_finRange, true_implies] at hrow
  have hrow_b := hrow b
  simp only [hc, ↓reduceIte, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at hrow_b
  rcases hrow_b with ⟨⟨hreps_b, hpart_b⟩, hsum_c⟩
  have hstep : ∀ h : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3),
      symProj 3 5 * (wbOp (d := 5) (symDual 3) (repPerm3 a) *
        (wbOp (d := 5) (symDual 3) (embedH 3 h.1 h.2) * wbOp (d := 5) (symDual 3) (repPerm3 b))) *
        symProj 3 5 =
      ((5 : ℂ) ^ (orbitOut3 a b (h3Equiv h)).2) •
        (symProj 3 5 * wbOp (d := 5) (symDual 3) (repPerm3 (orbitOut3 a b (h3Equiv h)).1) * symProj 3 5) := by
    intro h
    let hi := h3Equiv h
    rcases checkOrbitMasks3_find_and_sum a b 0 (canonRepsRaw3 a b).toList hpart_b hi (Nat.testBit_zero _) (fun _ => 0) with
      ⟨code, hcode_mem, hbit, hfind, _⟩
    have hrepCode : orbitRepCode3 a b hi = code := by
      unfold orbitRepCode3; rw [hfind]; rfl
    have hout : orbitOut3 a b hi = ((unpackRep3 code).2.1, (unpackRep3 code).2.2.1) := by
      unfold orbitOut3; rw [hrepCode]
    rw [hout]
    have hrep_ok := hreps_b code hcode_mem
    have hbase := symProj_wbOp_mul_of_verifySingleHStepNat (d := 5) (by omega) s3Perm repPerm3
      s3FwdPack s3BwdPack repFwd3Pack repBwd3Pack
      s3FwdPack_eq s3BwdPack_eq repFwd3Pack_eq repBwd3Pack_eq
      a b (unpackRep3 code).2.1
      ⟨(unpackRep3 code).1.1 / 6, by omega⟩ ⟨(unpackRep3 code).1.1 % 6, by omega⟩
      (unpackRep3 code).2.2.1 hrep_ok
    rcases testBit_orbitMask3 a b (unpackRep3 code).1 hi hbit with ⟨rc, hrc_mem, lc, hlc_mem, heq0, heq1⟩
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
      (l.foldl (fun acc code =>
        let (_, c0, L0, m0) := unpackRep3 code
        if c0 == c then
          acc + m0 * ((36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ L0) / scale3Arr.getD c.1 1)
        else acc) init : ℚ) =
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
        have hne : scale3Arr.getD c.1 1 ≠ 0 := by
          have h0 := scale3_ne_zero c; simp only [scale3, Nat.cast_eq_zero] at h0; exact h0
        rw [Nat.cast_div hdvd (by exact_mod_cast hne)]
        simp only [scale3]; push_cast; ring
      · have hbeq : ((unpackRep3 code).2.1 == c) = false := beq_false_of_ne hEq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hEq, mul_zero]; ring
  have hc_int : (((canonRepsRaw3 a b).toList.foldl (fun acc code =>
      let (_, c0, L0, m0) := unpackRep3 code
      if c0 == c then
        acc + m0 * ((36 * scale3Arr.getD a.1 1 * scale3Arr.getD b.1 1 * 5 ^ L0) / scale3Arr.getD c.1 1)
      else acc) 0 : ℕ) : ℤ) =
      (mulRawCanon3 a b).toList.foldr (fun code (acc : ℤ) =>
        let p := unpackMul3 code
        if p.1 == c then p.2 + acc else acc) 0 := hsum_c c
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
          if (orbitMask3 a b (unpackRep3 code).1).testBit h.1 = true then F code else 0).sum := by
      intro h
      rcases checkOrbitMasks3_find_and_sum a b 0 (canonRepsRaw3 a b).toList hpart_b h (Nat.testBit_zero _) F with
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
      (fun h code => if (orbitMask3 a b (unpackRep3 code).1).testBit h.1 = true then F code else 0)]
    congr 1
    refine List.map_congr_left fun code hcode => ?_
    rw [list_sum_map_ite_const (List.finRange 36)
      (fun h => (orbitMask3 a b (unpackRep3 code).1).testBit h.1) (F code)]
    have hpop := checkOrbitMasks3_mult a b 0 (canonRepsRaw3 a b).toList hpart_b code hcode
    unfold popcount36 at hpop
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
