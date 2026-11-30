/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK2Core
import Entanglement.LowDimK2Ver0
import Entanglement.LowDimK2Ver1
import Entanglement.LowDimK2Ver2
import Entanglement.LowDimK2Ver3

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace LowDimK2

open SymPower

lemma verifyRow2_all (a : Fin 58) : verifyRow2 a = true := by
  if h0 : a.1 < 6 then
    simpa [Nat.sub_add_cancel (by omega : 0 ≤ a.1)] using verifyRow2_0 ⟨a.1 - 0, by omega⟩
  else if h1 : a.1 < 12 then
    simpa [Nat.sub_add_cancel (by omega : 6 ≤ a.1)] using verifyRow2_1 ⟨a.1 - 6, by omega⟩
  else if h2 : a.1 < 18 then
    simpa [Nat.sub_add_cancel (by omega : 12 ≤ a.1)] using verifyRow2_2 ⟨a.1 - 12, by omega⟩
  else if h3 : a.1 < 24 then
    simpa [Nat.sub_add_cancel (by omega : 18 ≤ a.1)] using verifyRow2_3 ⟨a.1 - 18, by omega⟩
  else if h4 : a.1 < 30 then
    simpa [Nat.sub_add_cancel (by omega : 24 ≤ a.1)] using verifyRow2_4 ⟨a.1 - 24, by omega⟩
  else if h5 : a.1 < 36 then
    simpa [Nat.sub_add_cancel (by omega : 30 ≤ a.1)] using verifyRow2_5 ⟨a.1 - 30, by omega⟩
  else if h6 : a.1 < 42 then
    simpa [Nat.sub_add_cancel (by omega : 36 ≤ a.1)] using verifyRow2_6 ⟨a.1 - 36, by omega⟩
  else if h7 : a.1 < 48 then
    simpa [Nat.sub_add_cancel (by omega : 42 ≤ a.1)] using verifyRow2_7 ⟨a.1 - 42, by omega⟩
  else if h8 : a.1 < 54 then
    simpa [Nat.sub_add_cancel (by omega : 48 ≤ a.1)] using verifyRow2_8 ⟨a.1 - 48, by omega⟩
  else
    simpa [Nat.sub_add_cancel (by omega : 54 ≤ a.1)] using verifyRow2_9 ⟨a.1 - 54, by omega⟩

/-- Parametric integer multiplication table for `k = 2` (with `intScale = 1 / 16`). -/
def mulTable2 (d : ℕ) (a b : Fin 58) : List (Fin 58 × ℤ) :=
  let sa := scale2Arr.getD a.1 1
  let sb := scale2Arr.getD b.1 1
  (List.finRange 4).map fun h =>
    let res := hOut2 a b h
    let sc := scale2Arr.getD res.1.1 1
    (res.1, ((4 * sa * sb * (d ^ res.2) / sc : ℕ) : ℤ))

lemma T2_mul (d : ℕ) (a b : Fin 58) :
    T2 d a * T2 d b = ((1 / 16 : ℚ) : ℂ) • intLinComb (T2 d) (mulTable2 d a b) := by
  refine symOp_mul_of_hListNat (by omega) h2Perm scale2 repPerm2
    s2FwdPack s2BwdPack repFwd2Pack repBwd2Pack
    s2FwdPack_eq s2BwdPack_eq repFwd2Pack_eq repBwd2Pack_eq
    scale2_ne_zero a b
    (fun h => (⟨(h2Equiv h).1 / 2, by omega⟩, ⟨(h2Equiv h).1 % 2, by omega⟩))
    (fun h => ⟨congr_arg Prod.fst (h2Equiv.left_inv h), congr_arg Prod.snd (h2Equiv.left_inv h)⟩)
    (fun h => hOut2 a b (h2Equiv h)) (fun h => ?_) (1 / 16) (mulTable2 d a b) (fun c => ?_)
  · have hr := verifyRow2_all a
    simp only [verifyRow2, List.all_eq_true, List.mem_finRange, true_implies] at hr
    exact hr b (h2Equiv h)
  · rw [Fintype.sum_equiv h2Equiv _ (fun i : Fin 4 =>
      if (hOut2 a b i).1 = c then ((d : ℚ) ^ (hOut2 a b i).2) / scale2 c else 0) (fun _ => rfl)]
    have hdiv : ∀ i : Fin 4,
        (scale2Arr.getD (hOut2 a b i).1.1 1) ∣ (4 * scale2Arr.getD a.1 1 * scale2Arr.getD b.1 1) := by
      have hsc_dvd : ∀ x : Fin 58, scale2Arr.getD x.1 1 ∣ 4 := by decide
      intro i
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hsc_dvd (hOut2 a b i).1) _) _
    have hfold : ∀ (l : List (Fin 58 × ℤ)),
        l.foldr (fun (p : Fin 58 × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0 =
        (l.map fun p => if p.1 = c then (p.2 : ℚ) else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons p r ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons, ih]
        split_ifs <;> ring
    rw [hfold]
    have hfr4 : List.finRange 4 = [0, 1, 2, 3] := by decide
    simp only [mulTable2, hfr4, Fin.sum_univ_four, List.map_map, Function.comp_def,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.factorial_two, Nat.cast_ofNat, scale2]
    have hterm : ∀ i : Fin 4,
        ((scale2Arr.getD a.1 1 : ℚ) * (scale2Arr.getD b.1 1 : ℚ) / (2 * 2)) *
          (if (hOut2 a b i).1 = c then ((d : ℚ) ^ (hOut2 a b i).2) / (scale2Arr.getD c.1 1 : ℚ) else 0) =
        (1 / 16 : ℚ) * (if (hOut2 a b i).1 = c then
          (((4 * scale2Arr.getD a.1 1 * scale2Arr.getD b.1 1 * d ^ (hOut2 a b i).2 /
            scale2Arr.getD (hOut2 a b i).1.1 1 : ℕ) : ℤ) : ℚ) else 0) := by
      intro i
      by_cases hEq : (hOut2 a b i).1 = c
      · rw [if_pos hEq, if_pos hEq, ← hEq]
        have hdvd := dvd_mul_of_dvd_left (hdiv i) (d ^ (hOut2 a b i).2)
        have hcast : ((4 * scale2Arr.getD a.1 1 * scale2Arr.getD b.1 1 * d ^ (hOut2 a b i).2 /
            scale2Arr.getD (hOut2 a b i).1.1 1 : ℕ) : ℚ) =
            (4 * (scale2Arr.getD a.1 1 : ℚ) * (scale2Arr.getD b.1 1 : ℚ) * (d : ℚ) ^ (hOut2 a b i).2) /
            (scale2Arr.getD (hOut2 a b i).1.1 1 : ℚ) := by
          have hne : scale2Arr.getD (hOut2 a b i).1.1 1 ≠ 0 :=
            Nat.cast_ne_zero.mp (scale2_ne_zero (hOut2 a b i).1)
          rw [Nat.cast_div hdvd (by exact_mod_cast hne)]
          push_cast; ring
        rw [Int.cast_natCast, hcast]; ring
      · simp [hEq]
    simp only [mul_add, mul_zero, add_zero, ← hterm]; ring

lemma T2_canonical_4 (d : ℕ) :
    symOp 2 d 1 1 = T2 d ⟨57, by omega⟩ ∧
    symOp 2 d 2 (Equiv.swap ⟨0, by omega⟩ ⟨4, by omega⟩) = T2 d ⟨35, by omega⟩ ∧
    symOp 2 d 2 (Equiv.swap ⟨2, by omega⟩ ⟨5, by omega⟩) = T2 d ⟨52, by omega⟩ ∧
    symOp 2 d ((2 : ℚ) ^ 2) (Equiv.swap ⟨0, by omega⟩ ⟨4, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨5, by omega⟩) =
      T2 d ⟨33, by omega⟩ ∧
    symOp 2 d 1 (swap01Perm 2) = T2 d ⟨24, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact symOp_eq_of_checkDoubleCosetEq 1 _ _ (by decide)
  · exact symOp_eq_of_checkDoubleCosetEq 2 _ _ (by decide)
  · exact symOp_eq_of_checkDoubleCosetEq 2 _ _ (by decide)
  · exact symOp_eq_of_checkDoubleCosetEq 4 _ _ (by decide)
  · exact symOp_eq_of_checkDoubleCosetEq 1 _ _ (by decide)

end LowDimK2

end Entanglement
