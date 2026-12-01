/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerSOS

open scoped BigOperators

namespace Entanglement

namespace SymPower

/-- Pure-integer affine annihilation checker: given a common denominator `D > 0` such that
`∀ a, (targetND a).2 ∣ D`, verifies `∀ c, ∑ a, target a * (mulTable a swapIdx)_c = 0`
in pure `ℤ` arithmetic with zero `ℚ` / `Nat.gcd` kernel reduction. -/
def checkAffInt {N : ℕ} (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (swapIdx : Fin N) (D : ℕ) (targetND : Fin N → ℤ × ℕ) : Bool :=
  (List.finRange N).all fun c =>
    (List.finRange N).foldl (fun acc a =>
      let q := targetND a
      let mult := (mulTable a swapIdx).foldl (fun s p => if p.1 == c then s + p.2 else s) 0
      acc + q.1 * ((D / q.2 : ℕ) : ℤ) * mult) 0 == 0

private lemma foldl_int_eq_foldr_rat {N : ℕ} (l : List (Fin N × ℤ)) (c : Fin N) :
    ((l.foldl (fun s (p : Fin N × ℤ) => if p.1 == c then s + p.2 else s) 0 : ℤ) : ℚ) =
    l.foldr (fun (p : Fin N × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0 := by
  have hgen : ∀ (l : List (Fin N × ℤ)) (init : ℤ),
      ((l.foldl (fun s (p : Fin N × ℤ) => if p.1 == c then s + p.2 else s) init : ℤ) : ℚ) =
      (init : ℚ) + l.foldr (fun (p : Fin N × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons p rest ih =>
      intro init
      simp only [List.foldl_cons, List.foldr_cons, ih]
      by_cases hpc : p.1 = c
      · rw [if_pos (beq_iff_eq.mpr hpc), if_pos hpc, Int.cast_add]; ring
      · rw [if_neg (by simp [beq_iff_eq, hpc]), if_neg hpc]
  simpa using hgen l 0

private lemma foldl_finRange_eq_sum {N : ℕ} (f : Fin N → ℤ) :
    (List.finRange N).foldl (fun acc a => acc + f a) 0 = ∑ a : Fin N, f a := by
  have hgen : ∀ (l : List (Fin N)) (init : ℤ),
      l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
      ring
  rw [hgen, zero_add]
  have hnodup : (List.finRange N).Nodup := List.nodup_finRange N
  have huniv : (List.finRange N).toFinset = Finset.univ := by
    ext x; simp [List.mem_finRange]
  rw [← huniv, List.sum_toFinset _ hnodup]

theorem haff_of_checkAffInt {N : ℕ}
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (swapIdx : Fin N) (D : ℕ) (hD : 0 < D)
    (targetND : Fin N → ℤ × ℕ)
    (hdvd : ∀ a : Fin N, (targetND a).2 ∣ D)
    (hpos : ∀ a : Fin N, 0 < (targetND a).2)
    (target : Fin N → ℚ)
    (htarget : ∀ a : Fin N, target a = ((targetND a).1 : ℚ) / ((targetND a).2 : ℚ))
    (hchk : checkAffInt mulTable swapIdx D targetND = true) :
    ∀ c : Fin N,
      ∑ a : Fin N, target a *
        ((mulTable a swapIdx).foldr
          (fun (p : Fin N × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0) = 0 := by
  intro c
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  apply mul_left_cancel₀ hD_ne
  rw [mul_zero, Finset.mul_sum]
  have hterm : ∀ a : Fin N,
      (D : ℚ) * (target a *
        ((mulTable a swapIdx).foldr
          (fun (p : Fin N × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0)) =
      (((targetND a).1 * ((D / (targetND a).2 : ℕ) : ℤ) *
        ((mulTable a swapIdx).foldl (fun s (p : Fin N × ℤ) => if p.1 == c then s + p.2 else s) 0) : ℤ) : ℚ) := by
    intro a
    rw [htarget a, ← foldl_int_eq_foldr_rat, Int.cast_mul, Int.cast_mul, Int.cast_natCast]
    have hq_ne : ((targetND a).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos a).ne'
    have hdiv : ((D / (targetND a).2 : ℕ) : ℚ) * ((targetND a).2 : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hdvd a)
    have h1 : (D : ℚ) * (((targetND a).1 : ℚ) / ((targetND a).2 : ℚ)) =
        ((targetND a).1 : ℚ) * ((D / (targetND a).2 : ℕ) : ℚ) := by
      rw [← hdiv]
      field_simp [hq_ne]
    rw [← mul_assoc, h1]
  simp_rw [hterm]
  rw [← Int.cast_sum]
  have hzero_int :
      ∑ a : Fin N, (targetND a).1 * ((D / (targetND a).2 : ℕ) : ℤ) *
        ((mulTable a swapIdx).foldl (fun s (p : Fin N × ℤ) => if p.1 == c then s + p.2 else s) 0) = 0 := by
    rw [← foldl_finRange_eq_sum]
    unfold checkAffInt at hchk
    rw [List.all_eq_true] at hchk
    have hc := hchk c (List.mem_finRange c)
    exact beq_iff_eq.mp hc
  rw [hzero_int, Int.cast_zero]

end SymPower

end Entanglement
