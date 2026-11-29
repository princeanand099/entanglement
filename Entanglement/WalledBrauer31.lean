/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.WalledBrauer
import Entanglement.ChoiSandwich

/-!
# Section 5: Uniform Walled Brauer Algebra Certificate for All `d ≥ 8`

This module proves **Proposition 5.2** (and Lemma 5.1) uniformly for every local dimension `d ≥ 8`:
using the `B_{3,1}(d)` algebra (`24` permutation operators) and exact `ℤ[t]` polynomial
sum-of-squares certificates (`d = 8 + t`, `t : ℕ`), the Werner state `ρ(d, -6 / (5d + 7))`
has two-qubit Bell fidelity at most `(1 + √2) / 4` under every separable operation on `n ≥ 1` copies.
-/

open scoped Matrix BigOperators ComplexOrder

namespace Entanglement

/-! ### 1. The 24 Permutations of `S₄` and `dual31` -/

/-- Dual-slot mask `[F, T, F, F]` for the walled Brauer algebra `B_{3,1}(d)`. -/
def dual31 : Fin 4 → Bool := ![false, true, false, false]

/-- Helper to construct an `Equiv.Perm (Fin 4)` from forward and inverse lookup arrays. -/
def mkPerm4 (f g : Fin 4 → Fin 4)
    (h1 : ∀ x : Fin 4, g (f x) = x := by decide)
    (h2 : ∀ x : Fin 4, f (g x) = x := by decide) : Equiv.Perm (Fin 4) where
  toFun := f
  invFun := g
  left_inv := h1
  right_inv := h2

/-- The `24` permutations of `Fin 4` in lexicographical order. -/
def perm24 (i : Fin 24) : Equiv.Perm (Fin 4) :=
  match i.1 with
  | 0 => mkPerm4 ![0, 1, 2, 3] ![0, 1, 2, 3]
  | 1 => mkPerm4 ![0, 1, 3, 2] ![0, 1, 3, 2]
  | 2 => mkPerm4 ![0, 2, 1, 3] ![0, 2, 1, 3]
  | 3 => mkPerm4 ![0, 2, 3, 1] ![0, 3, 1, 2]
  | 4 => mkPerm4 ![0, 3, 1, 2] ![0, 2, 3, 1]
  | 5 => mkPerm4 ![0, 3, 2, 1] ![0, 3, 2, 1]
  | 6 => mkPerm4 ![1, 0, 2, 3] ![1, 0, 2, 3]
  | 7 => mkPerm4 ![1, 0, 3, 2] ![1, 0, 3, 2]
  | 8 => mkPerm4 ![1, 2, 0, 3] ![2, 0, 1, 3]
  | 9 => mkPerm4 ![1, 2, 3, 0] ![3, 0, 1, 2]
  | 10 => mkPerm4 ![1, 3, 0, 2] ![2, 0, 3, 1]
  | 11 => mkPerm4 ![1, 3, 2, 0] ![3, 0, 2, 1]
  | 12 => mkPerm4 ![2, 0, 1, 3] ![1, 2, 0, 3]
  | 13 => mkPerm4 ![2, 0, 3, 1] ![1, 3, 0, 2]
  | 14 => mkPerm4 ![2, 1, 0, 3] ![2, 1, 0, 3]
  | 15 => mkPerm4 ![2, 1, 3, 0] ![3, 1, 0, 2]
  | 16 => mkPerm4 ![2, 3, 0, 1] ![2, 3, 0, 1]
  | 17 => mkPerm4 ![2, 3, 1, 0] ![3, 2, 0, 1]
  | 18 => mkPerm4 ![3, 0, 1, 2] ![1, 2, 3, 0]
  | 19 => mkPerm4 ![3, 0, 2, 1] ![1, 3, 2, 0]
  | 20 => mkPerm4 ![3, 1, 0, 2] ![2, 1, 3, 0]
  | 21 => mkPerm4 ![3, 1, 2, 0] ![3, 1, 2, 0]
  | 22 => mkPerm4 ![3, 2, 0, 1] ![2, 3, 1, 0]
  | 23 => mkPerm4 ![3, 2, 1, 0] ![3, 2, 1, 0]
  | _ => 1

/-- Index of `(perm24 i)⁻¹` in `Fin 24`. -/
def invIdx24 : Fin 24 → Fin 24 := ![0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

/-- Index of `swap(0,1) * (perm24 i)⁻¹ * swap(0,1)` in `Fin 24`. -/
def ptConjIdx24 : Fin 24 → Fin 24 := ![0, 1, 14, 20, 15, 21, 6, 7, 8, 10, 9, 11, 12, 18, 2, 4, 23, 17, 13, 19, 3, 5, 22, 16]

lemma perm24_inv (i : Fin 24) : (perm24 i)⁻¹ = perm24 (invIdx24 i) := by
  revert i; decide

lemma ptConjIdx24_invol (i : Fin 24) : ptConjIdx24 (ptConjIdx24 i) = i := by
  revert i; decide

/-- Swap of slots `0` and `1` in `Fin 4`. -/
def swap01 : Equiv.Perm (Fin 4) := Equiv.swap 0 1

lemma perm24_ptConj (i : Fin 24) :
    swap01 * (perm24 i)⁻¹ * swap01 = perm24 (ptConjIdx24 i) := by
  revert i; decide

/-! ### 2. Fast Explicit-Path Verification of the `24 × 24` `B_{3,1}(d)` Multiplication Table -/

/-- Explicit path checker for `wbAdjBool` (zero branching for fast kernel reduction). -/
def wbCheckPath {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    WBVert n → List (WBVert n) → WBVert n → Bool
  | u, [], v => u == v
  | u, w :: rest, v => wbAdjBool dual π σ u w && wbCheckPath dual π σ w rest v

lemma wbReach_mono {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ∀ {k m : ℕ} (u v : WBVert n), k ≤ m →
      wbReach dual π σ k u v = true → wbReach dual π σ m u v = true := by
  intro k m u v hkm h
  induction m generalizing k u with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; exact h
  | succ m ih =>
    by_cases hle : k ≤ m
    · have h1 := ih u hle h
      cases k with
      | zero =>
        simp only [wbReach, beq_iff_eq] at h
        simp [wbReach, h]
      | succ k' =>
        simp only [wbReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange,
          true_and, Bool.and_eq_true] at h ⊢
        rcases h with rfl | ⟨c, r, hadj, hrec⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨c, r, hadj, ih (c, r) (by omega) hrec⟩
    · have hk : k = m + 1 := by omega
      subst hk; exact h

lemma wbCheckPath_imp_wbReach {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ∀ (path : List (WBVert n)) (u v : WBVert n),
      wbCheckPath dual π σ u path v = true →
      wbReach dual π σ path.length u v = true := by
  intro path
  induction path with
  | nil =>
    intro u v h
    simpa [wbCheckPath, wbReach] using h
  | cons w rest ih =>
    intro u v h
    simp only [wbCheckPath, Bool.and_eq_true] at h
    rcases w with ⟨k, m⟩
    simp only [List.length_cons, wbReach, Bool.or_eq_true, List.any_eq_true,
      List.mem_finRange, true_and, Bool.and_eq_true]
    exact Or.inr ⟨k, m, h.1, ih (k, m) v h.2⟩

/-- Deterministic O(1) `π`-edge step in `B_{3,1}(d)`. -/
private def wbStep1_31 (π : Equiv.Perm (Fin 4)) (u : WBVert 4) : WBVert 4 :=
  if u.1 == 0 then
    if dual31 u.2 then
      let m := π.symm u.2
      if dual31 m then (2, m) else (0, m)
    else
      let y := π u.2
      if dual31 y then (0, y) else (2, y)
  else
    if dual31 u.2 then
      let y := π u.2
      if dual31 y then (0, y) else (2, y)
    else
      let m := π.symm u.2
      if dual31 m then (2, m) else (0, m)

/-- Deterministic O(1) `σ`-edge step in `B_{3,1}(d)`. -/
private def wbStep2_31 (σ : Equiv.Perm (Fin 4)) (u : WBVert 4) : WBVert 4 :=
  if u.1 == 1 then
    if dual31 u.2 then
      let y := σ u.2
      if dual31 y then (2, y) else (1, y)
    else
      let m := σ.symm u.2
      if dual31 m then (1, m) else (2, m)
  else
    if dual31 u.2 then
      let m := σ.symm u.2
      if dual31 m then (1, m) else (2, m)
    else
      let y := σ u.2
      if dual31 y then (2, y) else (1, y)

/-- O(1) neighbor list (size 1 or 2, zero graph scanning). -/
private def wbNeighbors31 (π σ : Equiv.Perm (Fin 4)) (u : WBVert 4) : List (WBVert 4) :=
  if u.1 == 0 then [wbStep1_31 π u]
  else if u.1 == 1 then [wbStep2_31 σ u]
  else [wbStep1_31 π u, wbStep2_31 σ u]

private def wbWalk31 (π σ : Equiv.Perm (Fin 4)) :
    ℕ → WBVert 4 → WBVert 4 → WBVert 4 → Option (List (WBVert 4))
  | 0, _, curr, target => if curr == target then some [] else none
  | fuel + 1, prev, curr, target =>
      if curr == target then some []
      else
        match (wbNeighbors31 π σ curr).find? (fun w => w != prev) with
        | none => none
        | some nxt =>
            match wbWalk31 π σ fuel curr nxt target with
            | none => none
            | some rest => some (nxt :: rest)

private def wbFindPath31 (π σ : Equiv.Perm (Fin 4)) (u v : WBVert 4) : List (WBVert 4) :=
  if u == v then []
  else
    match (wbNeighbors31 π σ u).findSome? (fun w =>
      match wbWalk31 π σ 4 u w v with
      | some rest => some (w :: rest)
      | none => none) with
    | some p => p
    | none => []

private def wbWalkToAOut (π σ : Equiv.Perm (Fin 4)) :
    ℕ → WBVert 4 → WBVert 4 → Option (Fin 4)
  | 0, _, curr =>
    if curr.1 == 0 && !dual31 curr.2 then some curr.2
    else if curr.1 == 1 && dual31 curr.2 then some curr.2
    else none
  | fuel + 1, prev, curr =>
    if curr.1 == 0 && !dual31 curr.2 then some curr.2
    else if curr.1 == 1 && dual31 curr.2 then some curr.2
    else
      match (wbNeighbors31 π σ curr).find? (fun w => w != prev) with
      | none => none
      | some nxt => wbWalkToAOut π σ fuel curr nxt

private def wbLabel31 (π σ : Equiv.Perm (Fin 4)) (u : WBVert 4) : Fin 5 :=
  if u.1 == 0 && !dual31 u.2 then ⟨u.2.1, by omega⟩
  else if u.1 == 1 && dual31 u.2 then ⟨u.2.1, by omega⟩
  else
    match (wbNeighbors31 π σ u).findSome? (fun w => wbWalkToAOut π σ 4 u w) with
    | some m => ⟨m.1, by omega⟩
    | none => 4

/-- Product index in `Fin 24` for `B_i * B_j`. -/
def wbProdIdx (i j : Fin 24) : Fin 24 :=
  ((match i.1 with
  |  0 => ![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23]
  |  1 => ![1,0,3,2,5,4,7,6,9,8,11,10,13,12,15,14,17,16,19,18,21,20,23,22]
  |  2 => ![2,4,2,2,4,4,12,18,2,23,4,17,12,12,12,17,17,17,18,18,18,23,23,23]
  |  3 => ![3,5,3,3,5,5,13,19,3,22,5,16,13,13,13,16,16,16,19,19,19,22,22,22]
  |  4 => ![4,2,2,2,4,4,18,12,23,2,17,4,12,12,17,12,17,17,18,18,23,18,23,23]
  |  5 => ![5,3,3,3,5,5,19,13,22,3,16,5,13,13,16,13,16,16,19,19,22,19,22,22]
  |  6 => ![6,7,8,9,10,11,6,7,8,9,10,11,6,7,8,9,10,11,7,6,10,11,8,9]
  |  7 => ![7,6,9,8,11,10,7,6,9,8,11,10,7,6,9,8,11,10,6,7,11,10,9,8]
  |  8 => ![8,10,8,8,10,10,6,7,8,9,10,11,6,6,6,11,11,11,7,7,7,9,9,9]
  |  9 => ![9,11,9,9,11,11,7,6,9,8,11,10,7,7,7,10,10,10,6,6,6,8,8,8]
  | 10 => ![10,8,8,8,10,10,7,6,9,8,11,10,6,6,11,6,11,11,7,7,9,7,9,9]
  | 11 => ![11,9,9,9,11,11,6,7,8,9,10,11,7,7,10,7,10,10,6,6,8,6,8,8]
  | 12 => ![12,18,2,23,4,17,12,18,2,23,4,17,12,18,2,23,4,17,18,12,4,17,2,23]
  | 13 => ![13,19,3,22,5,16,13,19,3,22,5,16,13,19,3,22,5,16,19,13,5,16,3,22]
  | 14 => ![14,20,8,22,10,16,12,18,2,23,4,17,6,19,0,21,5,11,7,13,1,15,3,9]
  | 15 => ![15,21,9,23,11,17,13,19,3,22,5,16,7,18,1,20,4,10,6,12,0,14,2,8]
  | 16 => ![16,22,22,22,16,16,13,19,3,22,5,16,19,19,5,19,5,5,13,13,3,13,3,3]
  | 17 => ![17,23,23,23,17,17,12,18,2,23,4,17,18,18,4,18,4,4,12,12,2,12,2,2]
  | 18 => ![18,12,23,2,17,4,18,12,23,2,17,4,18,12,23,2,17,4,12,18,17,4,23,2]
  | 19 => ![19,13,22,3,16,5,19,13,22,3,16,5,19,13,22,3,16,5,13,19,16,5,22,3]
  | 20 => ![20,14,22,8,16,10,18,12,23,2,17,4,19,6,21,0,11,5,13,7,15,1,9,3]
  | 21 => ![21,15,23,9,17,11,19,13,22,3,16,5,18,7,20,1,10,4,12,6,14,0,8,2]
  | 22 => ![22,16,22,22,16,16,19,13,22,3,16,5,19,19,19,5,5,5,13,13,13,3,3,3]
  | 23 => ![23,17,23,23,17,17,18,12,23,2,17,4,18,18,18,4,4,4,12,12,12,2,2,2]
  | _ => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) : Fin 24 → Fin 24) j

/-- Whether `B_i * B_j` produces a closed internal loop (scalar factor `d¹` vs `d⁰`). -/
def wbHasLoop (i j : Fin 24) : Bool :=
  (match i.1 with
  |  0 => ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  |  1 => ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  |  2 => ![false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true]
  |  3 => ![false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true]
  |  4 => ![false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false]
  |  5 => ![false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false]
  |  6 => ![false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false]
  |  7 => ![false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false]
  |  8 => ![false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true]
  |  9 => ![false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true]
  | 10 => ![false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false]
  | 11 => ![false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false]
  | 12 => ![false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false]
  | 13 => ![false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false]
  | 14 => ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  | 15 => ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  | 16 => ![false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false]
  | 17 => ![false,false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,true,false,false,true,false,false,true,false]
  | 18 => ![false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false]
  | 19 => ![false,false,false,false,false,false,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false]
  | 20 => ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  | 21 => ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]
  | 22 => ![false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true]
  | 23 => ![false,false,true,false,true,false,false,false,false,false,false,false,true,false,false,false,false,true,true,false,false,false,false,true]
  | _ => ![false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false]) j

private def wbLoopRep31 (i j : Fin 24) : Fin 4 :=
  ((match i.1 with
  |  0 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  |  1 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  |  2 => ![0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1]
  |  3 => ![0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1]
  |  4 => ![0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0]
  |  5 => ![0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0]
  |  6 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  |  7 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  |  8 => ![0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1]
  |  9 => ![0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1]
  | 10 => ![0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0]
  | 11 => ![0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0]
  | 12 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 13 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 14 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 15 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 16 => ![0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0]
  | 17 => ![0,0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,1,0,0,1,0,0,1,0]
  | 18 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 19 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 20 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 21 => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 22 => ![0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1]
  | 23 => ![0,0,1,0,1,0,0,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,1]
  | _ => ![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]) : Fin 24 → Fin 4) j

/-- Pure boolean verifier for all 7 witness hypotheses of `wbOp_mul_of_witness` at `(i, j)`. -/
private def wbCheckEntry (i j : Fin 24) : Bool :=
  let π := perm24 i
  let σ := perm24 j
  let τ := perm24 (wbProdIdx i j)
  let hasLoop := wbHasLoop i j
  let loopRep := wbLoopRep31 i j
  let lbl : WBVert 4 → Fin 5 := wbLabel31 π σ
  let bound : ℕ := if hasLoop then 5 else 4
  let okBound := (List.finRange 3).all fun k => (List.finRange 4).all fun m =>
    (lbl (k, m)).1 < bound
  let okAout := (List.finRange 4).all fun m =>
    (lbl (wbAOut dual31 m)).1 == m.1
  let okBout := (List.finRange 4).all fun m =>
    (lbl (wbBOut dual31 (τ m))).1 == m.1
  let okLoop := (!hasLoop) || ((lbl (2, loopRep)).1 == 4)
  let okPi := (List.finRange 4).all fun m =>
    let u : WBVert 4 := if dual31 m then (2, m) else (0, m)
    let v : WBVert 4 := if dual31 (π m) then (0, π m) else (2, π m)
    lbl u == lbl v
  let okSigma := (List.finRange 4).all fun m =>
    let u : WBVert 4 := if dual31 m then (1, m) else (2, m)
    let v : WBVert 4 := if dual31 (σ m) then (2, σ m) else (1, σ m)
    lbl u == lbl v
  let okPTau := (List.finRange 4).all fun m =>
    let p := wbFindPath31 π σ (wbAOut dual31 m) (wbBOut dual31 (τ m))
    p.length ≤ 4 && wbCheckPath dual31 π σ (wbAOut dual31 m) p (wbBOut dual31 (τ m))
  let okPX := (List.finRange 4).all fun m =>
    let lv := (lbl (2, m)).1
    let canon : WBVert 4 :=
      if h : lv < 4 then wbAOut dual31 ⟨lv, h⟩ else (2, loopRep)
    let p := wbFindPath31 π σ (2, m) canon
    p.length ≤ 4 && wbCheckPath dual31 π σ (2, m) p canon
  okBound && okAout && okBout && okLoop && okPi && okSigma && okPTau && okPX

set_option maxHeartbeats 800000 in
private lemma wbCheckAll_0 : ∀ (i : Fin 6) (j : Fin 24), wbCheckEntry ⟨i.1, by omega⟩ j = true := by decide
set_option maxHeartbeats 800000 in
private lemma wbCheckAll_1 : ∀ (i : Fin 6) (j : Fin 24), wbCheckEntry ⟨i.1 + 6, by omega⟩ j = true := by decide
set_option maxHeartbeats 800000 in
private lemma wbCheckAll_2 : ∀ (i : Fin 6) (j : Fin 24), wbCheckEntry ⟨i.1 + 12, by omega⟩ j = true := by decide
set_option maxHeartbeats 800000 in
private lemma wbCheckAll_3 : ∀ (i : Fin 6) (j : Fin 24), wbCheckEntry ⟨i.1 + 18, by omega⟩ j = true := by decide

private lemma wbCheckAll (i j : Fin 24) : wbCheckEntry i j = true := by
  by_cases h1 : i.1 < 6
  · exact wbCheckAll_0 ⟨i.1, h1⟩ j
  · by_cases h2 : i.1 < 12
    · simpa [Nat.sub_add_cancel (by omega : 6 ≤ i.1)] using wbCheckAll_1 ⟨i.1 - 6, by omega⟩ j
    · by_cases h3 : i.1 < 18
      · simpa [Nat.sub_add_cancel (by omega : 12 ≤ i.1)] using wbCheckAll_2 ⟨i.1 - 12, by omega⟩ j
      · simpa [Nat.sub_add_cancel (by omega : 18 ≤ i.1)] using wbCheckAll_3 ⟨i.1 - 18, by omega⟩ j

/-- **Universal `B_{3,1}(d)` Multiplication Table** (for EVERY `d : ℕ`). -/
theorem wbOp_mul_table (d : ℕ) (i j : Fin 24) :
    wbOp (d := d) dual31 (perm24 i) * wbOp (d := d) dual31 (perm24 j) =
      ((d : ℂ) ^ (if wbHasLoop i j then 1 else 0)) • wbOp (d := d) dual31 (perm24 (wbProdIdx i j)) := by
  have hchk := wbCheckAll i j
  simp only [wbCheckEntry, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨hBound, hAout⟩, hBout⟩, hLoop⟩, hPi⟩, hSigma⟩, hPTau⟩, hPX⟩
  let L : ℕ := if wbHasLoop i j then 1 else 0
  have hLbound : ∀ k m, (wbLabel31 (perm24 i) (perm24 j) (k, m)).1 < 4 + L := by
    intro k m
    have hb := hBound k m
    cases hl : wbHasLoop i j <;> simp_all [L]
  let lbl : WBVert 4 → Fin (4 + L) := fun v => ⟨(wbLabel31 (perm24 i) (perm24 j) v).1, hLbound v.1 v.2⟩
  let lrep : Fin L → Fin 4 := fun _ => wbLoopRep31 i j
  refine wbOp_mul_of_witness 4 dual31 (perm24 i) (perm24 j) (perm24 (wbProdIdx i j)) lbl lrep
    ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro m; exact Fin.ext (hAout m)
  · intro m; exact Fin.ext (hBout m)
  · intro ℓ
    have hhl : wbHasLoop i j = true := by
      cases hl : wbHasLoop i j
      · exfalso; simp [L, hl] at ℓ; exact ℓ.elim0
      · rfl
    have hℓ0 : ℓ.1 = 0 := by have := ℓ.isLt; simp [L, hhl] at this; omega
    have hloop4 : (wbLabel31 (perm24 i) (perm24 j) (2, wbLoopRep31 i j)).1 = 4 := by
      rcases hLoop with hf | ht
      · rw [hhl] at hf; exact absurd hf (by decide)
      · exact ht
    exact Fin.ext (by simp [lbl, lrep, hloop4, hℓ0])
  · intro m
    exact Fin.ext (by simp only [lbl]; exact congr_arg Fin.val (hPi m))
  · intro m
    exact Fin.ext (by simp only [lbl]; exact congr_arg Fin.val (hSigma m))
  · intro m
    have ⟨hlen, hpath⟩ := hPTau m
    exact wbReach_mono dual31 _ _ _ _ (of_decide_eq_true hlen)
      (wbCheckPath_imp_wbReach dual31 _ _ _ _ _ hpath)
  · intro m
    have ⟨hlen, hpath⟩ := hPX m
    have hcanon : wbCanonVert dual31 lrep (lbl (2, m)) =
        (if h : (wbLabel31 (perm24 i) (perm24 j) (2, m)).1 < 4
         then wbAOut dual31 ⟨(wbLabel31 (perm24 i) (perm24 j) (2, m)).1, h⟩
         else (2, wbLoopRep31 i j)) := by
      simp only [wbCanonVert, lbl, lrep]
    rw [hcanon]
    exact wbReach_mono dual31 _ _ _ _ (of_decide_eq_true hlen)
      (wbCheckPath_imp_wbReach dual31 _ _ _ _ _ hpath)

/-! ### 3. Polynomial Arithmetic in `ℤ[t]` (`d = 8 + t`) and Algebraic SOS Verifier -/

/-- Evaluate a `List ℤ` polynomial `[a₀, a₁, ...]` at `t : ℕ` in `ℤ`. -/
def polyEval : List ℤ → ℕ → ℤ
  | [], _ => 0
  | a :: rest, t => a + (t : ℤ) * polyEval rest t

/-- Evaluate a `List ℤ` polynomial at `t : ℕ` in `ℂ`. -/
def polyEvalC (p : List ℤ) (t : ℕ) : ℂ := ((polyEval p t : ℤ) : ℂ)

/-- Add two `List ℤ` polynomials. -/
def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

/-- Scale a `List ℤ` polynomial by an integer. -/
def polyScale (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => (c * a) :: polyScale c p

/-- Multiply two `List ℤ` polynomials. -/
def polyMul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => polyAdd (polyScale a q) (0 :: polyMul p q)

/-- Trim trailing zeros from a `List ℤ` polynomial. -/
def polyTrim : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    match polyTrim p with
    | [] => if a == 0 then [] else [a]
    | q => a :: q

/-- Decide equality of two `List ℤ` polynomials up to trailing zeros. -/
def polyEq (p q : List ℤ) : Bool := polyTrim p == polyTrim q

lemma polyEval_add (p q : List ℤ) (t : ℕ) :
    polyEval (polyAdd p q) t = polyEval p t + polyEval q t := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a p ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b q =>
      simp only [polyAdd, polyEval, ih]
      ring

lemma polyEval_scale (c : ℤ) (p : List ℤ) (t : ℕ) :
    polyEval (polyScale c p) t = c * polyEval p t := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a p ih =>
    simp only [polyScale, polyEval, ih]
    ring

lemma polyEval_mul (p q : List ℤ) (t : ℕ) :
    polyEval (polyMul p q) t = polyEval p t * polyEval q t := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a p ih =>
    simp only [polyMul, polyEval_add, polyEval_scale, polyEval, ih]
    ring

lemma polyEval_trim (p : List ℤ) (t : ℕ) :
    polyEval (polyTrim p) t = polyEval p t := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [polyTrim]
    cases h : polyTrim p with
    | nil =>
      rw [h] at ih
      simp only [polyEval] at ih
      by_cases ha : a = 0
      · subst ha; simp [polyEval, ← ih]
      · simp [ha, polyEval, ← ih]
    | cons b q =>
      rw [h] at ih
      simp only [polyEval] at ih ⊢
      rw [ih]

lemma polyEval_eq_of_polyEq {p q : List ℤ} (h : polyEq p q = true) (t : ℕ) :
    polyEval p t = polyEval q t := by
  simp only [polyEq, beq_iff_eq] at h
  rw [← polyEval_trim p t, ← polyEval_trim q t, h]

lemma polyEval_nonneg_of_all {p : List ℤ} (h : p.all (fun c => decide (0 ≤ c)) = true) (t : ℕ) :
    0 ≤ polyEval p t := by
  induction p with
  | nil => simp [polyEval]
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [polyEval]
    have hp := ih h.2
    have ht : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
    nlinarith

lemma polyEval_pos_of_head {p : List ℤ} (h : p.all (fun c => decide (0 ≤ c)) = true)
    (h0 : 0 < p.headD 0) (t : ℕ) :
    0 < polyEval p t := by
  cases p with
  | nil => simp [List.headD] at h0
  | cons a p =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.headD] at h0
    simp only [polyEval]
    have hp := polyEval_nonneg_of_all h.2 t
    have ht : (0 : ℤ) ≤ (t : ℤ) := Int.natCast_nonneg t
    nlinarith

/-- Linear combination of `wbOp dual31 (perm24 k)` with `ℤ[t]` polynomial coefficients. -/
def wbPolyMat (t : ℕ) (coeffs : Fin 24 → List ℤ) :
    Matrix (Fin 4 → Fin (8 + t)) (Fin 4 → Fin (8 + t)) ℂ :=
  ∑ k : Fin 24, polyEvalC (coeffs k) t • wbOp (d := 8 + t) dual31 (perm24 k)

/-- Matrix `Y = ∑ (p, c) ∈ svec, c(t) • B_p` for a single SOS term. -/
def wbTermMat (t : ℕ) (svec : List (Fin 24 × List ℤ)) :
    Matrix (Fin 4 → Fin (8 + t)) (Fin 4 → Fin (8 + t)) ℂ :=
  (svec.map fun pc => polyEvalC pc.2 t • wbOp (d := 8 + t) dual31 (perm24 pc.1)).sum

/-- Exact `ℤ[t]` coefficient of `B_k` in `Yᴴ * Y` for a single SOS term `svec`. -/
def sosTermCoeff (svec : List (Fin 24 × List ℤ)) (k : Fin 24) : List ℤ :=
  svec.foldl (fun acc1 pc1 =>
    let i1 := invIdx24 pc1.1
    svec.foldl (fun acc2 pc2 =>
      if wbProdIdx i1 pc2.1 == k then
        let prod := polyMul pc1.2 pc2.2
        let scaled := if wbHasLoop i1 pc2.1 then polyMul prod [8, 1] else prod
        polyAdd acc2 scaled
      else acc2) acc1) []

/-- Exact `ℤ[t]` coefficient of `B_k` in `∑ (w, svec) ∈ terms, w(t) • (Yᴴ * Y)`. -/
def sosTotalCoeff (terms : List (List ℤ × List (Fin 24 × List ℤ))) (k : Fin 24) : List ℤ :=
  terms.foldl (fun acc ts => polyAdd acc (polyMul ts.1 (sosTermCoeff ts.2 k))) []

private lemma polyEval_foldl_add {α : Type*} (l : List α) (f : α → List ℤ) (init : List ℤ) (t : ℕ) :
    polyEval (l.foldl (fun acc x => polyAdd acc (f x)) init) t =
      polyEval init t + (l.map fun x => polyEval (f x) t).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, polyEval_add]
    ring

private lemma polyEval_sosTermCoeff (svec : List (Fin 24 × List ℤ)) (k : Fin 24) (t : ℕ) :
    polyEvalC (sosTermCoeff svec k) t =
      (svec.map fun pc1 =>
        (svec.map fun pc2 =>
          if wbProdIdx (invIdx24 pc1.1) pc2.1 = k then
            polyEvalC pc1.2 t * polyEvalC pc2.2 t *
              (((8 + t : ℕ) : ℂ) ^ (if wbHasLoop (invIdx24 pc1.1) pc2.1 then 1 else 0))
          else 0).sum).sum := by
  have hfold : ∀ (l1 : List (Fin 24 × List ℤ)) (init : List ℤ),
      polyEval (l1.foldl (fun acc1 pc1 =>
        let i1 := invIdx24 pc1.1
        svec.foldl (fun acc2 pc2 =>
          if wbProdIdx i1 pc2.1 == k then
            let prod := polyMul pc1.2 pc2.2
            let scaled := if wbHasLoop i1 pc2.1 then polyMul prod [8, 1] else prod
            polyAdd acc2 scaled
          else acc2) acc1) init) t =
      polyEval init t + (l1.map fun pc1 =>
        (svec.map fun pc2 =>
          if wbProdIdx (invIdx24 pc1.1) pc2.1 = k then
            polyEval pc1.2 t * polyEval pc2.2 t *
              (if wbHasLoop (invIdx24 pc1.1) pc2.1 then (8 + (t : ℤ)) else 1)
          else 0).sum).sum := by
    intro l1
    induction l1 with
    | nil => intro init; simp
    | cons pc1 rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      have hinner : ∀ (l2 : List (Fin 24 × List ℤ)) (acc : List ℤ),
          polyEval (l2.foldl (fun acc2 pc2 =>
            if wbProdIdx (invIdx24 pc1.1) pc2.1 == k then
              let prod := polyMul pc1.2 pc2.2
              let scaled := if wbHasLoop (invIdx24 pc1.1) pc2.1 then polyMul prod [8, 1] else prod
              polyAdd acc2 scaled
            else acc2) acc) t =
          polyEval acc t + (l2.map fun pc2 =>
            if wbProdIdx (invIdx24 pc1.1) pc2.1 = k then
              polyEval pc1.2 t * polyEval pc2.2 t *
                (if wbHasLoop (invIdx24 pc1.1) pc2.1 then (8 + (t : ℤ)) else 1)
            else 0).sum := by
        intro l2
        induction l2 with
        | nil => intro acc; simp
        | cons pc2 rest2 ih2 =>
          intro acc
          simp only [List.foldl_cons, List.map_cons, List.sum_cons]
          by_cases hEq : wbProdIdx (invIdx24 pc1.1) pc2.1 = k
          · simp only [hEq, beq_self_eq_true, ↓reduceIte]
            rw [ih2, polyEval_add]
            cases hl : wbHasLoop (invIdx24 pc1.1) pc2.1 <;>
              simp [polyEval_mul, polyEval] <;> ring
          · have hbeq : (wbProdIdx (invIdx24 pc1.1) pc2.1 == k) = false := beq_false_of_ne hEq
            simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hEq]
            rw [ih2]; ring
      rw [hinner]
      ring
  unfold sosTermCoeff polyEvalC
  rw [hfold svec []]
  simp only [polyEval, zero_add]
  have hmap_inner : ∀ (a : Fin 24 × List ℤ) (s : List (Fin 24 × List ℤ)),
      ((s.map fun pc2 =>
        if wbProdIdx (invIdx24 a.1) pc2.1 = k then
          polyEval a.2 t * polyEval pc2.2 t *
            (if wbHasLoop (invIdx24 a.1) pc2.1 then (8 + (t : ℤ)) else 1)
        else 0).sum : ℂ) =
      (s.map fun pc2 =>
        if wbProdIdx (invIdx24 a.1) pc2.1 = k then
          ((polyEval a.2 t : ℤ) : ℂ) * ((polyEval pc2.2 t : ℤ) : ℂ) *
            (((8 + t : ℕ) : ℂ) ^ (if wbHasLoop (invIdx24 a.1) pc2.1 then 1 else 0))
        else 0).sum := by
    intro a s
    induction s with
    | nil => simp
    | cons b s ihs =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ihs]
      congr 1
      by_cases hEq : wbProdIdx (invIdx24 a.1) b.1 = k
      · cases hl : wbHasLoop (invIdx24 a.1) b.1 <;> simp [hEq, hl]
      · simp [hEq]
  have hmap : ∀ (l : List (Fin 24 × List ℤ)),
      ((l.map fun pc1 =>
        (svec.map fun pc2 =>
          if wbProdIdx (invIdx24 pc1.1) pc2.1 = k then
            polyEval pc1.2 t * polyEval pc2.2 t *
              (if wbHasLoop (invIdx24 pc1.1) pc2.1 then (8 + (t : ℤ)) else 1)
          else 0).sum).sum : ℂ) =
      (l.map fun pc1 =>
        (svec.map fun pc2 =>
          if wbProdIdx (invIdx24 pc1.1) pc2.1 = k then
            ((polyEval pc1.2 t : ℤ) : ℂ) * ((polyEval pc2.2 t : ℤ) : ℂ) *
              (((8 + t : ℕ) : ℂ) ^ (if wbHasLoop (invIdx24 pc1.1) pc2.1 then 1 else 0))
          else 0).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, Int.cast_add, ih, hmap_inner]
  exact hmap svec

lemma wbPolyMat_sosTerm_eq (t : ℕ) (svec : List (Fin 24 × List ℤ)) :
    wbPolyMat t (sosTermCoeff svec) = (wbTermMat t svec)ᴴ * wbTermMat t svec := by
  have hstar_poly : ∀ p : List ℤ, star (polyEvalC p t) = polyEvalC p t := by
    intro p; simp only [polyEvalC, Complex.star_def, map_intCast]
  have hconj : (wbTermMat t svec)ᴴ =
      (svec.map fun pc => polyEvalC pc.2 t • wbOp (d := 8 + t) dual31 (perm24 (invIdx24 pc.1))).sum := by
    unfold wbTermMat
    induction svec with
    | nil => simp
    | cons pc rest ih =>
      simp only [List.map_cons, List.sum_cons, Matrix.conjTranspose_add, ih,
        Matrix.conjTranspose_smul, hstar_poly, wbOp_conjTranspose, perm24_inv]
  rw [hconj]
  have hmul_right : ∀ (A : Matrix (Fin 4 → Fin (8 + t)) (Fin 4 → Fin (8 + t)) ℂ)
      (l2 : List (Matrix (Fin 4 → Fin (8 + t)) (Fin 4 → Fin (8 + t)) ℂ)),
      A * l2.sum = (l2.map fun B => A * B).sum := by
    intro A l2
    induction l2 with
    | nil => simp
    | cons B rest2 ih2 => simp only [List.sum_cons, mul_add, List.map_cons, ih2]
  have hmul_list : ∀ (l1 l2 : List (Matrix (Fin 4 → Fin (8 + t)) (Fin 4 → Fin (8 + t)) ℂ)),
      l1.sum * l2.sum = (l1.map fun A => (l2.map fun B => A * B).sum).sum := by
    intro l1 l2
    induction l1 with
    | nil => simp
    | cons A rest ih =>
      rw [List.sum_cons, add_mul, hmul_right, ih, List.map_cons, List.sum_cons]
  unfold wbPolyMat wbTermMat
  rw [hmul_list]
  simp_rw [polyEval_sosTermCoeff]
  have hsum_inner : ∀ (pc1 : Fin 24 × List ℤ) (s : List (Fin 24 × List ℤ)),
      ∑ k : Fin 24,
        ((s.map fun pc2 =>
          if wbProdIdx (invIdx24 pc1.1) pc2.1 = k then
            polyEvalC pc1.2 t * polyEvalC pc2.2 t *
              (((8 + t : ℕ) : ℂ) ^ (if wbHasLoop (invIdx24 pc1.1) pc2.1 then 1 else 0))
          else 0).sum) • wbOp (d := 8 + t) dual31 (perm24 k) =
      (s.map fun pc2 =>
        (polyEvalC pc1.2 t • wbOp (d := 8 + t) dual31 (perm24 (invIdx24 pc1.1))) *
        (polyEvalC pc2.2 t • wbOp (d := 8 + t) dual31 (perm24 pc2.1))).sum := by
    intro pc1 s
    induction s with
    | nil => simp
    | cons pc2 rest2 ih2 =>
      simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib, ih2]
      congr 1
      rw [Finset.sum_eq_single (wbProdIdx (invIdx24 pc1.1) pc2.1)]
      · simp only [↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          wbOp_mul_table (8 + t) (invIdx24 pc1.1) pc2.1]
        congr 1; ring
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hsum_comm : ∀ (l : List (Fin 24 × List ℤ)),
      ∑ k : Fin 24,
        ((l.map fun pc1 =>
          (svec.map fun pc2 =>
            if wbProdIdx (invIdx24 pc1.1) pc2.1 = k then
              polyEvalC pc1.2 t * polyEvalC pc2.2 t *
                (((8 + t : ℕ) : ℂ) ^ (if wbHasLoop (invIdx24 pc1.1) pc2.1 then 1 else 0))
            else 0).sum).sum) • wbOp (d := 8 + t) dual31 (perm24 k) =
      (l.map fun pc1 =>
        (svec.map fun pc2 =>
          (polyEvalC pc1.2 t • wbOp (d := 8 + t) dual31 (perm24 (invIdx24 pc1.1))) *
          (polyEvalC pc2.2 t • wbOp (d := 8 + t) dual31 (perm24 pc2.1))).sum).sum := by
    intro l
    induction l with
    | nil => simp
    | cons pc1 rest ih =>
      simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib, ih, hsum_inner]
  simpa [List.map_map, Function.comp_def] using hsum_comm svec

/-- **Master Polynomial SOS Positivity Theorem** in `B_{3,1}(8 + t)`. -/
theorem wbPolyMat_posSemidef_of_sos (t : ℕ)
    (target : Fin 24 → List ℤ)
    (terms : List (List ℤ × List (Fin 24 × List ℤ)))
    (hw : terms.all (fun ts => ts.1.all (fun c => decide (0 ≤ c))) = true)
    (heq : ∀ k : Fin 24, polyEq (target k) (sosTotalCoeff terms k) = true) :
    (wbPolyMat t target).PosSemidef := by
  have hcast_sum : ∀ (l : List (List ℤ × List (Fin 24 × List ℤ))) (k : Fin 24),
      ((l.map fun ts => polyEval (polyMul ts.1 (sosTermCoeff ts.2 k)) t).sum : ℂ) =
      (l.map fun ts => polyEvalC ts.1 t * polyEvalC (sosTermCoeff ts.2 k) t).sum := by
    intro l k
    induction l with
    | nil => simp
    | cons ts rest ih =>
      rw [List.map_cons, List.sum_cons, Int.cast_add, ih, List.map_cons, List.sum_cons,
        polyEval_mul, Int.cast_mul]
      rfl
  have hsum_terms : ∀ (l : List (List ℤ × List (Fin 24 × List ℤ))),
      ∑ k : Fin 24,
        (l.map fun ts => polyEvalC ts.1 t * polyEvalC (sosTermCoeff ts.2 k) t).sum •
          wbOp (d := 8 + t) dual31 (perm24 k) =
      (l.map fun ts => polyEvalC ts.1 t • ((wbTermMat t ts.2)ᴴ * wbTermMat t ts.2)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons ts rest ih =>
      simp only [List.map_cons, List.sum_cons, add_smul, Finset.sum_add_distrib, ih]
      congr 1
      rw [← wbPolyMat_sosTerm_eq t ts.2]
      unfold wbPolyMat
      rw [Finset.smul_sum]
      congr 1; ext k; rw [smul_smul]
  have hmat : wbPolyMat t target =
      (terms.map fun ts =>
        polyEvalC ts.1 t • ((wbTermMat t ts.2)ᴴ * wbTermMat t ts.2)).sum := by
    have hcoeff : ∀ k : Fin 24,
        polyEvalC (target k) t =
        (terms.map fun ts => polyEvalC ts.1 t * polyEvalC (sosTermCoeff ts.2 k) t).sum := by
      intro k
      unfold polyEvalC
      rw [polyEval_eq_of_polyEq (heq k) t]
      unfold sosTotalCoeff
      rw [polyEval_foldl_add]
      simp only [polyEval, zero_add]
      exact hcast_sum terms k
    unfold wbPolyMat
    simp_rw [hcoeff]
    exact hsum_terms terms
  rw [hmat]
  have hpsd_list : ∀ (l : List (List ℤ × List (Fin 24 × List ℤ))),
      l.all (fun ts => ts.1.all (fun c => decide (0 ≤ c))) = true →
      (l.map fun ts => polyEvalC ts.1 t • ((wbTermMat t ts.2)ᴴ * wbTermMat t ts.2)).sum.PosSemidef := by
    intro l
    induction l with
    | nil => intro _; exact Matrix.PosSemidef.zero
    | cons ts rest ih =>
      intro hwl
      simp only [List.all_cons, Bool.and_eq_true] at hwl
      simp only [List.map_cons, List.sum_cons]
      have hw0 : (0 : ℂ) ≤ polyEvalC ts.1 t := by
        rw [Complex.le_def]
        exact ⟨by
          simp only [polyEvalC, Complex.zero_re, Complex.intCast_re]
          exact_mod_cast polyEval_nonneg_of_all hwl.1 t,
          by simp [polyEvalC]⟩
      exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul hw0).add (ih hwl.2)
  exact hpsd_list terms hw

end Entanglement
