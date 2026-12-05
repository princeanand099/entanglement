/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Universal Combinatorial Walled-Brauer Contingency Multiplication

Proves the universal combinatorial pillars (valid for all `k, d : ℕ`, with zero
`S_k × S_k` enumeration) underlying the closed-form walled-Brauer multiplication table:

1. `exists_blockPerms_of_cmat_eq`: Two bijections with equal 4×4 block contingency matrices
   differ by block-preserving permutations `P, Q`.
2. `sum_perm_splice`: Exact one-step cycle-contraction formula on a dual block:
   `∑ p : Perm α, (if p a = a then d else 1) * G (splicePerm a p) = (d + |α| - 1) * ∑ q, G q`.
3. `sum_perm_contractLast`: Iterated `m`-step cycle-contraction formula yielding the exact
   falling factorial `falling (d + n + m - 1) m`!
-/

open scoped BigOperators

namespace Entanglement.SymPowerComb

/-! ### 1. Falling Factorial -/

def falling : ℕ → ℕ → ℕ
  | _, 0 => 1
  | x, m + 1 => x * falling (x - 1) m

lemma falling_zero (x : ℕ) : falling x 0 = 1 := rfl
lemma falling_succ (x m : ℕ) : falling x (m + 1) = x * falling (x - 1) m := rfl

/-! ### 2. Block Contingency Matrices & Double-Coset Equivalence -/

section Contingency

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- The 4×4 block contingency matrix of a bijection `e : α ≃ β` with respect to
block labelings `f : α → Fin 4` and `g : β → Fin 4`. -/
def cmat (f : α → Fin 4) (g : β → Fin 4) (e : α ≃ β) (i j : Fin 4) : ℕ :=
  (Finset.univ.filter fun x : α => f x = j ∧ g (e x) = i).card

/-- A permutation of `α` preserves `f`-blocks. -/
def PreservesBlock (f : α → Fin 4) (q : Equiv.Perm α) : Prop :=
  ∀ x : α, f (q x) = f x

omit [Fintype β] [DecidableEq α] [DecidableEq β] in
/-- **Theorem 1 (Double-Coset Invariance from Contingency Matrices)**:
Two bijections `e₁, e₂ : α ≃ β` have the same 4×4 contingency matrix iff there exist
block-preserving permutations `P : Perm β` (preserving `g`) and `Q : Perm α` (preserving `f`)
such that `P ∘ e₂ ∘ Q = e₁`. -/
theorem exists_blockPerms_of_cmat_eq (f : α → Fin 4) (g : β → Fin 4) (e₁ e₂ : α ≃ β)
    (h : cmat f g e₁ = cmat f g e₂) :
    ∃ (P : Equiv.Perm β) (Q : Equiv.Perm α),
      PreservesBlock g P ∧ PreservesBlock f Q ∧ ∀ x, P (e₂ (Q x)) = e₁ x := by
  classical
  have hcard : ∀ i j : Fin 4,
      Fintype.card { x : α // f x = j ∧ g (e₁ x) = i } =
      Fintype.card { x : α // f x = j ∧ g (e₂ x) = i } := by
    intro i j
    have hij := congr_fun (congr_fun h i) j
    simpa [cmat, Fintype.card_subtype] using hij
  let φ : ∀ i j : Fin 4,
      { x : α // f x = j ∧ g (e₁ x) = i } ≃ { x : α // f x = j ∧ g (e₂ x) = i } :=
    fun i j => Fintype.equivOfCardEq (hcard i j)
  let toQ : α → α := fun x => (φ (g (e₁ x)) (f x) ⟨x, rfl, rfl⟩).1
  let invQ : α → α := fun y => ((φ (g (e₂ y)) (f y)).symm ⟨y, rfl, rfl⟩).1
  have htoQ_f : ∀ x, f (toQ x) = f x := fun x => (φ (g (e₁ x)) (f x) ⟨x, rfl, rfl⟩).2.1
  have htoQ_g : ∀ x, g (e₂ (toQ x)) = g (e₁ x) := fun x => (φ (g (e₁ x)) (f x) ⟨x, rfl, rfl⟩).2.2
  have hinvQ_f : ∀ y, f (invQ y) = f y := fun y => ((φ (g (e₂ y)) (f y)).symm ⟨y, rfl, rfl⟩).2.1
  have hinvQ_g : ∀ y, g (e₁ (invQ y)) = g (e₂ y) := fun y => ((φ (g (e₂ y)) (f y)).symm ⟨y, rfl, rfl⟩).2.2
  have hQ_left : Function.LeftInverse invQ toQ := by
    intro x
    have hf : f (toQ x) = f x := htoQ_f x
    have hg : g (e₂ (toQ x)) = g (e₁ x) := htoQ_g x
    dsimp only [invQ]
    have hcast : ∀ (i i' j j' : Fin 4) (hi : i = i') (hj : j = j')
        (z : { u : α // f u = j ∧ g (e₂ u) = i }) (z' : { u : α // f u = j' ∧ g (e₂ u) = i' }),
        z.1 = z'.1 → ((φ i j).symm z).1 = ((φ i' j').symm z').1 := by
      rintro i _ j _ rfl rfl ⟨u, hu⟩ ⟨u', hu'⟩ hEq
      subst hEq; rfl
    have h1 := hcast (g (e₂ (toQ x))) (g (e₁ x)) (f (toQ x)) (f x) hg hf
      ⟨toQ x, rfl, rfl⟩ (φ (g (e₁ x)) (f x) ⟨x, rfl, rfl⟩) rfl
    rw [h1, Equiv.symm_apply_apply]
  have hQ_right : Function.RightInverse invQ toQ := by
    intro y
    have hf : f (invQ y) = f y := hinvQ_f y
    have hg : g (e₁ (invQ y)) = g (e₂ y) := hinvQ_g y
    dsimp only [toQ]
    have hcast : ∀ (i i' j j' : Fin 4) (hi : i = i') (hj : j = j')
        (z : { u : α // f u = j ∧ g (e₁ u) = i }) (z' : { u : α // f u = j' ∧ g (e₁ u) = i' }),
        z.1 = z'.1 → (φ i j z).1 = (φ i' j' z').1 := by
      rintro i _ j _ rfl rfl ⟨u, hu⟩ ⟨u', hu'⟩ hEq
      subst hEq; rfl
    have h1 := hcast (g (e₁ (invQ y))) (g (e₂ y)) (f (invQ y)) (f y) hg hf
      ⟨invQ y, rfl, rfl⟩ ((φ (g (e₂ y)) (f y)).symm ⟨y, rfl, rfl⟩) rfl
    rw [h1, Equiv.apply_symm_apply]
  let Q : Equiv.Perm α := ⟨toQ, invQ, hQ_left, hQ_right⟩
  let P : Equiv.Perm β := e₂.symm.trans (Q.symm.trans e₁)
  refine ⟨P, Q, ?_, htoQ_f, ?_⟩
  · intro y
    dsimp only [P, Equiv.trans_apply]
    simpa [Q] using hinvQ_g (e₂.symm y)
  · intro x
    simp [P, Q, hQ_left x]

end Contingency

/-! ### 3. Inductive Cycle-Contraction Theorem on the Dual Block `M₁` -/

section Contraction

/-- Delete `a` from its cycle in `p : Equiv.Perm α`, producing a permutation on `{x : α // x ≠ a}`:
for `x ≠ a`, if `p x = a` then send `x` to `p a`, else `p x`. -/
def splicePerm {α : Type*} [DecidableEq α] (a : α) (p : Equiv.Perm α) :
    Equiv.Perm { x : α // x ≠ a } where
  toFun x :=
    if h : p x.1 = a then
      ⟨p a, fun hpa => x.2 (p.injective (h.trans hpa.symm))⟩
    else
      ⟨p x.1, h⟩
  invFun y :=
    if h : p.symm y.1 = a then
      ⟨p.symm a, fun hpa => y.2 (by
        have hy : y.1 = p a := (p.symm_apply_eq).mp h
        have ha : a = p a := (p.symm_apply_eq).mp hpa
        exact hy.trans ha.symm)⟩
    else
      ⟨p.symm y.1, h⟩
  left_inv x := by
    ext
    dsimp only
    by_cases h : p x.1 = a
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]
      exact (p.symm_apply_eq).mpr h.symm
    · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply, x.2]
  right_inv y := by
    ext
    dsimp only
    by_cases h : p.symm y.1 = a
    · have hy : y.1 = p a := (p.symm_apply_eq).mp h
      simp only [h, ↓reduceDIte, Equiv.apply_symm_apply]
      exact hy.symm
    · simp only [h, ↓reduceDIte, Equiv.apply_symm_apply, y.2]

/-- For fixed `b : α`, the set of permutations `p : Perm α` with `p a = b` is in bijection
with `Perm {x : α // x ≠ a}` via `splicePerm a`. -/
def permFiberEquiv {α : Type*} [DecidableEq α] (a b : α) :
    { p : Equiv.Perm α // p a = b } ≃ Equiv.Perm { x : α // x ≠ a } where
  toFun p := splicePerm a p.1
  invFun q :=
    if hba : b = a then
      ⟨{ toFun := fun x => if hx : x = a then a else (q ⟨x, hx⟩).1
         invFun := fun y => if hy : y = a then a else (q.symm ⟨y, hy⟩).1
         left_inv := fun x => by
           by_cases hx : x = a
           · simp [hx]
           · have hne : (q ⟨x, hx⟩).1 ≠ a := (q ⟨x, hx⟩).2
             simp [hx, hne]
         right_inv := fun y => by
           by_cases hy : y = a
           · simp [hy]
           · have hne : (q.symm ⟨y, hy⟩).1 ≠ a := (q.symm ⟨y, hy⟩).2
             simp [hy, hne] },
       by simp [hba]⟩
    else
      let b' : { x : α // x ≠ a } := ⟨b, hba⟩
      let pre : { x : α // x ≠ a } := q.symm b'
      ⟨{ toFun := fun x =>
           if hx : x = a then b
           else if ⟨x, hx⟩ = pre then a
           else (q ⟨x, hx⟩).1
         invFun := fun y =>
           if hy : y = b then a
           else if hya : y = a then pre.1
           else (q.symm ⟨y, hya⟩).1
         left_inv := fun x => by
           by_cases hx : x = a
           · simp [hx]
           · by_cases hpre : (⟨x, hx⟩ : { u // u ≠ a }) = pre
             · have hne : a ≠ b := Ne.symm hba
               simp [hx, hpre, hne]
               exact congr_arg Subtype.val hpre.symm
             · have hqne_b : (q ⟨x, hx⟩).1 ≠ b := by
                 intro hEq
                 apply hpre
                 have : q ⟨x, hx⟩ = b' := Subtype.ext hEq
                 exact (Equiv.eq_symm_apply q).mpr this
               have hqne_a : (q ⟨x, hx⟩).1 ≠ a := (q ⟨x, hx⟩).2
               simp [hx, hpre, hqne_b, hqne_a]
         right_inv := fun y => by
           by_cases hyb : y = b
           · simp [hyb]
           · by_cases hya : y = a
             · have hne : a ≠ b := Ne.symm hba
               simp [hya, hne, pre.2]
             · have hqne_pre : q.symm ⟨y, hya⟩ ≠ pre := by
                 intro hEq
                 have : (⟨y, hya⟩ : { u // u ≠ a }) = b' := q.symm.injective hEq
                 exact hyb (congr_arg Subtype.val this)
               simp [hyb, hya, (q.symm ⟨y, hya⟩).2, hqne_pre] },
       by simp⟩
  left_inv p := by
    rcases p with ⟨p, rfl⟩
    ext x
    by_cases hba : p a = a
    · simp only [hba, ↓reduceDIte, Equiv.coe_fn_mk]
      by_cases hx : x = a
      · subst hx; simp [hba]
      · have hpx : p x ≠ a := fun h => hx (p.injective (h.trans hba.symm))
        simp [hx, splicePerm, hpx]
    · simp only [hba, ↓reduceDIte, Equiv.coe_fn_mk]
      by_cases hx : x = a
      · subst hx; simp
      · have hpre_iff : (⟨x, hx⟩ : { u // u ≠ a }) = (splicePerm a p).symm ⟨p a, hba⟩ ↔ p x = a := by
          constructor
          · intro h
            have h1 := congr_arg (splicePerm a p) h
            rw [Equiv.apply_symm_apply] at h1
            have h2 := congr_arg Subtype.val h1
            dsimp only [splicePerm, Equiv.coe_fn_mk] at h2
            by_cases hpx : p x = a
            · exact hpx
            · simp only [hpx, ↓reduceDIte] at h2
              exact absurd (p.injective h2) hx
          · intro hpx
            apply (Equiv.eq_symm_apply (splicePerm a p)).mpr
            ext
            simp [splicePerm, hpx]
        by_cases hpx : p x = a
        · have hpre : (⟨x, hx⟩ : { u // u ≠ a }) = (splicePerm a p).symm ⟨p a, hba⟩ := hpre_iff.mpr hpx
          simp [hx, hpre, hpx]
        · have hpre : (⟨x, hx⟩ : { u // u ≠ a }) ≠ (splicePerm a p).symm ⟨p a, hba⟩ := fun h => hpx (hpre_iff.mp h)
          simp only [hx, ↓reduceDIte, hpre, ↓reduceIte]
          simp [splicePerm, hpx]
  right_inv q := by
    ext ⟨x, hx⟩
    by_cases hba : b = a
    · simp only [hba, ↓reduceDIte, splicePerm, Equiv.coe_fn_mk]
      have hne : (q ⟨x, hx⟩).1 ≠ a := (q ⟨x, hx⟩).2
      simp [hx, hne]
    · simp only [hba, ↓reduceDIte, splicePerm, Equiv.coe_fn_mk]
      by_cases hpre : (⟨x, hx⟩ : { u // u ≠ a }) = q.symm ⟨b, hba⟩
      · simp only [hx, ↓reduceDIte, hpre, ↓reduceIte]
        have : (q (q.symm ⟨b, hba⟩)).1 = b := congr_arg Subtype.val (Equiv.apply_symm_apply q ⟨b, hba⟩)
        exact this.symm
      · have hne : (q ⟨x, hx⟩).1 ≠ a := (q ⟨x, hx⟩).2
        simp [hx, hpre, hne]

/-- **Theorem 2 (One-Step Cycle-Contraction Sum Identity)**:
For any `a : α`, `d : ℕ`, and any function `G : Equiv.Perm {x // x ≠ a} → ℕ`:
`∑ p : Perm α, (if p a = a then d else 1) * G (splicePerm a p) = (d + (|α| - 1)) * ∑ q, G q`. -/
theorem sum_perm_splice {α : Type*} [Fintype α] [DecidableEq α] (a : α) (d : ℕ)
    (G : Equiv.Perm { x : α // x ≠ a } → ℕ) :
    ∑ p : Equiv.Perm α, (if p a = a then d else 1) * G (splicePerm a p) =
    (d + (Fintype.card α - 1)) * ∑ q : Equiv.Perm { x : α // x ≠ a }, G q := by
  classical
  have hpart :
      ∑ p : Equiv.Perm α, (if p a = a then d else 1) * G (splicePerm a p) =
      ∑ b : α, ∑ p : { p : Equiv.Perm α // p a = b },
        (if b = a then d else 1) * G (splicePerm a p.1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Equiv.Perm α => p a)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcongr : ∑ i ∈ Finset.univ.filter (fun p : Equiv.Perm α => p a = b),
        (if i a = a then d else 1) * G (splicePerm a i) =
      ∑ i ∈ Finset.univ.filter (fun p : Equiv.Perm α => p a = b),
        (if b = a then d else 1) * G (splicePerm a i) := by
      refine Finset.sum_congr rfl fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [hp]
    rw [hcongr]
    exact Finset.sum_subtype (p := fun p : Equiv.Perm α => p a = b)
      (Finset.univ.filter fun p : Equiv.Perm α => p a = b)
      (fun p => by simp) (fun p => (if b = a then d else 1) * G (splicePerm a p))
  rw [hpart]
  have hinner : ∀ b : α,
      ∑ p : { p : Equiv.Perm α // p a = b }, (if b = a then d else 1) * G (splicePerm a p.1) =
      (if b = a then d else 1) * ∑ q : Equiv.Perm { x : α // x ≠ a }, G q := by
    intro b
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (permFiberEquiv a b) _ _ (fun _ => rfl)
  simp_rw [hinner, ← Finset.sum_mul]
  congr 1
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
  have h1 : (Finset.univ.filter fun b : α => b = a).card = 1 := by
    rw [Finset.filter_eq', ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ a) h), Finset.card_singleton]
  have h2 : (Finset.univ.filter fun b : α => ¬ b = a).card = Fintype.card α - 1 := by
    have hadd := Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun b : α => b = a)
    rw [h1, Finset.card_univ] at hadd
    omega
  rw [h1, h2]
  ring

/-! ### 4. Iterated `m`-Step Contraction on `Fin (n + m)` -/

/-- Equivalence between `{x : Fin (n + 1) // x ≠ Fin.last n}` and `Fin n`. -/
def finDropLastEquiv (n : ℕ) : { x : Fin (n + 1) // x ≠ Fin.last n } ≃ Fin n where
  toFun x := ⟨x.1.1, by
    have hlt := x.1.2
    have hne : x.1.1 ≠ n := fun h => x.2 (Fin.ext h)
    omega⟩
  invFun i := ⟨⟨i.1, by omega⟩, fun h => by
    have := congr_arg Fin.val h
    simp [Fin.last] at this
    omega⟩
  left_inv x := by ext; rfl
  right_inv i := by ext; rfl

/-- Splice out the last element `Fin.last n` of a permutation on `Fin (n + 1)`. -/
def spliceLast {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : Equiv.Perm (Fin n) :=
  (finDropLastEquiv n).symm.trans ((splicePerm (Fin.last n) p).trans (finDropLastEquiv n))

/-- Iteratively splice out the last `m` elements of a permutation on `Fin (n + m)`,
returning `(loops_closed, reduced_perm_on_Fin_n)`. -/
def contractLast : ∀ {n m : ℕ}, Equiv.Perm (Fin (n + m)) → ℕ × Equiv.Perm (Fin n)
  | _, 0, p => (0, p)
  | n, m + 1, p =>
    let closed := if p (Fin.last (n + m)) = Fin.last (n + m) then 1 else 0
    let (l, q) := contractLast (n := n) (m := m) (spliceLast p)
    (closed + l, q)

/-- **Theorem 3 (Iterated `m`-Step Falling-Factorial Cycle Contraction)**:
For any `n m d : ℕ` and any function `F : Equiv.Perm (Fin n) → ℕ`:
`∑ p : Perm (Fin (n + m)), d ^ (contractLast p).1 * F (contractLast p).2 = falling (d + n + m - 1) m * ∑ q, F q`. -/
theorem sum_perm_contractLast (n : ℕ) : ∀ (m d : ℕ) (F : Equiv.Perm (Fin n) → ℕ),
    ∑ p : Equiv.Perm (Fin (n + m)), d ^ (contractLast p).1 * F (contractLast p).2 =
    falling (d + n + m - 1) m * ∑ q : Equiv.Perm (Fin n), F q
  | 0, d, F => by simp [contractLast, falling]
  | m + 1, d, F => by
    have hstep :
        ∑ p : Equiv.Perm (Fin (n + (m + 1))),
          d ^ (contractLast p).1 * F (contractLast p).2 =
        ∑ p : Equiv.Perm (Fin (n + m + 1)),
          (if p (Fin.last (n + m)) = Fin.last (n + m) then d else 1) *
            (d ^ (contractLast (spliceLast p)).1 * F (contractLast (spliceLast p)).2) := by
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [contractLast]
      split_ifs <;> simp [pow_add, mul_assoc]
    rw [hstep]
    let ePerm : Equiv.Perm { x : Fin (n + m + 1) // x ≠ Fin.last (n + m) } ≃ Equiv.Perm (Fin (n + m)) :=
      Equiv.permCongr (finDropLastEquiv (n + m))
    have hsplice : ∀ p : Equiv.Perm (Fin (n + m + 1)),
        spliceLast p = ePerm (splicePerm (Fin.last (n + m)) p) := fun p => by
      ext i; simp [spliceLast, ePerm, Equiv.permCongr_apply]
    simp_rw [hsplice]
    rw [sum_perm_splice (Fin.last (n + m)) d
      (fun q => d ^ (contractLast (ePerm q)).1 * F (contractLast (ePerm q)).2)]
    have hreidx :
        ∑ q : Equiv.Perm { x : Fin (n + m + 1) // x ≠ Fin.last (n + m) },
          d ^ (contractLast (ePerm q)).1 * F (contractLast (ePerm q)).2 =
        ∑ q : Equiv.Perm (Fin (n + m)),
          d ^ (contractLast q).1 * F (contractLast q).2 :=
      Fintype.sum_equiv ePerm _ _ (fun _ => rfl)
    rw [hreidx, sum_perm_contractLast n m d F]
    have hcard : Fintype.card (Fin (n + m + 1)) - 1 = n + m := by simp
    rw [hcard, falling_succ]
    have h1 : d + n + (m + 1) - 1 = d + (n + m) := by omega
    have h2 : d + (n + m) - 1 = d + n + m - 1 := by omega
    rw [h1, h2, mul_assoc]

end Contraction

end Entanglement.SymPowerComb
