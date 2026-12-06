/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerAlgebra
import Entanglement.SymPowerCombMul
import Entanglement.LowDimK8DoubleCoset

/-!
# Universal `M₁` Cycle-Contraction & `S_k` Summation for Walled Brauer Products

Proves the universal (all `k, d : ℕ`) contraction theorem connecting matrix multiplication
`wbOp (symDual k) π₁ * (wbOp (symDual k) (embedH k p0 p1) * wbOp (symDual k) π₂)`
directly to `SymPowerComb.contractLast` and `SymPowerComb.sum_perm_contractLast`:

1. `card_contractPred_eq`: Exact cardinality of solutions to the `n`-boundary, `m`-bridge
   permutation system is `if ∀ j, inVal ((contractLast p).2 j) = outVal j then d ^ (contractLast p).1 else 0`.
2. `wbOp_mul_embedH1_eq`: For any `π₁, π₂' : Perm (Fin (2k+2))` and `p1 : Perm (Fin k)`,
   eliminating the non-dual middle variables `x|_N` and contracting the `bNum` bridges on `D`
   gives `wbOp (symDual k) π₁ * wbOp (symDual k) (embedH k 1 p1 * π₂') = (d : ℂ) ^ L • wbOp (symDual k) τ`.
3. `sum_p1_symOp_eq`: Summing over `p1 : Perm (Fin k)` factors out `falling (d + k - 1) bNum`
   times the sum over reduced bijections `q : Perm (Fin (k - bNum))`.
-/

open scoped Matrix BigOperators

noncomputable section

namespace Entanglement.LowDimK8

open Entanglement.SymPower Entanglement.SymPowerComb

private lemma perm_inv_apply {α : Type*} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x := by
  simp [Equiv.Perm.inv_def]

private lemma perm_apply_inv {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x := by
  simp [Equiv.Perm.inv_def]

/-! ### 1. Universal `m`-Bridge Contraction Cardinality Lemma -/

/-- The `(n, m)` contraction constraint system on `x : Fin (n + m) → Fin d` for a permutation
`p : Equiv.Perm (Fin (n + m))` and boundary values `inVal, outVal : Fin n → Fin d`. -/
abbrev contractPred {n m d : ℕ} (p : Equiv.Perm (Fin (n + m)))
    (inVal outVal : Fin n → Fin d) (x : Fin (n + m) → Fin d) : Prop :=
  (∀ i : Fin n, x (Fin.castAdd m i) = inVal i) ∧
  (∀ j : Fin (n + m), x (p j) = if h : j.1 < n then outVal ⟨j.1, h⟩ else x j)

/-- **Theorem 1 (Exact Contraction Cardinality)**:
For all `n, m, d`, `p : Perm (Fin (n + m))`, and `inVal, outVal : Fin n → Fin d`, the number of
assignments `x : Fin (n + m) → Fin d` satisfying `contractPred p inVal outVal x` is
`d ^ (contractLast p).1` if `∀ j : Fin n, inVal ((contractLast p).2 j) = outVal j`, and `0` otherwise. -/
theorem card_contractPred_eq (n : ℕ) :
    ∀ (m d : ℕ) (p : Equiv.Perm (Fin (n + m))) (inVal outVal : Fin n → Fin d),
      (Finset.univ.filter (contractPred p inVal outVal)).card =
      if ∀ j : Fin n, inVal ((contractLast p).2 j) = outVal j
      then d ^ (contractLast p).1
      else 0
  | 0, d, p, inVal, outVal => by
    simp only [contractLast, pow_zero]
    have hiff : ∀ x : Fin n → Fin d,
        contractPred (m := 0) p inVal outVal x ↔
        (x = inVal ∧ ∀ j : Fin n, inVal (p j) = outVal j) := by
      intro x
      constructor
      · rintro ⟨h1, h2⟩
        have hx : x = inVal := funext fun i => by simpa using h1 i
        refine ⟨hx, fun j => ?_⟩
        have hj := h2 j
        simpa [hx, j.2] using hj
      · rintro ⟨rfl, h2⟩
        exact ⟨fun i => rfl, fun j => by simpa [j.2] using h2 j⟩
    by_cases hok : ∀ j : Fin n, inVal (p j) = outVal j
    · have hfilt : Finset.univ.filter (contractPred (m := 0) p inVal outVal) = {inVal} := by
        ext x; simp [hiff, hok]
      rw [hfilt, Finset.card_singleton]; simp [hok]
    · have hfilt : Finset.univ.filter (contractPred (m := 0) p inVal outVal) = ∅ := by
        ext x; simp [hiff, hok]
      rw [hfilt, Finset.card_empty]; simp [hok]
  | m + 1, d, p, inVal, outVal => by
    have hlast_not_lt : ¬ (Fin.last (n + m)).1 < n := by simp
    have hcast : ∀ i : Fin n, Fin.castAdd (m + 1) i = Fin.castSucc (Fin.castAdd m i) := fun _ => rfl
    by_cases hfix : p (Fin.last (n + m)) = Fin.last (n + m)
    · -- Case 1: `p (Fin.last (n + m)) = Fin.last (n + m)` (free loop variable, multiplies count by `d`)
      have hsplice : ∀ j : Fin (n + m),
          p (Fin.castSucc j) = Fin.castSucc (spliceLast p j) := by
        intro j
        have hne : Fin.castSucc j ≠ Fin.last (n + m) := Fin.castSucc_ne_last j
        have hpne : p (Fin.castSucc j) ≠ Fin.last (n + m) := fun h => hne (p.injective (h.trans hfix.symm))
        apply Fin.ext
        simp only [Fin.val_castSucc, spliceLast, Equiv.trans_apply, finDropLastEquiv,
          Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, splicePerm]
        have hne' : p ⟨j.1, by omega⟩ ≠ Fin.last (n.add m) := hpne
        rw [dif_neg hne']; rfl
      let e : { x : Fin (n + m + 1) → Fin d // contractPred p inVal outVal x } ≃
          { x' : Fin (n + m) → Fin d // contractPred (spliceLast p) inVal outVal x' } × Fin d :=
        { toFun := fun ⟨x, hx⟩ =>
            (⟨fun i => x (Fin.castSucc i),
              ⟨fun i => by simpa [hcast] using hx.1 i,
               fun j => by
                 have hj := hx.2 (Fin.castSucc j)
                 rw [hsplice j] at hj
                 simpa using hj⟩⟩,
             x (Fin.last (n + m)))
          invFun := fun ⟨⟨x', hx'⟩, v⟩ =>
            ⟨Fin.snoc (α := fun _ => Fin d) x' v,
              ⟨fun i => by simp [hcast, Fin.snoc_castSucc, hx'.1 i],
               fun j => by
                 refine Fin.lastCases ?_ ?_ j
                 · simp [hfix]
                 · intro j'
                   rw [hsplice j', Fin.snoc_castSucc]
                   simpa [Fin.snoc_castSucc] using hx'.2 j'⟩⟩
          left_inv := fun ⟨x, _⟩ => by
            apply Subtype.ext; funext j
            refine Fin.lastCases ?_ ?_ j
            · simp
            · intro j'; simp [Fin.snoc_castSucc]
          right_inv := fun ⟨⟨x', _⟩, v⟩ => by
            ext j
            · simp [Fin.snoc_castSucc]
            · simp }
      have hcard : (Finset.univ.filter (contractPred p inVal outVal)).card =
          (Finset.univ.filter (contractPred (spliceLast p) inVal outVal)).card * d := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact (Fintype.card_congr e).trans (by rw [Fintype.card_prod, Fintype.card_fin])
      rw [hcard, card_contractPred_eq n m d (spliceLast p) inVal outVal]
      simp only [contractLast, hfix, ↓reduceIte]
      split_ifs
      · rw [pow_add, pow_one, mul_comm]
      · simp
    · -- Case 2: `p (Fin.last (n + m)) ≠ Fin.last (n + m)` (bridge variable uniquely determined)
      let a : Fin (n + m) := finDropLastEquiv (n + m) ⟨p (Fin.last (n + m)), hfix⟩
      have ha : Fin.castSucc a = p (Fin.last (n + m)) := Fin.ext rfl
      have hsplice_eq : ∀ j : Fin (n + m),
          p (Fin.castSucc j) = Fin.last (n + m) → spliceLast p j = a := by
        intro j hj
        apply Fin.ext
        simp only [spliceLast, Equiv.trans_apply, finDropLastEquiv,
          Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, splicePerm]
        have hj' : p ⟨j.1, by omega⟩ = Fin.last (n.add m) := hj
        rw [dif_pos hj']; rfl
      have hsplice_ne : ∀ j : Fin (n + m),
          p (Fin.castSucc j) ≠ Fin.last (n + m) → p (Fin.castSucc j) = Fin.castSucc (spliceLast p j) := by
        intro j hj
        apply Fin.ext
        simp only [Fin.val_castSucc, spliceLast, Equiv.trans_apply, finDropLastEquiv,
          Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, splicePerm]
        have hj' : p ⟨j.1, by omega⟩ ≠ Fin.last (n.add m) := hj
        rw [dif_neg hj']; rfl
      let e : { x : Fin (n + m + 1) → Fin d // contractPred p inVal outVal x } ≃
          { x' : Fin (n + m) → Fin d // contractPred (spliceLast p) inVal outVal x' } :=
        { toFun := fun ⟨x, hx⟩ =>
            ⟨fun i => x (Fin.castSucc i),
              ⟨fun i => by simpa [hcast] using hx.1 i,
               fun j => by
                 have hlast_eq : x (Fin.castSucc a) = x (Fin.last (n + m)) := by
                   rw [ha]
                   have hl := hx.2 (Fin.last (n + m))
                   simpa [hlast_not_lt] using hl
                 have hj := hx.2 (Fin.castSucc j)
                 by_cases hjl : p (Fin.castSucc j) = Fin.last (n + m)
                 · rw [hsplice_eq j hjl]
                   change x (Fin.castSucc a) = _
                   rw [hlast_eq, ← hjl]
                   simpa using hj
                 · rw [hsplice_ne j hjl] at hj
                   simpa using hj⟩⟩
          invFun := fun ⟨x', hx'⟩ =>
            ⟨Fin.snoc (α := fun _ => Fin d) x' (x' a),
              ⟨fun i => by simp [hcast, Fin.snoc_castSucc, hx'.1 i],
               fun j => by
                 refine Fin.lastCases ?_ ?_ j
                 · change (Fin.snoc (α := fun _ => Fin d) x' (x' a)) (p (Fin.last (n + m))) = _
                   rw [← ha, Fin.snoc_castSucc]
                   simp
                 · intro j'
                   by_cases hjl : p (Fin.castSucc j') = Fin.last (n + m)
                   · rw [hjl]
                     change (Fin.snoc (α := fun _ => Fin d) x' (x' a)) (Fin.last (n + m)) = _
                     rw [Fin.snoc_last, ← hsplice_eq j' hjl]
                     simpa [Fin.snoc_castSucc] using hx'.2 j'
                   · rw [hsplice_ne j' hjl, Fin.snoc_castSucc]
                     simpa [Fin.snoc_castSucc] using hx'.2 j'⟩⟩
          left_inv := fun ⟨x, hx⟩ => by
            apply Subtype.ext; funext j
            refine Fin.lastCases ?_ ?_ j
            · change (Fin.snoc (α := fun _ => Fin d) (fun i => x (Fin.castSucc i)) (x (Fin.castSucc a)))
                (Fin.last (n + m)) = x (Fin.last (n + m))
              rw [Fin.snoc_last, ha]
              have hl := hx.2 (Fin.last (n + m))
              simpa [hlast_not_lt] using hl
            · intro j'; simp [Fin.snoc_castSucc]
          right_inv := fun ⟨x', _⟩ => by
            apply Subtype.ext; funext j; simp [Fin.snoc_castSucc] }
      have hcard : (Finset.univ.filter (contractPred p inVal outVal)).card =
          (Finset.univ.filter (contractPred (spliceLast p) inVal outVal)).card := by
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        exact Fintype.card_congr e
      rw [hcard, card_contractPred_eq n m d (spliceLast p) inVal outVal]
      simp only [contractLast, hfix, ↓reduceIte, zero_add]

/-! ### 2. Universal Bipartite Contraction of `wbOp π₁ * wbOp (embedH 1 p1 * π₂')` -/

section WbContract

variable (k : ℕ) (π₁ π₂' : Equiv.Perm (Fin (2 * k + 2)))

/-- The dual block `D = { m | symDual k m = true }` (block 1, size `k`). -/
abbrev DualSlot (k : ℕ) := { m : Fin (2 * k + 2) // symDual k m = true }

/-- The non-dual slots `N = { m | symDual k m = false }` (blocks 0, 2, 3, size `k + 2`). -/
abbrev NonDualSlot (k : ℕ) := { m : Fin (2 * k + 2) // symDual k m = false }

/-- Canonical equivalence `Fin k ≃ DualSlot k` (`i ↦ k + i`). -/
def finToDual (k : ℕ) : Fin k ≃ DualSlot k where
  toFun i := ⟨⟨k + i.1, by omega⟩, by simp only [symDual, decide_eq_true_eq]; omega⟩
  invFun m := ⟨m.1.1 - k, by have hm := m.2; simp only [symDual, decide_eq_true_eq] at hm; omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv m := Subtype.ext (Fin.ext (by
    have hm := m.2; simp only [symDual, decide_eq_true_eq] at hm; dsimp; omega))

/-- Action of `embedH k 1 p1` on `DualSlot k`. -/
lemma embedH_one_finToDual (k : ℕ) (p1 : Equiv.Perm (Fin k)) (i : Fin k) :
    embedH k 1 p1 (finToDual k i).1 = (finToDual k (p1 i)).1 := by
  apply Fin.ext
  have h1 : ¬ (k + i.1 < k) := by omega
  have h2 : k + i.1 < 2 * k := by omega
  simp only [embedH, Equiv.coe_fn_mk, finToDual, h1, h2, ↓reduceDIte]
  have hsub : (⟨k + i.1 - k, by omega⟩ : Fin k) = i := Fin.ext (Nat.add_sub_cancel_left k i.1)
  rw [hsub]

lemma embedH_one_nonDual (k : ℕ) (p1 : Equiv.Perm (Fin k)) (m : Fin (2 * k + 2))
    (hm : symDual k m = false) :
    embedH k 1 p1 m = m := by
  simp only [symDual, decide_eq_false_iff_not] at hm
  by_cases h0 : m.1 < k
  · apply Fin.ext; simp [embedH, h0]
  · have h1 : ¬ m.1 < 2 * k := by omega
    simp [embedH, h0, h1]

/-- Left bridge predicate on `D`: `m ∈ D` goes via `π₁` into `N` and then via `π₂'` back into `D`. -/
def isLeftBridge (m : DualSlot k) : Bool :=
  !symDual k (π₁ m.1) && symDual k (π₂' (π₁ m.1))

/-- Right bridge predicate on `D`: `v ∈ D` comes via `π₂'⁻¹` from `N` and via `π₁⁻¹` from `D`. -/
def isRightBridge (v : DualSlot k) : Bool :=
  !symDual k (π₂'⁻¹ v.1) && symDual k (π₁⁻¹ (π₂'⁻¹ v.1))

/-- Number of `M₁`-to-`M₁` bridges induced by `(π₁, π₂')`. -/
def bridgeCount : ℕ :=
  Fintype.card { m : DualSlot k // isLeftBridge k π₁ π₂' m = true }

/-- Bijection between left bridge slots and right bridge slots: `m ↦ π₂' (π₁ m)`. -/
def bridgeEquiv :
    { m : DualSlot k // isLeftBridge k π₁ π₂' m = true } ≃
    { v : DualSlot k // isRightBridge k π₁ π₂' v = true } where
  toFun m :=
    ⟨⟨π₂' (π₁ m.1.1), (Bool.and_eq_true _ _ |>.mp m.2).2⟩, by
      have hm := Bool.and_eq_true _ _ |>.mp m.2
      simp only [isRightBridge, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, ?_⟩
      · simpa [Equiv.Perm.inv_def] using (Bool.not_eq_true' _).mp hm.1
      · simpa [Equiv.Perm.inv_def] using m.1.2⟩
  invFun v :=
    ⟨⟨π₁⁻¹ (π₂'⁻¹ v.1.1), (Bool.and_eq_true _ _ |>.mp v.2).2⟩, by
      have hv := Bool.and_eq_true _ _ |>.mp v.2
      simp only [isLeftBridge, Bool.and_eq_true, Bool.not_eq_true']
      refine ⟨?_, ?_⟩
      · simpa [Equiv.Perm.inv_def] using (Bool.not_eq_true' _).mp hv.1
      · simpa [Equiv.Perm.inv_def] using v.1.2⟩
  left_inv m := by ext; simp [Equiv.Perm.inv_def]
  right_inv v := by ext; simp [Equiv.Perm.inv_def]

lemma card_dualSlot : Fintype.card (DualSlot k) = k :=
  (Fintype.card_congr (finToDual k).symm).trans (Fintype.card_fin k)

lemma bridgeCount_le : bridgeCount k π₁ π₂' ≤ k :=
  (Fintype.card_subtype_le _).trans (le_of_eq (card_dualSlot k))

lemma card_nonLeftBridge :
    Fintype.card { m : DualSlot k // isLeftBridge k π₁ π₂' m = false } =
    k - bridgeCount k π₁ π₂' := by
  have hsum :
      Fintype.card { m : DualSlot k // isLeftBridge k π₁ π₂' m = true } +
      Fintype.card { m : DualSlot k // isLeftBridge k π₁ π₂' m = false } =
      Fintype.card (DualSlot k) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hneg : (Finset.univ.filter fun m : DualSlot k => isLeftBridge k π₁ π₂' m = false) =
        Finset.univ.filter fun m : DualSlot k => ¬ (isLeftBridge k π₁ π₂' m = true) := by
      ext m; simp
    rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [card_dualSlot] at hsum
  unfold bridgeCount; omega

lemma card_nonRightBridge :
    Fintype.card { v : DualSlot k // isRightBridge k π₁ π₂' v = false } =
    k - bridgeCount k π₁ π₂' := by
  have hrb : Fintype.card { v : DualSlot k // isRightBridge k π₁ π₂' v = true } =
      bridgeCount k π₁ π₂' :=
    (Fintype.card_congr (bridgeEquiv k π₁ π₂').symm)
  have hsum :
      Fintype.card { v : DualSlot k // isRightBridge k π₁ π₂' v = true } +
      Fintype.card { v : DualSlot k // isRightBridge k π₁ π₂' v = false } =
      Fintype.card (DualSlot k) := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    have hneg : (Finset.univ.filter fun v : DualSlot k => isRightBridge k π₁ π₂' v = false) =
        Finset.univ.filter fun v : DualSlot k => ¬ (isRightBridge k π₁ π₂' v = true) := by
      ext v; simp
    rw [hneg, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  rw [card_dualSlot, hrb] at hsum
  omega

/-- Aligned equivalence `Fin ((k - b) + b) ≃ DualSlot k` placing non-left-bridges first
and left-bridges last. -/
def alignL : Fin ((k - bridgeCount k π₁ π₂') + bridgeCount k π₁ π₂') ≃ DualSlot k :=
  let eNon : Fin (k - bridgeCount k π₁ π₂') ≃ { m : DualSlot k // isLeftBridge k π₁ π₂' m = false } :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_nonLeftBridge])
  let eBr : Fin (bridgeCount k π₁ π₂') ≃ { m : DualSlot k // isLeftBridge k π₁ π₂' m = true } :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin]; rfl)
  let eSum : { m : DualSlot k // isLeftBridge k π₁ π₂' m = false } ⊕
      { m : DualSlot k // isLeftBridge k π₁ π₂' m = true } ≃ DualSlot k :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun m => if h : isLeftBridge k π₁ π₂' m = true then Sum.inr ⟨m, h⟩
        else Sum.inl ⟨m, Bool.eq_false_iff.mpr h⟩
      left_inv := fun s => by
        cases s with
        | inl m => simp [m.2]
        | inr m => simp [m.2]
      right_inv := fun m => by dsimp only; split_ifs <;> rfl }
  finSumFinEquiv.symm.trans ((Equiv.sumCongr eNon eBr).trans eSum)

/-- Aligned equivalence `Fin ((k - b) + b) ≃ DualSlot k` placing non-right-bridges first
and right-bridges last, aligned with `alignL` via `bridgeEquiv`. -/
def alignR : Fin ((k - bridgeCount k π₁ π₂') + bridgeCount k π₁ π₂') ≃ DualSlot k :=
  let eNon : Fin (k - bridgeCount k π₁ π₂') ≃ { v : DualSlot k // isRightBridge k π₁ π₂' v = false } :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_nonRightBridge])
  let eBr : Fin (bridgeCount k π₁ π₂') ≃ { v : DualSlot k // isRightBridge k π₁ π₂' v = true } :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin]; rfl) :
      Fin (bridgeCount k π₁ π₂') ≃ { m : DualSlot k // isLeftBridge k π₁ π₂' m = true }).trans
      (bridgeEquiv k π₁ π₂')
  let eSum : { v : DualSlot k // isRightBridge k π₁ π₂' v = false } ⊕
      { v : DualSlot k // isRightBridge k π₁ π₂' v = true } ≃ DualSlot k :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v => if h : isRightBridge k π₁ π₂' v = true then Sum.inr ⟨v, h⟩
        else Sum.inl ⟨v, Bool.eq_false_iff.mpr h⟩
      left_inv := fun s => by
        cases s with
        | inl v => simp [v.2]
        | inr v => simp [v.2]
      right_inv := fun v => by dsimp only; split_ifs <;> rfl }
  finSumFinEquiv.symm.trans ((Equiv.sumCongr eNon eBr).trans eSum)

lemma alignL_castAdd_nonBridge (i : Fin (k - bridgeCount k π₁ π₂')) :
    isLeftBridge k π₁ π₂' (alignL k π₁ π₂' (Fin.castAdd (bridgeCount k π₁ π₂') i)) = false := by
  simp only [alignL, Equiv.trans_apply]
  have h : finSumFinEquiv.symm (Fin.castAdd (bridgeCount k π₁ π₂') i) = Sum.inl i := by
    apply finSumFinEquiv.injective; simp
  rw [h]
  exact ((Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_nonLeftBridge]) :
    Fin (k - bridgeCount k π₁ π₂') ≃ { m : DualSlot k // isLeftBridge k π₁ π₂' m = false }) i).2

lemma alignR_castAdd_nonBridge (j : Fin (k - bridgeCount k π₁ π₂')) :
    isRightBridge k π₁ π₂' (alignR k π₁ π₂' (Fin.castAdd (bridgeCount k π₁ π₂') j)) = false := by
  simp only [alignR, Equiv.trans_apply]
  have h : finSumFinEquiv.symm (Fin.castAdd (bridgeCount k π₁ π₂') j) = Sum.inl j := by
    apply finSumFinEquiv.injective; simp
  rw [h]
  exact ((Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_nonRightBridge]) :
    Fin (k - bridgeCount k π₁ π₂') ≃ { v : DualSlot k // isRightBridge k π₁ π₂' v = false }) j).2

lemma alignL_natAdd_bridge (t : Fin (bridgeCount k π₁ π₂')) :
    isLeftBridge k π₁ π₂' (alignL k π₁ π₂' (Fin.natAdd (k - bridgeCount k π₁ π₂') t)) = true := by
  simp only [alignL, Equiv.trans_apply]
  have h : finSumFinEquiv.symm (Fin.natAdd (k - bridgeCount k π₁ π₂') t) = Sum.inr t := by
    apply finSumFinEquiv.injective; simp
  rw [h]
  exact ((Fintype.equivOfCardEq (by rw [Fintype.card_fin]; rfl) :
    Fin (bridgeCount k π₁ π₂') ≃ { m : DualSlot k // isLeftBridge k π₁ π₂' m = true }) t).2

lemma alignR_natAdd_eq_bridge (t : Fin (bridgeCount k π₁ π₂')) :
    (alignR k π₁ π₂' (Fin.natAdd (k - bridgeCount k π₁ π₂') t)).1 =
    π₂' (π₁ (alignL k π₁ π₂' (Fin.natAdd (k - bridgeCount k π₁ π₂') t)).1) := by
  simp only [alignR, alignL, Equiv.trans_apply]
  have h : finSumFinEquiv.symm (Fin.natAdd (k - bridgeCount k π₁ π₂') t) = Sum.inr t := by
    apply finSumFinEquiv.injective; simp
  rw [h]
  rfl

lemma alignL_symm_lt_of_nonBridge (u : DualSlot k) (hu : isLeftBridge k π₁ π₂' u = false) :
    ((alignL k π₁ π₂').symm u).1 < k - bridgeCount k π₁ π₂' := by
  by_contra hge
  have hge' : k - bridgeCount k π₁ π₂' ≤ ((alignL k π₁ π₂').symm u).1 := Nat.le_of_not_lt hge
  let t : Fin (bridgeCount k π₁ π₂') := ⟨((alignL k π₁ π₂').symm u).1 - (k - bridgeCount k π₁ π₂'), by omega⟩
  have hidx : (alignL k π₁ π₂').symm u = Fin.natAdd (k - bridgeCount k π₁ π₂') t :=
    Fin.ext (by simp [t]; omega)
  have hueq : u = alignL k π₁ π₂' (Fin.natAdd (k - bridgeCount k π₁ π₂') t) := by
    rw [← hidx, Equiv.apply_symm_apply]
  have hlb := alignL_natAdd_bridge k π₁ π₂' t
  rw [← hueq, hu] at hlb
  exact Bool.false_ne_true hlb

lemma alignR_symm_lt_of_nonBridge (v : DualSlot k) (hv : isRightBridge k π₁ π₂' v = false) :
    ((alignR k π₁ π₂').symm v).1 < k - bridgeCount k π₁ π₂' := by
  by_contra hge
  have hge' : k - bridgeCount k π₁ π₂' ≤ ((alignR k π₁ π₂').symm v).1 := Nat.le_of_not_lt hge
  let t : Fin (bridgeCount k π₁ π₂') := ⟨((alignR k π₁ π₂').symm v).1 - (k - bridgeCount k π₁ π₂'), by omega⟩
  have hidx : (alignR k π₁ π₂').symm v = Fin.natAdd (k - bridgeCount k π₁ π₂') t :=
    Fin.ext (by simp [t]; omega)
  have hveq : v = alignR k π₁ π₂' (Fin.natAdd (k - bridgeCount k π₁ π₂') t) := by
    rw [← hidx, Equiv.apply_symm_apply]
  have hbr := alignR_natAdd_eq_bridge k π₁ π₂' t
  have hlb := alignL_natAdd_bridge k π₁ π₂' t
  rw [← hveq] at hbr
  have hv_true : isRightBridge k π₁ π₂' v = true := by
    have h1 := (Bool.and_eq_true _ _).mp hlb
    simp only [isRightBridge, hbr, Equiv.Perm.inv_def, Equiv.symm_apply_apply,
      Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨(Bool.not_eq_true' _).mp h1.1, (alignL k π₁ π₂' _).2⟩
  rw [hv] at hv_true
  exact Bool.false_ne_true hv_true

/-- Target `b`-slot (`r` if dual, `c` if non-dual) of a non-left-bridge dual slot `m`:
if `π₁ m ∈ D`, it is `π₁ m`; otherwise `π₂' (π₁ m) ∈ N`. -/
def leftTarget (m : DualSlot k) : Fin (2 * k + 2) :=
  if symDual k (π₁ m.1) then π₁ m.1 else π₂' (π₁ m.1)

/-- Source `a`-slot (`c` if dual, `r` if non-dual) of a non-right-bridge dual slot `v`:
if `π₂'⁻¹ v ∈ D`, it is `π₂'⁻¹ v`; otherwise `π₁⁻¹ (π₂'⁻¹ v) ∈ N`. -/
def rightSource (v : DualSlot k) : Fin (2 * k + 2) :=
  if symDual k (π₂'⁻¹ v.1) then π₂'⁻¹ v.1 else π₁⁻¹ (π₂'⁻¹ v.1)

/-- Forward map of `reducedPerm`. -/
def reducedToFun (q : Equiv.Perm (Fin (k - bridgeCount k π₁ π₂'))) (m : Fin (2 * k + 2)) :
    Fin (2 * k + 2) :=
  let b := bridgeCount k π₁ π₂'
  if hm : symDual k m = false then
    if h1 : symDual k (π₁ m) = true then π₁ m
    else if h2 : symDual k (π₂' (π₁ m)) = false then π₂' (π₁ m)
    else
      let v : DualSlot k := ⟨π₂' (π₁ m), Bool.eq_true_of_not_eq_false h2⟩
      have hv : isRightBridge k π₁ π₂' v = false := by
        simp [isRightBridge, v, Equiv.Perm.inv_def, hm]
      leftTarget k π₁ π₂' (alignL k π₁ π₂' (Fin.castAdd b (q ⟨((alignR k π₁ π₂').symm v).1,
        alignR_symm_lt_of_nonBridge k π₁ π₂' v hv⟩)))
  else
    if h2 : symDual k (π₂' m) = false then π₂' m
    else
      let v : DualSlot k := ⟨π₂' m, Bool.eq_true_of_not_eq_false h2⟩
      have hv : isRightBridge k π₁ π₂' v = false := by
        have hm_t : symDual k m = true := Bool.eq_true_of_not_eq_false hm
        simp [isRightBridge, v, Equiv.Perm.inv_def, hm_t]
      leftTarget k π₁ π₂' (alignL k π₁ π₂' (Fin.castAdd b (q ⟨((alignR k π₁ π₂').symm v).1,
        alignR_symm_lt_of_nonBridge k π₁ π₂' v hv⟩)))

/-- Inverse map of `reducedPerm`. -/
def reducedInvFun (q : Equiv.Perm (Fin (k - bridgeCount k π₁ π₂'))) (w : Fin (2 * k + 2)) :
    Fin (2 * k + 2) :=
  let b := bridgeCount k π₁ π₂'
  if hw : symDual k w = true then
    if h1 : symDual k (π₁⁻¹ w) = false then π₁⁻¹ w
    else
      let u : DualSlot k := ⟨π₁⁻¹ w, Bool.eq_true_of_not_eq_false h1⟩
      have hu : isLeftBridge k π₁ π₂' u = false := by
        simp [isLeftBridge, u, Equiv.Perm.inv_def, hw]
      rightSource k π₁ π₂' (alignR k π₁ π₂' (Fin.castAdd b (q.symm ⟨((alignL k π₁ π₂').symm u).1,
        alignL_symm_lt_of_nonBridge k π₁ π₂' u hu⟩)))
  else
    if h2 : symDual k (π₂'⁻¹ w) = true then π₂'⁻¹ w
    else if h1 : symDual k (π₁⁻¹ (π₂'⁻¹ w)) = false then π₁⁻¹ (π₂'⁻¹ w)
    else
      let u : DualSlot k := ⟨π₁⁻¹ (π₂'⁻¹ w), Bool.eq_true_of_not_eq_false h1⟩
      have hu : isLeftBridge k π₁ π₂' u = false := by
        have hw_f : symDual k w = false := Bool.eq_false_iff.mpr hw
        simp [isLeftBridge, u, Equiv.Perm.inv_def, hw_f]
      rightSource k π₁ π₂' (alignR k π₁ π₂' (Fin.castAdd b (q.symm ⟨((alignL k π₁ π₂').symm u).1,
        alignL_symm_lt_of_nonBridge k π₁ π₂' u hu⟩)))

lemma reducedInvFun_leftTarget (q : Equiv.Perm (Fin (k - bridgeCount k π₁ π₂')))
    (i : Fin (k - bridgeCount k π₁ π₂')) :
    reducedInvFun k π₁ π₂' q (leftTarget k π₁ π₂' (alignL k π₁ π₂' (Fin.castAdd (bridgeCount k π₁ π₂') i))) =
    rightSource k π₁ π₂' (alignR k π₁ π₂' (Fin.castAdd (bridgeCount k π₁ π₂') (q.symm i))) := by
  let b := bridgeCount k π₁ π₂'
  set u : DualSlot k := alignL k π₁ π₂' (Fin.castAdd b i)
  have hu_nb : isLeftBridge k π₁ π₂' u = false := alignL_castAdd_nonBridge k π₁ π₂' i
  have hidx_u : (alignL k π₁ π₂').symm u = Fin.castAdd b i := (alignL k π₁ π₂').symm_apply_apply _
  unfold leftTarget reducedInvFun
  by_cases hdu : symDual k (π₁ u.1) = true
  · simp only [hdu, ↓reduceIte, ↓reduceDIte]
    have hpu : π₁⁻¹ (π₁ u.1) = u.1 := perm_inv_apply π₁ u.1
    have hu_f : ¬ symDual k (π₁⁻¹ (π₁ u.1)) = false := by rw [hpu, u.2]; decide
    rw [dif_neg hu_f]
    have hu_eq : (⟨π₁⁻¹ (π₁ u.1), Bool.eq_true_of_not_eq_false hu_f⟩ : DualSlot k) = u :=
      Subtype.ext hpu
    simp only [hu_eq, hidx_u, Fin.val_castAdd, Fin.eta]
  · simp only [hdu, Bool.false_eq_true, ↓reduceIte]
    have hdu_f : symDual k (π₁ u.1) = false := Bool.eq_false_iff.mpr hdu
    have h2u : symDual k (π₂' (π₁ u.1)) = false := by
      simp only [isLeftBridge, hdu_f, Bool.not_false, Bool.true_and] at hu_nb
      exact hu_nb
    have h2u_nt : ¬ symDual k (π₂' (π₁ u.1)) = true := by rw [h2u]; decide
    have hinv1 : π₂'⁻¹ (π₂' (π₁ u.1)) = π₁ u.1 := perm_inv_apply π₂' (π₁ u.1)
    have hinv2 : π₁⁻¹ (π₁ u.1) = u.1 := perm_inv_apply π₁ u.1
    have hinv1_nt : ¬ symDual k (π₂'⁻¹ (π₂' (π₁ u.1))) = true := by rw [hinv1, hdu_f]; decide
    have hinv2_nf : ¬ symDual k (π₁⁻¹ (π₂'⁻¹ (π₂' (π₁ u.1)))) = false := by
      rw [hinv1, hinv2, u.2]; decide
    rw [dif_neg h2u_nt, dif_neg hinv1_nt, dif_neg hinv2_nf]
    have hu_eq : (⟨π₁⁻¹ (π₂'⁻¹ (π₂' (π₁ u.1))), Bool.eq_true_of_not_eq_false hinv2_nf⟩ : DualSlot k) = u :=
      Subtype.ext (by dsimp only; rw [hinv1, hinv2])
    simp only [hu_eq, hidx_u, Fin.val_castAdd, Fin.eta]

lemma reducedToFun_rightSource (q : Equiv.Perm (Fin (k - bridgeCount k π₁ π₂')))
    (j : Fin (k - bridgeCount k π₁ π₂')) :
    reducedToFun k π₁ π₂' q (rightSource k π₁ π₂' (alignR k π₁ π₂' (Fin.castAdd (bridgeCount k π₁ π₂') j))) =
    leftTarget k π₁ π₂' (alignL k π₁ π₂' (Fin.castAdd (bridgeCount k π₁ π₂') (q j))) := by
  let b := bridgeCount k π₁ π₂'
  set v : DualSlot k := alignR k π₁ π₂' (Fin.castAdd b j)
  have hv_nb : isRightBridge k π₁ π₂' v = false := alignR_castAdd_nonBridge k π₁ π₂' j
  have hidx_v : (alignR k π₁ π₂').symm v = Fin.castAdd b j := (alignR k π₁ π₂').symm_apply_apply _
  unfold rightSource reducedToFun
  by_cases hdv : symDual k (π₂'⁻¹ v.1) = true
  · simp only [hdv, ↓reduceIte]
    have hdv_nf : ¬ symDual k (π₂'⁻¹ v.1) = false := by rw [hdv]; decide
    have hpv : π₂' (π₂'⁻¹ v.1) = v.1 := perm_apply_inv π₂' v.1
    have hv_nf : ¬ symDual k (π₂' (π₂'⁻¹ v.1)) = false := by rw [hpv, v.2]; decide
    simp only [Bool.true_eq_false, ↓reduceDIte]; rw [dif_neg hv_nf]
    have hv_eq : (⟨π₂' (π₂'⁻¹ v.1), Bool.eq_true_of_not_eq_false hv_nf⟩ : DualSlot k) = v :=
      Subtype.ext hpv
    simp only [hv_eq, hidx_v, Fin.val_castAdd, Fin.eta]
  · simp only [hdv, Bool.false_eq_true, ↓reduceIte]
    have hdv_f : symDual k (π₂'⁻¹ v.1) = false := Bool.eq_false_iff.mpr hdv
    have h1v : symDual k (π₁⁻¹ (π₂'⁻¹ v.1)) = false := by
      simp only [isRightBridge, hdv_f, Bool.not_false, Bool.true_and] at hv_nb
      exact hv_nb
    have hinv1 : π₁ (π₁⁻¹ (π₂'⁻¹ v.1)) = π₂'⁻¹ v.1 := perm_apply_inv π₁ (π₂'⁻¹ v.1)
    have hinv2 : π₂' (π₂'⁻¹ v.1) = v.1 := perm_apply_inv π₂' v.1
    have hinv1_nt : ¬ symDual k (π₁ (π₁⁻¹ (π₂'⁻¹ v.1))) = true := by rw [hinv1, hdv_f]; decide
    have hinv2_nf : ¬ symDual k (π₂' (π₁ (π₁⁻¹ (π₂'⁻¹ v.1)))) = false := by
      rw [hinv1, hinv2, v.2]; decide
    rw [dif_pos h1v, dif_neg hinv1_nt, dif_neg hinv2_nf]
    have hv_eq : (⟨π₂' (π₁ (π₁⁻¹ (π₂'⁻¹ v.1))), Bool.eq_true_of_not_eq_false hinv2_nf⟩ : DualSlot k) = v :=
      Subtype.ext (by dsimp only; rw [hinv1, hinv2])
    simp only [hv_eq, hidx_v, Fin.val_castAdd, Fin.eta]

/-- Given a reduced bijection `q : Perm (Fin (k - bridgeCount k π₁ π₂'))`, construct the
resulting walled-Brauer permutation `reducedPerm k π₁ π₂' q : Perm (Fin (2k+2))`. -/
def reducedPerm (q : Equiv.Perm (Fin (k - bridgeCount k π₁ π₂'))) :
    Equiv.Perm (Fin (2 * k + 2)) where
  toFun := reducedToFun k π₁ π₂' q
  invFun := reducedInvFun k π₁ π₂' q
  left_inv m := by
    let b := bridgeCount k π₁ π₂'
    unfold reducedToFun
    by_cases hm : symDual k m = false
    · rw [dif_pos hm]
      by_cases h1 : symDual k (π₁ m) = true
      · rw [dif_pos h1]
        unfold reducedInvFun
        rw [dif_pos h1, dif_pos (by rw [perm_inv_apply]; exact hm), perm_inv_apply]
      · rw [dif_neg h1]
        by_cases h2 : symDual k (π₂' (π₁ m)) = false
        · rw [dif_pos h2]
          have h2_nt : ¬ symDual k (π₂' (π₁ m)) = true := by rw [h2]; decide
          unfold reducedInvFun
          rw [dif_neg h2_nt, dif_neg (by rw [perm_inv_apply]; exact h1), dif_pos (by rw [perm_inv_apply, perm_inv_apply]; exact hm), perm_inv_apply, perm_inv_apply]
        · rw [dif_neg h2]
          rw [reducedInvFun_leftTarget, Equiv.symm_apply_apply]
          set v : DualSlot k := ⟨π₂' (π₁ m), Bool.eq_true_of_not_eq_false h2⟩
          have hv : isRightBridge k π₁ π₂' v = false := by simp [isRightBridge, v, perm_inv_apply, hm]
          have hcast : Fin.castAdd b ⟨((alignR k π₁ π₂').symm v).1, alignR_symm_lt_of_nonBridge k π₁ π₂' v hv⟩ = (alignR k π₁ π₂').symm v :=
            Fin.ext rfl
          rw [hcast, Equiv.apply_symm_apply]
          unfold rightSource
          have hv1 : π₂'⁻¹ v.1 = π₁ m := perm_inv_apply π₂' (π₁ m)
          have h1f : symDual k (π₁ m) = false := Bool.eq_false_iff.mpr h1
          rw [hv1, h1f]; simp [perm_inv_apply]
    · rw [dif_neg hm]
      have hm_t : symDual k m = true := Bool.eq_true_of_not_eq_false hm
      by_cases h2 : symDual k (π₂' m) = false
      · rw [dif_pos h2]
        have h2_nt : ¬ symDual k (π₂' m) = true := by rw [h2]; decide
        unfold reducedInvFun
        rw [dif_neg h2_nt, dif_pos (by rw [perm_inv_apply]; exact hm_t), perm_inv_apply]
      · rw [dif_neg h2]
        rw [reducedInvFun_leftTarget, Equiv.symm_apply_apply]
        set v : DualSlot k := ⟨π₂' m, Bool.eq_true_of_not_eq_false h2⟩
        have hv : isRightBridge k π₁ π₂' v = false := by simp [isRightBridge, v, perm_inv_apply, hm_t]
        have hcast : Fin.castAdd b ⟨((alignR k π₁ π₂').symm v).1, alignR_symm_lt_of_nonBridge k π₁ π₂' v hv⟩ = (alignR k π₁ π₂').symm v :=
          Fin.ext rfl
        rw [hcast, Equiv.apply_symm_apply]
        unfold rightSource
        have hv1 : π₂'⁻¹ v.1 = m := perm_inv_apply π₂' m
        rw [hv1, hm_t]; simp
  right_inv w := by
    let b := bridgeCount k π₁ π₂'
    unfold reducedInvFun
    by_cases hw : symDual k w = true
    · rw [dif_pos hw]
      by_cases h1 : symDual k (π₁⁻¹ w) = false
      · rw [dif_pos h1]
        unfold reducedToFun
        rw [dif_pos h1, dif_pos (by rw [perm_apply_inv]; exact hw), perm_apply_inv]
      · rw [dif_neg h1]
        rw [reducedToFun_rightSource, Equiv.apply_symm_apply]
        set u : DualSlot k := ⟨π₁⁻¹ w, Bool.eq_true_of_not_eq_false h1⟩
        have hu : isLeftBridge k π₁ π₂' u = false := by simp [isLeftBridge, u, perm_apply_inv, hw]
        have hcast : Fin.castAdd b ⟨((alignL k π₁ π₂').symm u).1, alignL_symm_lt_of_nonBridge k π₁ π₂' u hu⟩ = (alignL k π₁ π₂').symm u :=
          Fin.ext rfl
        rw [hcast, Equiv.apply_symm_apply]
        unfold leftTarget
        have hu1 : π₁ u.1 = w := perm_apply_inv π₁ w
        rw [hu1, hw]; simp
    · rw [dif_neg hw]
      have hw_f : symDual k w = false := Bool.eq_false_iff.mpr hw
      by_cases h2 : symDual k (π₂'⁻¹ w) = true
      · rw [dif_pos h2]
        have h2_nf : ¬ symDual k (π₂'⁻¹ w) = false := by rw [h2]; decide
        unfold reducedToFun
        rw [dif_neg h2_nf, dif_pos (by rw [perm_apply_inv]; exact hw_f), perm_apply_inv]
      · rw [dif_neg h2]
        by_cases h1 : symDual k (π₁⁻¹ (π₂'⁻¹ w)) = false
        · rw [dif_pos h1]
          unfold reducedToFun
          rw [dif_pos h1, dif_neg (by rw [perm_apply_inv]; exact h2), dif_pos (by rw [perm_apply_inv, perm_apply_inv]; exact hw_f), perm_apply_inv, perm_apply_inv]
        · rw [dif_neg h1]
          rw [reducedToFun_rightSource, Equiv.apply_symm_apply]
          set u : DualSlot k := ⟨π₁⁻¹ (π₂'⁻¹ w), Bool.eq_true_of_not_eq_false h1⟩
          have hu : isLeftBridge k π₁ π₂' u = false := by simp [isLeftBridge, u, perm_apply_inv, hw_f]
          have hcast : Fin.castAdd b ⟨((alignL k π₁ π₂').symm u).1, alignL_symm_lt_of_nonBridge k π₁ π₂' u hu⟩ = (alignL k π₁ π₂').symm u :=
            Fin.ext rfl
          rw [hcast, Equiv.apply_symm_apply]
          unfold leftTarget
          have hu1 : π₁ u.1 = π₂'⁻¹ w := perm_apply_inv π₁ (π₂'⁻¹ w)
          have h2f : symDual k (π₂'⁻¹ w) = false := Bool.eq_false_iff.mpr h2
          rw [hu1, h2f]; simp [perm_apply_inv]

/-- Reindex `p1 : Perm (Fin k)` into `Perm (Fin ((k - b) + b))` via `alignR` and `alignL`. -/
def alignedP1 (p1 : Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin ((k - bridgeCount k π₁ π₂') + bridgeCount k π₁ π₂')) :=
  let P1 : Equiv.Perm (DualSlot k) := (finToDual k).symm.trans (p1.trans (finToDual k))
  (alignR k π₁ π₂').trans (P1.trans (alignL k π₁ π₂').symm)

/-- `alignedP1` is a bijection `Perm (Fin k) ≃ Perm (Fin ((k - b) + b))`. -/
def alignedP1Equiv :
    Equiv.Perm (Fin k) ≃ Equiv.Perm (Fin ((k - bridgeCount k π₁ π₂') + bridgeCount k π₁ π₂')) where
  toFun := alignedP1 k π₁ π₂'
  invFun p :=
    let P1 : Equiv.Perm (DualSlot k) := (alignR k π₁ π₂').symm.trans (p.trans (alignL k π₁ π₂'))
    (finToDual k).trans (P1.trans (finToDual k).symm)
  left_inv p1 := by ext i; simp [alignedP1]
  right_inv p := by ext j; simp [alignedP1]

/-- **Theorem 2 (Universal Walled Brauer Product via `contractLast`)**:
For any `k, d : ℕ`, `π₁, π₂' : Perm (Fin (2k+2))`, and `p1 : Perm (Fin k)`:
`wbOp (symDual k) π₁ * wbOp (symDual k) (embedH k 1 p1 * π₂')` equals
`(d : ℂ) ^ (contractLast (alignedP1 k π₁ π₂' p1)).1 • wbOp (symDual k) (reducedPerm k π₁ π₂' (contractLast (alignedP1 k π₁ π₂' p1)).2)`. -/
theorem wbOp_mul_embedH1_eq (d : ℕ) (p1 : Equiv.Perm (Fin k)) :
    wbOp (d := d) (symDual k) π₁ * wbOp (d := d) (symDual k) (embedH k 1 p1 * π₂') =
    (d : ℂ) ^ (contractLast (alignedP1 k π₁ π₂' p1)).1 •
      wbOp (d := d) (symDual k) (reducedPerm k π₁ π₂' (contractLast (alignedP1 k π₁ π₂' p1)).2) := by
  classical
  let b := bridgeCount k π₁ π₂'
  let aL := alignL k π₁ π₂'
  let aR := alignR k π₁ π₂'
  let p := alignedP1 k π₁ π₂' p1
  let L := (contractLast p).1
  let q := (contractLast p).2
  let τ := reducedPerm k π₁ π₂' q
  let σ := embedH k 1 p1 * π₂'
  ext r c
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, wbOp, Matrix.of_apply]
  let aVal : Fin (2 * k + 2) → Fin d := fun m => if symDual k m then c m else r m
  let bVal : Fin (2 * k + 2) → Fin d := fun m => if symDual k m then r m else c m
  let inVal : Fin (k - b) → Fin d := fun i => bVal (leftTarget k π₁ π₂' (aL (Fin.castAdd b i)))
  let outVal : Fin (k - b) → Fin d := fun j => aVal (rightSource k π₁ π₂' (aR (Fin.castAdd b j)))
  let P (x : Fin (2 * k + 2) → Fin d) : Prop :=
    (∀ m : Fin (2 * k + 2),
      (if symDual k m then x m else r m) = (if symDual k (π₁ m) then r (π₁ m) else x (π₁ m))) ∧
    (∀ m : Fin (2 * k + 2),
      (if symDual k m then c m else x m) = (if symDual k (σ m) then x (σ m) else c (σ m)))
  let Bnd : Prop :=
    (∀ m : Fin (2 * k + 2), symDual k m = false → symDual k (π₁ m) = true → r m = r (π₁ m)) ∧
    (∀ m : Fin (2 * k + 2), symDual k m = true → symDual k (π₂' m) = false → c m = c (π₂' m)) ∧
    (∀ u : Fin (2 * k + 2), symDual k u = false → symDual k (π₁⁻¹ u) = false → symDual k (π₂' u) = false →
      r (π₁⁻¹ u) = c (π₂' u))
  have hsum_card :
      ∑ x : Fin (2 * k + 2) → Fin d,
        (if ∀ m : Fin (2 * k + 2), (if symDual k m then x m else r m) = (if symDual k (π₁ m) then r (π₁ m) else x (π₁ m))
          then (1 : ℂ) else 0) *
        (if ∀ m : Fin (2 * k + 2), (if symDual k m then c m else x m) = (if symDual k (σ m) then x (σ m) else c (σ m))
          then (1 : ℂ) else 0) =
      ((Finset.univ.filter P).card : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    congr 1; ext x
    by_cases h1 : ∀ m : Fin (2 * k + 2), (if symDual k m then x m else r m) = (if symDual k (π₁ m) then r (π₁ m) else x (π₁ m))
    · by_cases h2 : ∀ m : Fin (2 * k + 2), (if symDual k m then c m else x m) = (if symDual k (σ m) then x (σ m) else c (σ m))
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  rw [hsum_card]
  have hσ_dual : ∀ m, symDual k (σ m) = symDual k (π₂' m) := fun m => symDual_embedH k 1 p1 (π₂' m)
  have hσ_nonDual : ∀ m, symDual k (π₂' m) = false → σ m = π₂' m := fun m hm =>
    embedH_one_nonDual k p1 (π₂' m) hm
  have hσ_dual_eq : ∀ v : DualSlot k, σ (π₂'⁻¹ v.1) = (aL (p (aR.symm v))).1 := by
    intro v
    have h1 : σ (π₂'⁻¹ v.1) = embedH k 1 p1 v.1 := by simp [σ]
    rw [h1]
    have h2 : v = finToDual k ((finToDual k).symm v) := (Equiv.apply_symm_apply _ _).symm
    conv_lhs => rw [h2]
    rw [embedH_one_finToDual]
    simp [p, alignedP1, aL, aR]
  have hτ_iff : (∀ m : Fin (2 * k + 2), aVal m = bVal (τ m)) ↔
      (Bnd ∧ ∀ j : Fin (k - b), inVal (q j) = outVal j) := by
    constructor
    · intro hτ
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro m hm h1
        have h := hτ m
        have hτm : τ m = π₁ m := by
          change reducedToFun k π₁ π₂' q m = π₁ m
          unfold reducedToFun; rw [dif_pos hm, dif_pos h1]
        simpa [aVal, bVal, hm, h1, hτm] using h
      · intro m hm h2
        have h := hτ m
        have hm_nf : ¬ symDual k m = false := by rw [hm]; decide
        have hτm : τ m = π₂' m := by
          change reducedToFun k π₁ π₂' q m = π₂' m
          unfold reducedToFun; rw [dif_neg hm_nf, dif_pos h2]
        simpa [aVal, bVal, hm, h2, hτm] using h
      · intro u hu h1 h2
        have h := hτ (π₁⁻¹ u)
        have hu_nt : ¬ symDual k u = true := by rw [hu]; decide
        have hτm : τ (π₁⁻¹ u) = π₂' u := by
          change reducedToFun k π₁ π₂' q (π₁⁻¹ u) = π₂' u
          unfold reducedToFun
          rw [dif_pos h1, dif_neg (by rw [perm_apply_inv]; exact hu_nt), dif_pos (by rw [perm_apply_inv]; exact h2), perm_apply_inv]
        rw [hτm] at h
        dsimp only [aVal, bVal] at h
        rw [h1, h2] at h; simpa using h
      · intro j
        have h := hτ (rightSource k π₁ π₂' (aR (Fin.castAdd b j)))
        have hτm : τ (rightSource k π₁ π₂' (aR (Fin.castAdd b j))) =
            leftTarget k π₁ π₂' (aL (Fin.castAdd b (q j))) :=
          reducedToFun_rightSource k π₁ π₂' q j
        rw [hτm] at h
        exact h.symm
    · rintro ⟨⟨hB1, hB2, hB3⟩, hq⟩ m
      by_cases hm : symDual k m = false
      · by_cases h1 : symDual k (π₁ m) = true
        · have hτm : τ m = π₁ m := by
            change reducedToFun k π₁ π₂' q m = π₁ m
            unfold reducedToFun; rw [dif_pos hm, dif_pos h1]
          simpa [aVal, bVal, hm, h1, hτm] using hB1 m hm h1
        · by_cases h2 : symDual k (π₂' (π₁ m)) = false
          · have hτm : τ m = π₂' (π₁ m) := by
              change reducedToFun k π₁ π₂' q m = π₂' (π₁ m)
              unfold reducedToFun; rw [dif_pos hm, dif_neg h1, dif_pos h2]
            have h1f : symDual k (π₁ m) = false := Bool.eq_false_iff.mpr h1
            have h3 := hB3 (π₁ m) h1f (by rw [perm_inv_apply]; exact hm) h2
            rw [perm_inv_apply] at h3
            simpa [aVal, bVal, hm, h2, hτm] using h3
          · set v : DualSlot k := ⟨π₂' (π₁ m), Bool.eq_true_of_not_eq_false h2⟩
            have hv : isRightBridge k π₁ π₂' v = false := by
              simp [isRightBridge, v, perm_inv_apply, hm]
            set j : Fin (k - b) := ⟨(aR.symm v).1, alignR_symm_lt_of_nonBridge k π₁ π₂' v hv⟩
            have haR_j : aR (Fin.castAdd b j) = v := by
              have hcast : Fin.castAdd b j = aR.symm v := Fin.ext rfl
              rw [hcast, Equiv.apply_symm_apply]
            have hrv : rightSource k π₁ π₂' v = m := by
              unfold rightSource
              have hv1 : π₂'⁻¹ v.1 = π₁ m := perm_inv_apply π₂' (π₁ m)
              have h1f : symDual k (π₁ m) = false := Bool.eq_false_iff.mpr h1
              rw [hv1, h1f]; simp [perm_inv_apply]
            have hτm : τ m = leftTarget k π₁ π₂' (aL (Fin.castAdd b (q j))) := by
              rw [← hrv, ← haR_j]; exact reducedToFun_rightSource k π₁ π₂' q j
            have hqj := (hq j).symm
            simp only [inVal, outVal, haR_j, hrv] at hqj
            rw [hτm]; exact hqj
      · have hm_t : symDual k m = true := Bool.eq_true_of_not_eq_false hm
        by_cases h2 : symDual k (π₂' m) = false
        · have hτm : τ m = π₂' m := by
            change reducedToFun k π₁ π₂' q m = π₂' m
            unfold reducedToFun; rw [dif_neg hm, dif_pos h2]
          simpa [aVal, bVal, hm_t, h2, hτm] using hB2 m hm_t h2
        · set v : DualSlot k := ⟨π₂' m, Bool.eq_true_of_not_eq_false h2⟩
          have hv : isRightBridge k π₁ π₂' v = false := by
            simp [isRightBridge, v, perm_inv_apply, hm_t]
          set j : Fin (k - b) := ⟨(aR.symm v).1, alignR_symm_lt_of_nonBridge k π₁ π₂' v hv⟩
          have haR_j : aR (Fin.castAdd b j) = v := by
            have hcast : Fin.castAdd b j = aR.symm v := Fin.ext rfl
            rw [hcast, Equiv.apply_symm_apply]
          have hrv : rightSource k π₁ π₂' v = m := by
            unfold rightSource
            have hv1 : π₂'⁻¹ v.1 = m := perm_inv_apply π₂' m
            rw [hv1, hm_t]; simp
          have hτm : τ m = leftTarget k π₁ π₂' (aL (Fin.castAdd b (q j))) := by
            rw [← hrv, ← haR_j]; exact reducedToFun_rightSource k π₁ π₂' q j
          have hqj := (hq j).symm
          simp only [inVal, outVal, haR_j, hrv] at hqj
          rw [hτm]; exact hqj
  by_cases hBnd : Bnd
  · let eX : { x : Fin (2 * k + 2) → Fin d // P x } ≃
        { y : Fin ((k - b) + b) → Fin d // contractPred p inVal outVal y } :=
      { toFun := fun ⟨x, hx1, hx2⟩ =>
          ⟨fun i => x (aL i).1,
            ⟨fun i => by
              set u : DualSlot k := aL (Fin.castAdd b i)
              have hu_nb : isLeftBridge k π₁ π₂' u = false := alignL_castAdd_nonBridge k π₁ π₂' i
              have h1 := hx1 u.1
              simp only [u.2, ↓reduceIte] at h1
              change x u.1 = bVal (leftTarget k π₁ π₂' u)
              unfold bVal leftTarget
              by_cases hdu : symDual k (π₁ u.1) = true
              · simp [hdu] at h1 ⊢; exact h1
              · have hdu_f : symDual k (π₁ u.1) = false := Bool.eq_false_iff.mpr hdu
                have h2u : symDual k (π₂' (π₁ u.1)) = false := by
                  simp only [isLeftBridge, hdu_f, Bool.not_false, Bool.true_and] at hu_nb
                  exact hu_nb
                have h2 := hx2 (π₁ u.1)
                rw [hσ_dual, h2u, hσ_nonDual _ h2u] at h2
                simp only [hdu_f, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
                simp only [h2u, Bool.false_eq_true, ↓reduceIte]
                exact h1.trans h2,
             fun j => by
              set v : DualSlot k := aR j
              have hσv : σ (π₂'⁻¹ v.1) = (aL (p j)).1 := by
                have h := hσ_dual_eq v
                simpa [v] using h
              have h2 := hx2 (π₂'⁻¹ v.1)
              have hσ_t : symDual k (σ (π₂'⁻¹ v.1)) = true := by
                rw [hσv]; exact (aL (p j)).2
              rw [hσ_t, hσv] at h2
              simp only [↓reduceIte] at h2
              change x (aL (p j)).1 = if h : j.1 < k - b then outVal ⟨j.1, h⟩ else x (aL j).1
              by_cases hlt : j.1 < k - b
              · rw [dif_pos hlt]
                have hj : j = Fin.castAdd b ⟨j.1, hlt⟩ := Fin.ext rfl
                have hv_eq : aR (Fin.castAdd b ⟨j.1, hlt⟩) = v := congrArg aR hj.symm
                have hv_nb : isRightBridge k π₁ π₂' v = false := by
                  rw [← hv_eq]; exact alignR_castAdd_nonBridge k π₁ π₂' ⟨j.1, hlt⟩
                change x (aL (p j)).1 = aVal (rightSource k π₁ π₂' (aR (Fin.castAdd b ⟨j.1, hlt⟩)))
                rw [hv_eq]
                unfold aVal rightSource
                by_cases hdv : symDual k (π₂'⁻¹ v.1) = true
                · simp only [hdv, ↓reduceIte] at h2 ⊢; exact h2.symm
                · have hdv_f : symDual k (π₂'⁻¹ v.1) = false := Bool.eq_false_iff.mpr hdv
                  have h1v : symDual k (π₁⁻¹ (π₂'⁻¹ v.1)) = false := by
                    simp only [isRightBridge, hdv_f, Bool.not_false, Bool.true_and] at hv_nb
                    exact hv_nb
                  have h1 := hx1 (π₁⁻¹ (π₂'⁻¹ v.1))
                  rw [perm_apply_inv] at h1
                  simp only [hdv_f, h1v, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
                  exact (h1.trans h2).symm
              · rw [dif_neg hlt]
                let t : Fin b := ⟨j.1 - (k - b), by omega⟩
                have hj : j = Fin.natAdd (k - b) t := Fin.ext (by simp [t]; omega)
                have hbr : v.1 = π₂' (π₁ (aL j).1) := by
                  change (aR j).1 = π₂' (π₁ (aL j).1)
                  rw [hj]; exact alignR_natAdd_eq_bridge k π₁ π₂' t
                have hlb : isLeftBridge k π₁ π₂' (aL j) = true := by
                  rw [hj]; exact alignL_natAdd_bridge k π₁ π₂' t
                have hlb1 : symDual k (π₁ (aL j).1) = false :=
                  (Bool.not_eq_true' _).mp (Bool.and_eq_true _ _ |>.mp hlb).1
                have hv1 : π₂'⁻¹ v.1 = π₁ (aL j).1 := by rw [hbr, perm_inv_apply]
                rw [hv1] at h2
                simp only [hlb1, Bool.false_eq_true, ↓reduceIte] at h2
                have h1 := hx1 (aL j).1
                simp only [(aL j).2, hlb1, Bool.false_eq_true, ↓reduceIte] at h1
                exact (h1.trans h2).symm⟩⟩
        invFun := fun ⟨y, hy1, hy2⟩ =>
          let x : Fin (2 * k + 2) → Fin d := fun m =>
            if hm : symDual k m = true then y (aL.symm ⟨m, hm⟩)
            else if h1 : symDual k (π₁⁻¹ m) = false then r (π₁⁻¹ m)
            else y (aL.symm ⟨π₁⁻¹ m, Bool.eq_true_of_not_eq_false h1⟩)
          have hx_dual : ∀ u : DualSlot k, x u.1 = y (aL.symm u) := fun u => by
            simp [x, u.2]
          ⟨x,
            ⟨fun m => by
              by_cases hm : symDual k m = true
              · simp only [hm, ↓reduceIte]
                by_cases h1 : symDual k (π₁ m) = true
                · simp only [h1, ↓reduceIte]
                  set u : DualSlot k := ⟨m, hm⟩
                  have hu_nb : isLeftBridge k π₁ π₂' u = false := by simp [isLeftBridge, u, h1]
                  have hlt := alignL_symm_lt_of_nonBridge k π₁ π₂' u hu_nb
                  have h1y := hy1 ⟨(aL.symm u).1, hlt⟩
                  have hcast : Fin.castAdd b ⟨(aL.symm u).1, hlt⟩ = aL.symm u := Fin.ext rfl
                  dsimp only [inVal] at h1y
                  rw [hcast, Equiv.apply_symm_apply] at h1y
                  rw [hx_dual u, h1y]
                  simp [bVal, leftTarget, h1, u]
                · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                  have hmf : ¬ symDual k m = false := by rw [hm]; decide
                  dsimp only [x]
                  rw [dif_pos hm, dif_neg h1, perm_inv_apply, dif_neg hmf]
              · have hmf : symDual k m = false := Bool.eq_false_iff.mpr hm
                simp only [hmf, Bool.false_eq_true, ↓reduceIte]
                by_cases h1 : symDual k (π₁ m) = true
                · simp only [h1, ↓reduceIte]; exact hBnd.1 m hmf h1
                · simp only [h1, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [x]
                  rw [dif_neg h1, perm_inv_apply, dif_pos hmf],
             fun m => by
              rw [hσ_dual]
              by_cases hm : symDual k m = true
              · simp only [hm, ↓reduceIte]
                by_cases h2 : symDual k (π₂' m) = true
                · simp only [h2, ↓reduceIte]
                  set v : DualSlot k := ⟨π₂' m, h2⟩
                  have hσv : σ m = (aL (p (aR.symm v))).1 := by
                    have h := hσ_dual_eq v
                    simpa [v, perm_inv_apply] using h
                  rw [hσv, hx_dual, Equiv.symm_apply_apply]
                  have hv_nb : isRightBridge k π₁ π₂' v = false := by
                    simp [isRightBridge, v, perm_inv_apply, hm]
                  have hlt := alignR_symm_lt_of_nonBridge k π₁ π₂' v hv_nb
                  have h2y := hy2 (aR.symm v)
                  rw [dif_pos hlt] at h2y
                  have hcast : Fin.castAdd b ⟨(aR.symm v).1, hlt⟩ = aR.symm v := Fin.ext rfl
                  dsimp only [outVal] at h2y
                  rw [hcast, Equiv.apply_symm_apply] at h2y
                  rw [h2y]
                  unfold aVal rightSource
                  simp [v, perm_inv_apply, hm]
                · have h2f : symDual k (π₂' m) = false := Bool.eq_false_iff.mpr h2
                  simp only [h2f, Bool.false_eq_true, ↓reduceIte, hσ_nonDual m h2f]
                  exact hBnd.2.1 m hm h2f
              · have hmf : symDual k m = false := Bool.eq_false_iff.mpr hm
                simp only [hmf, Bool.false_eq_true, ↓reduceIte]
                by_cases h2 : symDual k (π₂' m) = true
                · simp only [h2, ↓reduceIte]
                  set v : DualSlot k := ⟨π₂' m, h2⟩
                  have hσv : σ m = (aL (p (aR.symm v))).1 := by
                    have h := hσ_dual_eq v
                    simpa [v, perm_inv_apply] using h
                  rw [hσv, hx_dual, Equiv.symm_apply_apply]
                  have h2y := hy2 (aR.symm v)
                  by_cases hlt : (aR.symm v).1 < k - b
                  · rw [dif_pos hlt] at h2y
                    have hcast : Fin.castAdd b ⟨(aR.symm v).1, hlt⟩ = aR.symm v := Fin.ext rfl
                    have hv_nb : isRightBridge k π₁ π₂' v = false := by
                      rw [← Equiv.apply_symm_apply aR v, ← hcast]
                      exact alignR_castAdd_nonBridge k π₁ π₂' _
                    have h1v : symDual k (π₁⁻¹ m) = false := by
                      have : π₂'⁻¹ v.1 = m := perm_inv_apply π₂' m
                      simp only [isRightBridge, this, hmf, Bool.not_false, Bool.true_and] at hv_nb
                      exact hv_nb
                    dsimp only [outVal] at h2y
                    rw [hcast, Equiv.apply_symm_apply] at h2y
                    rw [h2y]
                    dsimp only [x]
                    rw [dif_neg hm, dif_pos h1v]
                    unfold aVal rightSource
                    have : π₂'⁻¹ v.1 = m := perm_inv_apply π₂' m
                    rw [this, hmf]; simp only [Bool.false_eq_true, ↓reduceIte, h1v]
                  · rw [dif_neg hlt] at h2y
                    let t : Fin b := ⟨(aR.symm v).1 - (k - b), by omega⟩
                    have hidx : aR.symm v = Fin.natAdd (k - b) t := Fin.ext (by simp [t]; omega)
                    have hveq : v = aR (Fin.natAdd (k - b) t) := by rw [← hidx, Equiv.apply_symm_apply]
                    have hbr := alignR_natAdd_eq_bridge k π₁ π₂' t
                    rw [← hveq] at hbr
                    have h1' : m = π₁ (aL (Fin.natAdd (k - b) t)).1 := π₂'.injective hbr
                    have hu : π₁⁻¹ m = (aL (Fin.natAdd (k - b) t)).1 := by
                      rw [h1', perm_inv_apply]
                    have h1nf : ¬ symDual k (π₁⁻¹ m) = false := by
                      rw [hu, (aL _).2]; decide
                    rw [h2y, hidx]
                    dsimp only [x]
                    rw [dif_neg hm, dif_neg h1nf]
                    have hueq : (⟨π₁⁻¹ m, Bool.eq_true_of_not_eq_false h1nf⟩ : DualSlot k) = aL (Fin.natAdd (k - b) t) :=
                      Subtype.ext hu
                    rw [hueq, Equiv.symm_apply_apply]
                · have h2f : symDual k (π₂' m) = false := Bool.eq_false_iff.mpr h2
                  simp only [h2f, Bool.false_eq_true, ↓reduceIte, hσ_nonDual m h2f]
                  by_cases h1 : symDual k (π₁⁻¹ m) = false
                  · dsimp only [x]; rw [dif_neg hm, dif_pos h1]
                    exact hBnd.2.2 m hmf h1 h2f
                  · dsimp only [x]; rw [dif_neg hm, dif_neg h1]
                    set u : DualSlot k := ⟨π₁⁻¹ m, Bool.eq_true_of_not_eq_false h1⟩
                    have hu_nb : isLeftBridge k π₁ π₂' u = false := by
                      simp [isLeftBridge, u, perm_apply_inv, h2f]
                    have hlt := alignL_symm_lt_of_nonBridge k π₁ π₂' u hu_nb
                    have h1y := hy1 ⟨(aL.symm u).1, hlt⟩
                    have hcast : Fin.castAdd b ⟨(aL.symm u).1, hlt⟩ = aL.symm u := Fin.ext rfl
                    dsimp only [inVal] at h1y
                    rw [hcast, Equiv.apply_symm_apply] at h1y
                    rw [h1y]
                    unfold bVal leftTarget
                    have hu1 : π₁ u.1 = m := perm_apply_inv π₁ m
                    rw [hu1, hmf]; simp [h2f]⟩⟩
        left_inv := fun ⟨x, hx1, _⟩ => by
          apply Subtype.ext; funext m
          by_cases hm : symDual k m = true
          · simp [hm]
          · simp only [hm, ↓reduceDIte]
            have hmf : symDual k m = false := Bool.eq_false_iff.mpr hm
            have h1 := hx1 (π₁⁻¹ m)
            rw [perm_apply_inv] at h1
            by_cases h1f : symDual k (π₁⁻¹ m) = false
            · simp only [h1f, ↓reduceDIte]
              simp only [h1f, hmf, Bool.false_eq_true, ↓reduceIte] at h1
              exact h1
            · simp only [h1f, ↓reduceDIte, Equiv.apply_symm_apply]
              have h1t : symDual k (π₁⁻¹ m) = true := Bool.eq_true_of_not_eq_false h1f
              simp only [h1t, hmf, Bool.false_eq_true, ↓reduceIte] at h1
              exact h1
        right_inv := fun ⟨y, _⟩ => by
          apply Subtype.ext; funext i
          simp [(aL i).2] }
    have hcard : (Finset.univ.filter P).card =
        (Finset.univ.filter (contractPred p inVal outVal)).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr eX
    rw [hcard, card_contractPred_eq (k - b) b d p inVal outVal]
    change ((if ∀ j : Fin (k - b), inVal (q j) = outVal j then d ^ L else 0 : ℕ) : ℂ) =
      (d : ℂ) ^ L * if ∀ m : Fin (2 * k + 2), aVal m = bVal (τ m) then 1 else 0
    by_cases hqok : ∀ j : Fin (k - b), inVal (q j) = outVal j
    · have hτok : ∀ m : Fin (2 * k + 2), aVal m = bVal (τ m) := hτ_iff.mpr ⟨hBnd, hqok⟩
      simp [hqok, hτok]
    · have hτnok : ¬ ∀ m : Fin (2 * k + 2), aVal m = bVal (τ m) := fun h => hqok (hτ_iff.mp h).2
      simp [hqok, hτnok]
  · have hτnok : ¬ ∀ m : Fin (2 * k + 2), aVal m = bVal (τ m) := fun h => hBnd (hτ_iff.mp h).1
    have hPempty : Finset.univ.filter P = ∅ := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hx1, hx2⟩
      apply hBnd
      refine ⟨fun m hm h1 => ?_, fun m hm h2 => ?_, fun u hu h1 h2 => ?_⟩
      · have h := hx1 m; simp [hm, h1] at h; exact h
      · have h := hx2 m; rw [hσ_dual, h2, hσ_nonDual m h2] at h; simp [hm] at h; exact h
      · have hA := hx1 (π₁⁻¹ u)
        rw [perm_apply_inv, h1, hu] at hA; simp only [Bool.false_eq_true, ↓reduceIte] at hA
        have hB := hx2 u
        rw [hσ_dual, h2, hσ_nonDual u h2] at hB; simp [hu] at hB
        exact hA.trans hB
    change ((Finset.univ.filter P).card : ℂ) =
      (d : ℂ) ^ L * if ∀ m : Fin (2 * k + 2), aVal m = bVal (τ m) then 1 else 0
    simp [hPempty, hτnok]

/-! ### 3. Summing over `p1 : Perm (Fin k)` via `sum_perm_contractLast` -/

/-- **Theorem 3 (`p1`-Summation Formula)**:
For any `k, d : ℕ`, `π₁, π₂' : Perm (Fin (2k+2))`, and any function `G : Perm (Fin (k - b)) → Matrix ι ι ℂ`:
`∑ p1 : Perm (Fin k), (d : ℂ) ^ (contractLast (alignedP1 k π₁ π₂' p1)).1 • G (contractLast (alignedP1 k π₁ π₂' p1)).2`
equals
`((falling (d + k - 1) (bridgeCount k π₁ π₂') : ℕ) : ℂ) • ∑ q, G q`. -/
theorem sum_p1_contractLast_smul {ι : Type*} (d : ℕ)
    (G : Equiv.Perm (Fin (k - bridgeCount k π₁ π₂')) → Matrix ι ι ℂ) :
    ∑ p1 : Equiv.Perm (Fin k),
      (d : ℂ) ^ (contractLast (alignedP1 k π₁ π₂' p1)).1 •
        G (contractLast (alignedP1 k π₁ π₂' p1)).2 =
    ((falling (d + k - 1) (bridgeCount k π₁ π₂') : ℕ) : ℂ) •
      ∑ q : Equiv.Perm (Fin (k - bridgeCount k π₁ π₂')), G q := by
  classical
  let b := bridgeCount k π₁ π₂'
  have hreidx :
      ∑ p1 : Equiv.Perm (Fin k),
        (d : ℂ) ^ (contractLast (alignedP1 k π₁ π₂' p1)).1 •
          G (contractLast (alignedP1 k π₁ π₂' p1)).2 =
      ∑ p : Equiv.Perm (Fin ((k - b) + b)),
        (d : ℂ) ^ (contractLast p).1 • G (contractLast p).2 :=
    Fintype.sum_equiv (alignedP1Equiv k π₁ π₂') _ _ (fun _ => rfl)
  rw [hreidx]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Equiv.Perm (Fin ((k - b) + b)) => (contractLast p).2)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hcongr :
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin ((k - b) + b)) => (contractLast p).2 = q),
        (d : ℂ) ^ (contractLast p).1 • G (contractLast p).2 =
      (∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin ((k - b) + b)) => (contractLast p).2 = q),
        (d : ℂ) ^ (contractLast p).1) • G q := by
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [hp]
  rw [hcongr]
  congr 1
  have hnat :
      ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin ((k - b) + b)) => (contractLast p).2 = q),
        d ^ (contractLast p).1 =
      falling (d + k - 1) b := by
    have h1 := sum_perm_contractLast (k - b) b d (fun r => if r = q then 1 else 0)
    have hL :
        ∑ p : Equiv.Perm (Fin ((k - b) + b)),
          d ^ (contractLast p).1 * (if (contractLast p).2 = q then 1 else 0) =
        ∑ p ∈ Finset.univ.filter (fun p : Equiv.Perm (Fin ((k - b) + b)) => (contractLast p).2 = q),
          d ^ (contractLast p).1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have hR : ∑ r : Equiv.Perm (Fin (k - b)), (if r = q then (1 : ℕ) else 0) = 1 := by
      simp
    rw [hL, hR, mul_one] at h1
    have hkb : k - b + b = k := Nat.sub_add_cancel (bridgeCount_le k π₁ π₂')
    have harg : d + (k - b) + b - 1 = d + k - 1 := by omega
    rw [harg] at h1
    exact h1
  rw [← hnat, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => by simp

/-- **Corollary**: For any `π₁, π₂` and `p0 : Perm (Fin k)`, summing `symProj * (wbOp π₁ * (wbOp (embedH k p0 p1) * wbOp π₂)) * symProj`
over `p1 : Perm (Fin k)` equals `falling (d + k - 1) b • ∑ q, symOp k d 1 (reducedPerm k π₁ (π₂ * embedH k p0 1) q)`. -/
theorem sum_p1_symOp_eq (d : ℕ) (π₁ π₂ : Equiv.Perm (Fin (2 * k + 2))) (p0 : Equiv.Perm (Fin k)) :
    let π₂' := π₂ * embedH k p0 1
    ∑ p1 : Equiv.Perm (Fin k),
      symProj k d * (wbOp (d := d) (symDual k) π₁ *
        (wbOp (d := d) (symDual k) (embedH k p0 p1) * wbOp (d := d) (symDual k) π₂)) *
      symProj k d =
    ((falling (d + k - 1) (bridgeCount k π₁ π₂') : ℕ) : ℂ) •
      ∑ q : Equiv.Perm (Fin (k - bridgeCount k π₁ π₂')),
        symOp k d 1 (reducedPerm k π₁ π₂' q) := by
  intro π₂'
  have hterm : ∀ p1 : Equiv.Perm (Fin k),
      symProj k d * (wbOp (d := d) (symDual k) π₁ *
        (wbOp (d := d) (symDual k) (embedH k p0 p1) * wbOp (d := d) (symDual k) π₂)) *
      symProj k d =
      (d : ℂ) ^ (contractLast (alignedP1 k π₁ π₂' p1)).1 •
        symOp k d 1 (reducedPerm k π₁ π₂' (contractLast (alignedP1 k π₁ π₂' p1)).2) := by
    intro p1
    rw [wbOp_embedH_mul_any k d p0 p1 π₂, mul_assoc (embedH k 1 p1) π₂ (embedH k p0 1)]
    have hmul := wbOp_mul_embedH1_eq k π₁ π₂' d p1
    rw [hmul, Matrix.mul_smul, Matrix.smul_mul]
    simp [symOp]
  simp_rw [hterm]
  exact sum_p1_contractLast_smul k π₁ π₂' d (fun q => symOp k d 1 (reducedPerm k π₁ π₂' q))

end WbContract

end Entanglement.LowDimK8
