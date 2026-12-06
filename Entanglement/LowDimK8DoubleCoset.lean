/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerCombMul

/-!
# Double-Coset & Canonical Contingency-Matrix Bridge for `S_k × S_k ⊂ S_{2k+2}`

Connects `SymPowerCombMul` (`cmat`, `PreservesBlock`, `exists_blockPerms_of_cmat_eq`) to the
`Fin (2 * k + 2)` Young subgroup `S_k × S_k`:
1. `block4 k : Fin (2 * k + 2) → Fin 4`: exact 4-block partition `{0..k-1}, {k..2k-1}, {2k}, {2k+1}`.
2. `embedBlock k p0 p1 : Equiv.Perm (Fin (2 * k + 2))`: exact Young-subgroup embedding matching
   `SymPower.embedH k p0 p1`.
3. `exists_embedBlock_of_preservesBlock`: every `block4 k`-preserving permutation is `embedBlock k p0 p1`.
4. `exists_embedBlock_of_cmat_eq`: equal 4×4 contingency matrices imply `S_k × S_k` double-coset equality.
5. `cmat_inv`: `cmat f f π⁻¹ i j = cmat f f π j i` (adjoint = transpose).
6. `cmat_conj_blockInvolution`: conjugating by a block-label involution permutes rows and columns
   of `cmat` (partial-transpose swap).
-/

open scoped BigOperators

namespace Entanglement.LowDimK8

open Entanglement.SymPowerComb

/-- 4-block labeling on `Fin (2 * k + 2)`:
block `0` = `{0, ..., k - 1}`, block `1` = `{k, ..., 2k - 1}`,
block `2` = `{2k}`, block `3` = `{2k + 1}`. -/
def block4 (k : ℕ) (x : Fin (2 * k + 2)) : Fin 4 :=
  if x.1 < k then 0
  else if x.1 < 2 * k then 1
  else if x.1 = 2 * k then 2
  else 3

/-- Young-subgroup embedding `S_k × S_k → S_{2k+2}` (definitionally identical to `SymPower.embedH`). -/
def embedBlock (k : ℕ) (p0 p1 : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (2 * k + 2)) where
  toFun m :=
    if h0 : m.1 < k then ⟨(p0 ⟨m.1, h0⟩).1, by omega⟩
    else if h1 : m.1 < 2 * k then ⟨k + (p1 ⟨m.1 - k, by omega⟩).1, by omega⟩
    else m
  invFun m :=
    if h0 : m.1 < k then ⟨(p0⁻¹ ⟨m.1, h0⟩).1, by omega⟩
    else if h1 : m.1 < 2 * k then ⟨k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1, by omega⟩
    else m
  left_inv m := by
    by_cases h0 : m.1 < k
    · have hp : (p0 ⟨m.1, h0⟩).1 < k := (p0 ⟨m.1, h0⟩).2
      simp only [h0, ↓reduceDIte, hp]
      apply Fin.ext
      dsimp only
      have harg : (⟨(p0 ⟨m.1, h0⟩).1, hp⟩ : Fin k) = p0 ⟨m.1, h0⟩ := Fin.ext rfl
      rw [harg]; simp
    · by_cases h1 : m.1 < 2 * k
      · have hp1 : ¬ (k + (p1 ⟨m.1 - k, by omega⟩).1 < k) := by omega
        have hp2 : k + (p1 ⟨m.1 - k, by omega⟩).1 < 2 * k := by
          have := (p1 ⟨m.1 - k, by omega⟩).2; omega
        simp only [h0, h1, ↓reduceDIte, hp1, hp2]
        apply Fin.ext
        dsimp only
        have harg : (⟨k + (p1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) = p1 ⟨m.1 - k, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hinv : p1⁻¹ ⟨k + (p1 ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ = ⟨m.1 - k, by omega⟩ := by
          rw [harg]; simp
        rw [hinv]; dsimp only; omega
      · simp [h0, h1]
  right_inv m := by
    by_cases h0 : m.1 < k
    · have hp : (p0⁻¹ ⟨m.1, h0⟩).1 < k := (p0⁻¹ ⟨m.1, h0⟩).2
      simp only [h0, ↓reduceDIte, hp]
      apply Fin.ext
      dsimp only
      have harg : (⟨(p0⁻¹ ⟨m.1, h0⟩).1, hp⟩ : Fin k) = p0⁻¹ ⟨m.1, h0⟩ := Fin.ext rfl
      rw [harg]; simp
    · by_cases h1 : m.1 < 2 * k
      · have hp1 : ¬ (k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 < k) := by omega
        have hp2 : k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 < 2 * k := by
          have := (p1⁻¹ ⟨m.1 - k, by omega⟩).2; omega
        simp only [h0, h1, ↓reduceDIte, hp1, hp2]
        apply Fin.ext
        dsimp only
        have harg : (⟨k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ : Fin k) = p1⁻¹ ⟨m.1 - k, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        have hinv : p1 ⟨k + (p1⁻¹ ⟨m.1 - k, by omega⟩).1 - k, by omega⟩ = ⟨m.1 - k, by omega⟩ := by
          rw [harg]; simp
        rw [hinv]; dsimp only; omega
      · simp [h0, h1]

private lemma block4_lt_k {k : ℕ} {x : Fin (2 * k + 2)} :
    block4 k x = 0 ↔ x.1 < k := by
  unfold block4; split_ifs <;> simp_all

private lemma block4_mid {k : ℕ} {x : Fin (2 * k + 2)} :
    block4 k x = 1 ↔ ¬ x.1 < k ∧ x.1 < 2 * k := by
  unfold block4; split_ifs <;> simp_all

private lemma block4_eq_2k {k : ℕ} {x : Fin (2 * k + 2)} :
    block4 k x = 2 ↔ x.1 = 2 * k := by
  unfold block4; split_ifs <;> simp_all <;> omega

private lemma block4_eq_2k1 {k : ℕ} {x : Fin (2 * k + 2)} :
    block4 k x = 3 ↔ x.1 = 2 * k + 1 := by
  unfold block4; split_ifs <;> simp_all <;> omega

/-- Every `block4 k`-preserving permutation of `Fin (2 * k + 2)` is `embedBlock k p0 p1`. -/
theorem exists_embedBlock_of_preservesBlock (k : ℕ) (P : Equiv.Perm (Fin (2 * k + 2)))
    (hP : PreservesBlock (block4 k) P) :
    ∃ p0 p1 : Equiv.Perm (Fin k), P = embedBlock k p0 p1 := by
  have hPinv : PreservesBlock (block4 k) P⁻¹ := fun x => by
    have := hP (P⁻¹ x); simpa using this.symm
  have h0_to : ∀ i : Fin k, (P ⟨i.1, by omega⟩).1 < k := fun i =>
    block4_lt_k.mp (by rw [hP]; exact block4_lt_k.mpr i.2)
  have h0_inv : ∀ i : Fin k, (P⁻¹ ⟨i.1, by omega⟩).1 < k := fun i =>
    block4_lt_k.mp (by rw [hPinv]; exact block4_lt_k.mpr i.2)
  have h1_to : ∀ i : Fin k, ¬ (P ⟨k + i.1, by omega⟩).1 < k ∧ (P ⟨k + i.1, by omega⟩).1 < 2 * k :=
    fun i => block4_mid.mp (by rw [hP]; exact block4_mid.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
  have h1_inv : ∀ i : Fin k, ¬ (P⁻¹ ⟨k + i.1, by omega⟩).1 < k ∧ (P⁻¹ ⟨k + i.1, by omega⟩).1 < 2 * k :=
    fun i => block4_mid.mp (by rw [hPinv]; exact block4_mid.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩)
  let p0 : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(P ⟨i.1, by omega⟩).1, h0_to i⟩
      invFun := fun i => ⟨(P⁻¹ ⟨i.1, by omega⟩).1, h0_inv i⟩
      left_inv := fun i => Fin.ext (by
        have h : (⟨(P ⟨i.1, by omega⟩).1, by omega⟩ : Fin (2 * k + 2)) = P ⟨i.1, by omega⟩ :=
          Fin.ext rfl
        dsimp only; rw [h]; simp)
      right_inv := fun i => Fin.ext (by
        have h : (⟨(P⁻¹ ⟨i.1, by omega⟩).1, by omega⟩ : Fin (2 * k + 2)) = P⁻¹ ⟨i.1, by omega⟩ :=
          Fin.ext rfl
        dsimp only; rw [h]; simp) }
  let p1 : Equiv.Perm (Fin k) :=
    { toFun := fun i => ⟨(P ⟨k + i.1, by omega⟩).1 - k, by have := (h1_to i).2; omega⟩
      invFun := fun i => ⟨(P⁻¹ ⟨k + i.1, by omega⟩).1 - k, by have := (h1_inv i).2; omega⟩
      left_inv := fun i => Fin.ext (by
        have hlo := (h1_to i).1
        have h : (⟨k + ((P ⟨k + i.1, by omega⟩).1 - k), by omega⟩ : Fin (2 * k + 2)) =
            P ⟨k + i.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only; rw [h]; simp)
      right_inv := fun i => Fin.ext (by
        have hlo := (h1_inv i).1
        have h : (⟨k + ((P⁻¹ ⟨k + i.1, by omega⟩).1 - k), by omega⟩ : Fin (2 * k + 2)) =
            P⁻¹ ⟨k + i.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        dsimp only; rw [h]; simp) }
  refine ⟨p0, p1, ?_⟩
  ext m
  by_cases hm0 : m.1 < k
  · simp only [embedBlock, Equiv.coe_fn_mk, hm0, ↓reduceDIte, p0]
  · by_cases hm1 : m.1 < 2 * k
    · simp only [embedBlock, Equiv.coe_fn_mk, hm0, hm1, ↓reduceDIte, p1]
      have hlo := (h1_to ⟨m.1 - k, by omega⟩).1
      have hm_eq : (⟨k + (m.1 - k), by omega⟩ : Fin (2 * k + 2)) = m := Fin.ext (by dsimp only; omega)
      rw [hm_eq] at hlo ⊢
      omega
    · simp only [embedBlock, Equiv.coe_fn_mk, hm0, hm1, ↓reduceDIte]
      by_cases hm2 : m.1 = 2 * k
      · have := block4_eq_2k.mp (by rw [hP]; exact block4_eq_2k.mpr hm2)
        omega
      · have hm3 : m.1 = 2 * k + 1 := by omega
        have := block4_eq_2k1.mp (by rw [hP]; exact block4_eq_2k1.mpr hm3)
        omega

/-- **Double-Coset Equality from Contingency Matrices (`S_k × S_k ⊂ S_{2k+2}`)**:
Equal 4×4 contingency matrices imply `π₁ = embedBlock k p0 p1 * π₂ * embedBlock k q0 q1`. -/
theorem exists_embedBlock_of_cmat_eq (k : ℕ) (π₁ π₂ : Equiv.Perm (Fin (2 * k + 2)))
    (h : cmat (block4 k) (block4 k) π₁ = cmat (block4 k) (block4 k) π₂) :
    ∃ (p0 p1 q0 q1 : Equiv.Perm (Fin k)),
      π₁ = embedBlock k p0 p1 * π₂ * embedBlock k q0 q1 := by
  obtain ⟨P, Q, hP, hQ, hcomp⟩ := exists_blockPerms_of_cmat_eq (block4 k) (block4 k) π₁ π₂ h
  obtain ⟨p0, p1, rfl⟩ := exists_embedBlock_of_preservesBlock k P hP
  obtain ⟨q0, q1, rfl⟩ := exists_embedBlock_of_preservesBlock k Q hQ
  exact ⟨p0, p1, q0, q1, Equiv.ext fun x => (hcomp x).symm⟩

/-! ### Contingency Matrix Under Inverse (Adjoint) and Block-Label Conjugation (PT Swap) -/

/-- Inverse permutation transposes the 4×4 contingency matrix. -/
theorem cmat_inv {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Fin 4) (π : Equiv.Perm α) (i j : Fin 4) :
    cmat f f π⁻¹ i j = cmat f f π j i := by
  unfold cmat
  refine Finset.card_bij (fun x _ => π⁻¹ x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact ⟨hx.2, by simpa using hx.1⟩
  · intro x₁ _ x₂ _ heq; exact π⁻¹.injective heq
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨π y, by simp [hy.1, hy.2], by simp⟩

/-- Conjugating by an involution `τ` that acts on block labels via `σ : Equiv.Perm (Fin 4)`
permutes rows and columns of `cmat` by `σ`. -/
theorem cmat_conj_blockInvolution {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Fin 4) (τ : Equiv.Perm α) (σ : Equiv.Perm (Fin 4))
    (hτ_sq : ∀ x, τ (τ x) = x) (hσ_sq : ∀ i, σ (σ i) = i)
    (hτf : ∀ x, f (τ x) = σ (f x)) (π : Equiv.Perm α) (i j : Fin 4) :
    cmat f f (τ * π * τ) i j = cmat f f π (σ i) (σ j) := by
  unfold cmat
  refine Finset.card_bij (fun x _ => τ x) ?_ ?_ ?_
  · intro x hx
    have hx' : f x = j ∧ f (τ (π (τ x))) = i := by
      have h := (Finset.mem_filter.mp hx).2
      simpa [Equiv.Perm.mul_apply] using h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hτf, hx'.1]
    · have h1 := congrArg σ hx'.2
      rw [hτf, hσ_sq] at h1
      exact h1
  · intro x₁ _ x₂ _ heq; exact τ.injective heq
  · intro y hy
    have hy' : f y = σ j ∧ f (π y) = σ i := (Finset.mem_filter.mp hy).2
    refine ⟨τ y, ?_, hτ_sq y⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [hτf, hy'.1, hσ_sq]
    · simp only [Equiv.Perm.mul_apply, hτ_sq]
      rw [hτf, hy'.2, hσ_sq]

end Entanglement.LowDimK8
