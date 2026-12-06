/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8CombFinal

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

/-!
# Complete Multiplication Law Soundness (`d = 4, k = 8`)

Proves:
1. `mulClosedFormVec_models`: `Vec8.Models B40 (mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4) (mulClosedFormCoeff a b)`
2. `T8_mul_of_vec8_eq`: lifts any kernel-verified `mulClosedFormVec = unpackToVec8` equality
   directly to the exact complex matrix multiplication identity for `T8 a * T8 b`.
-/

open scoped Matrix BigOperators

namespace Entanglement.LowDimK8

open Entanglement.SymPower Entanglement.SymPowerComb

lemma perm_apply_inv {α : Type*} (π : Equiv.Perm α) (x : α) : π (π⁻¹ x) = x :=
  Equiv.apply_symm_apply π x

lemma perm_inv_apply {α : Type*} (π : Equiv.Perm α) (x : α) : π⁻¹ (π x) = x :=
  Equiv.symm_apply_apply π x

lemma fin4_ne_one (x : Fin 4) (h : x ≠ 1) : x = 0 ∨ x = 2 ∨ x = 3 := by
  fin_cases x <;> simp at h ⊢

/-! ### 1. Block-4 Geometry on `Fin 18` -/

lemma block4_8_eq_zero_iff (m : Fin 18) : block4 8 m = 0 ↔ m.1 < 8 := by
  unfold block4; split_ifs <;> simp [Fin.ext_iff] <;> omega

lemma block4_8_eq_one_iff (m : Fin 18) : block4 8 m = 1 ↔ 8 ≤ m.1 ∧ m.1 < 16 := by
  unfold block4; split_ifs <;> simp [Fin.ext_iff] <;> omega

lemma block4_8_eq_two_iff (m : Fin 18) : block4 8 m = 2 ↔ m = ⟨16, by omega⟩ := by
  unfold block4; split_ifs <;> simp [Fin.ext_iff] <;> omega

lemma block4_8_eq_three_iff (m : Fin 18) : block4 8 m = 3 ↔ m = ⟨17, by omega⟩ := by
  unfold block4; split_ifs <;> simp [Fin.ext_iff] <;> omega

lemma symDual_8_eq_true_iff (m : Fin 18) : symDual 8 m = true ↔ block4 8 m = 1 := by
  simp only [symDual, decide_eq_true_eq, block4_8_eq_one_iff]

lemma symDual_8_eq_false_iff (m : Fin 18) : symDual 8 m = false ↔ block4 8 m ≠ 1 := by
  rw [← Bool.not_eq_true, symDual_8_eq_true_iff]

lemma embedH_p0_1_lt8 (p0 : Equiv.Perm (Fin 8)) (m : Fin 18) (hm : m.1 < 8) :
    embedH 8 p0 1 m = ⟨(p0 ⟨m.1, hm⟩).1, by omega⟩ := by
  apply Fin.ext; simp [embedH, hm]

lemma embedH_p0_1_ge8 (p0 : Equiv.Perm (Fin 8)) (m : Fin 18) (hm : ¬ m.1 < 8) :
    embedH 8 p0 1 m = m := by
  by_cases h16 : m.1 < 16
  · apply Fin.ext; simp [embedH, hm, h16]; omega
  · simp [embedH, hm, h16]

lemma embedH_p0_1_inv_ge8 (p0 : Equiv.Perm (Fin 8)) (m : Fin 18) (hm : ¬ m.1 < 8) :
    (embedH 8 p0 1)⁻¹ m = m := by
  rw [Equiv.Perm.inv_eq_iff_eq]; exact (embedH_p0_1_ge8 p0 m hm).symm

/-- Source-block map on block-0 slots for `rep8 a`. -/
noncomputable def f0 (a : Fin 262) (u : Fin 8) : Fin 4 :=
  block4 8 ((rep8 a)⁻¹ ⟨u.1, by omega⟩)

/-- Target-block map on block-0 slots for `rep8 b`. -/
noncomputable def g0 (b : Fin 262) (u : Fin 8) : Fin 4 :=
  block4 8 (rep8 b ⟨u.1, by omega⟩)

lemma card_f0_fiber (a : Fin 262) (i : Fin 4) :
    Fintype.card { u : Fin 8 // f0 a u = i } =
      vec4 (mat8 a).m00 (mat8 a).m10 (mat8 a).m20 (mat8 a).m30 i := by
  have hrep := card_rep8_block a i 0
  have hmat : mat4ToFun (mat8 a) i 0 = vec4 (mat8 a).m00 (mat8 a).m10 (mat8 a).m20 (mat8 a).m30 i := by
    fin_cases i <;> rfl
  rw [← hmat, ← hrep, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨u, hu⟩ => ⟨(rep8 a)⁻¹ ⟨u.1, by omega⟩,
        hu, by rw [perm_apply_inv, block4_8_eq_zero_iff]; exact u.2⟩
      invFun := fun ⟨m, hm1, hm2⟩ => ⟨⟨(rep8 a m).1, (block4_8_eq_zero_iff _).mp hm2⟩,
        by unfold f0; simp [perm_inv_apply, hm1]⟩
      left_inv := fun ⟨u, _⟩ => by ext; simp
      right_inv := fun ⟨m, _, _⟩ => by ext; simp }

lemma card_g0_fiber (b : Fin 262) (j : Fin 4) :
    Fintype.card { u : Fin 8 // g0 b u = j } =
      vec4 (mat8 b).m00 (mat8 b).m01 (mat8 b).m02 (mat8 b).m03 j := by
  have hrep := card_rep8_block b 0 j
  have hmat : mat4ToFun (mat8 b) 0 j = vec4 (mat8 b).m00 (mat8 b).m01 (mat8 b).m02 (mat8 b).m03 j := by
    fin_cases j <;> rfl
  rw [← hmat, ← hrep, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨u, hu⟩ => ⟨⟨u.1, by omega⟩, (block4_8_eq_zero_iff _).mpr u.2, hu⟩
      invFun := fun ⟨m, hm1, hm2⟩ => ⟨⟨m.1, (block4_8_eq_zero_iff _).mp hm1⟩, hm2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }

lemma mat8_col2_eq_ite (a : Fin 262) (i : Fin 4) :
    mat4ToFun (mat8 a) i 2 = if block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩) = i then 1 else 0 := by
  rw [← card_rep8_block a i 2]
  have hfilt : (Finset.univ.filter fun m : Fin 18 => block4 8 m = i ∧ block4 8 (rep8 a m) = 2) =
      if block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩) = i then {(rep8 a)⁻¹ ⟨16, by omega⟩} else ∅ := by
    split_ifs with h
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_two_iff]
      constructor
      · rintro ⟨_, hm⟩; rw [← hm, perm_inv_apply]
      · rintro rfl; exact ⟨h, perm_apply_inv _ _⟩
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_two_iff]
      rintro ⟨hm1, hm2⟩; apply h; rw [← hm2, perm_inv_apply]; exact hm1
  rw [hfilt]; split_ifs <;> simp

lemma mat8_col3_eq_ite (a : Fin 262) (i : Fin 4) :
    mat4ToFun (mat8 a) i 3 = if block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩) = i then 1 else 0 := by
  rw [← card_rep8_block a i 3]
  have hfilt : (Finset.univ.filter fun m : Fin 18 => block4 8 m = i ∧ block4 8 (rep8 a m) = 3) =
      if block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩) = i then {(rep8 a)⁻¹ ⟨17, by omega⟩} else ∅ := by
    split_ifs with h
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_three_iff]
      constructor
      · rintro ⟨_, hm⟩; rw [← hm, perm_inv_apply]
      · rintro rfl; exact ⟨h, perm_apply_inv _ _⟩
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_three_iff]
      rintro ⟨hm1, hm2⟩; apply h; rw [← hm2, perm_inv_apply]; exact hm1
  rw [hfilt]; split_ifs <;> simp

lemma mat8_row2_eq_ite (b : Fin 262) (j : Fin 4) :
    mat4ToFun (mat8 b) 2 j = if block4 8 (rep8 b ⟨16, by omega⟩) = j then 1 else 0 := by
  rw [← card_rep8_block b 2 j]
  have hfilt : (Finset.univ.filter fun m : Fin 18 => block4 8 m = 2 ∧ block4 8 (rep8 b m) = j) =
      if block4 8 (rep8 b ⟨16, by omega⟩) = j then {⟨16, by omega⟩} else ∅ := by
    split_ifs with h
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_two_iff]
      constructor
      · rintro ⟨hm, _⟩; exact hm
      · rintro rfl; exact ⟨rfl, h⟩
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_two_iff]
      rintro ⟨rfl, hm2⟩; exact h hm2
  rw [hfilt]; split_ifs <;> simp

lemma mat8_row3_eq_ite (b : Fin 262) (j : Fin 4) :
    mat4ToFun (mat8 b) 3 j = if block4 8 (rep8 b ⟨17, by omega⟩) = j then 1 else 0 := by
  rw [← card_rep8_block b 3 j]
  have hfilt : (Finset.univ.filter fun m : Fin 18 => block4 8 m = 3 ∧ block4 8 (rep8 b m) = j) =
      if block4 8 (rep8 b ⟨17, by omega⟩) = j then {⟨17, by omega⟩} else ∅ := by
    split_ifs with h
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_three_iff]
      constructor
      · rintro ⟨hm, _⟩; exact hm
      · rintro rfl; exact ⟨rfl, h⟩
    · ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_three_iff]
      rintro ⟨rfl, hm2⟩; exact h hm2
  rw [hfilt]; split_ifs <;> simp

lemma find1_u2_eq (a : Fin 262) :
    find1 (mat8 a).m02 (mat8 a).m12 (mat8 a).m22 (mat8 a).m32 =
      (block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩)).1 := by
  have h0 : (mat8 a).m02 = _ := mat8_col2_eq_ite a 0
  have h1 : (mat8 a).m12 = _ := mat8_col2_eq_ite a 1
  have h2 : (mat8 a).m22 = _ := mat8_col2_eq_ite a 2
  have h3 : (mat8 a).m32 = _ := mat8_col2_eq_ite a 3
  rw [h0, h1, h2, h3]
  generalize block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩) = u
  fin_cases u <;> decide

lemma find1_u3_eq (a : Fin 262) :
    find1 (mat8 a).m03 (mat8 a).m13 (mat8 a).m23 (mat8 a).m33 =
      (block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩)).1 := by
  have h0 : (mat8 a).m03 = _ := mat8_col3_eq_ite a 0
  have h1 : (mat8 a).m13 = _ := mat8_col3_eq_ite a 1
  have h2 : (mat8 a).m23 = _ := mat8_col3_eq_ite a 2
  have h3 : (mat8 a).m33 = _ := mat8_col3_eq_ite a 3
  rw [h0, h1, h2, h3]
  generalize block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩) = u
  fin_cases u <;> decide

lemma find1_v2_eq (b : Fin 262) :
    find1 (mat8 b).m20 (mat8 b).m21 (mat8 b).m22 (mat8 b).m23 =
      (block4 8 (rep8 b ⟨16, by omega⟩)).1 := by
  have h0 : (mat8 b).m20 = _ := mat8_row2_eq_ite b 0
  have h1 : (mat8 b).m21 = _ := mat8_row2_eq_ite b 1
  have h2 : (mat8 b).m22 = _ := mat8_row2_eq_ite b 2
  have h3 : (mat8 b).m23 = _ := mat8_row2_eq_ite b 3
  rw [h0, h1, h2, h3]
  generalize block4 8 (rep8 b ⟨16, by omega⟩) = v
  fin_cases v <;> decide

lemma find1_v3_eq (b : Fin 262) :
    find1 (mat8 b).m30 (mat8 b).m31 (mat8 b).m32 (mat8 b).m33 =
      (block4 8 (rep8 b ⟨17, by omega⟩)).1 := by
  have h0 : (mat8 b).m30 = _ := mat8_row3_eq_ite b 0
  have h1 : (mat8 b).m31 = _ := mat8_row3_eq_ite b 1
  have h2 : (mat8 b).m32 = _ := mat8_row3_eq_ite b 2
  have h3 : (mat8 b).m33 = _ := mat8_row3_eq_ite b 3
  rw [h0, h1, h2, h3]
  generalize block4 8 (rep8 b ⟨17, by omega⟩) = v
  fin_cases v <;> decide

/-! ### 2. Bridge Count & Fiber Sizes of `rightSource` and `leftTarget` -/

lemma card_via_block0 (a b : Fin 262) (p0 : Equiv.Perm (Fin 8)) (i j : Fin 4) :
    (Finset.univ.filter fun m : Fin 18 =>
      block4 8 m = i ∧ block4 8 (rep8 a m) = 0 ∧
      block4 8 ((rep8 b * embedH 8 p0 1) (rep8 a m)) = j).card =
    cmat (f0 a) (g0 b) p0 j i := by
  unfold cmat
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun ⟨m, hm1, hm2, hm3⟩ =>
        ⟨⟨(rep8 a m).1, (block4_8_eq_zero_iff _).mp hm2⟩,
          by unfold f0; simp [perm_inv_apply, hm1],
          by
            unfold g0
            have hlt : (rep8 a m).1 < 8 := (block4_8_eq_zero_iff _).mp hm2
            have heq : (rep8 b * embedH 8 p0 1) (rep8 a m) =
                rep8 b ⟨(p0 ⟨(rep8 a m).1, hlt⟩).1, by omega⟩ := by
              simp only [Equiv.Perm.mul_apply, embedH_p0_1_lt8 p0 _ hlt]
            rw [← heq]; exact hm3⟩
      invFun := fun ⟨u, hu1, hu2⟩ =>
        ⟨(rep8 a)⁻¹ ⟨u.1, by omega⟩,
          hu1,
          by rw [perm_apply_inv, block4_8_eq_zero_iff]; exact u.2,
          by
            rw [perm_apply_inv, Equiv.Perm.mul_apply, embedH_p0_1_lt8 p0 _ u.2]
            exact hu2⟩
      left_inv := fun ⟨m, _, _, _⟩ => by ext; simp
      right_inv := fun ⟨u, _, _⟩ => by ext; simp }

lemma bridgeCount_eq (a b : Fin 262) (p0 : Equiv.Perm (Fin 8)) :
    let u2 := block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩)
    let v2 := block4 8 (rep8 b ⟨16, by omega⟩)
    let u3 := block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩)
    let v3 := block4 8 (rep8 b ⟨17, by omega⟩)
    bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1) =
      (if u2 = 1 ∧ v2 = 1 then 1 else 0) + (if u3 = 1 ∧ v3 = 1 then 1 else 0) +
      cmat (f0 a) (g0 b) p0 1 1 := by
  intro u2 v2 u3 v3
  set π₁ := rep8 a
  set π₂ := rep8 b
  set π₂' := π₂ * embedH 8 p0 1
  unfold bridgeCount
  have hcard_dual : Fintype.card { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = true } =
      (Finset.univ.filter fun m : Fin 18 =>
        block4 8 m = 1 ∧ block4 8 (π₁ m) ≠ 1 ∧ block4 8 (π₂' (π₁ m)) = 1).card := by
    rw [← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨m, hm⟩, hb⟩ =>
          ⟨m, (symDual_8_eq_true_iff m).mp hm, by
            simp only [isLeftBridge, Bool.and_eq_true, Bool.not_eq_true',
              symDual_8_eq_false_iff, symDual_8_eq_true_iff] at hb
            exact hb⟩
        invFun := fun ⟨m, hm1, hm2, hm3⟩ =>
          ⟨⟨m, (symDual_8_eq_true_iff m).mpr hm1⟩, by
            simp only [isLeftBridge, Bool.and_eq_true, Bool.not_eq_true',
              symDual_8_eq_false_iff, symDual_8_eq_true_iff]
            exact ⟨hm2, hm3⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
  rw [hcard_dual]
  let S0 := Finset.univ.filter fun m : Fin 18 => block4 8 m = 1 ∧ block4 8 (π₁ m) = 0 ∧ block4 8 (π₂' (π₁ m)) = 1
  let S2 := Finset.univ.filter fun m : Fin 18 => block4 8 m = 1 ∧ block4 8 (π₁ m) = 2 ∧ block4 8 (π₂' (π₁ m)) = 1
  let S3 := Finset.univ.filter fun m : Fin 18 => block4 8 m = 1 ∧ block4 8 (π₁ m) = 3 ∧ block4 8 (π₂' (π₁ m)) = 1
  have hunion : (Finset.univ.filter fun m : Fin 18 =>
        block4 8 m = 1 ∧ block4 8 (π₁ m) ≠ 1 ∧ block4 8 (π₂' (π₁ m)) = 1) = S2 ∪ S3 ∪ S0 := by
    ext m; simp only [S0, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, hne, h3⟩
      have hc : block4 8 (π₁ m) = 0 ∨ block4 8 (π₁ m) = 2 ∨ block4 8 (π₁ m) = 3 := by
        exact fin4_ne_one _ hne
      rcases hc with h | h | h
      · exact Or.inr ⟨h1, h, h3⟩
      · exact Or.inl (Or.inl ⟨h1, h, h3⟩)
      · exact Or.inl (Or.inr ⟨h1, h, h3⟩)
    · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;>
        exact ⟨h1, by rw [h2]; decide, h3⟩
  have hd23 : Disjoint S2 S3 := by
    rw [Finset.disjoint_left]; intro m h2 h3
    simp only [S2, S3, Finset.mem_filter] at h2 h3; rw [h2.2.2.1] at h3; exact absurd h3.2.2.1 (by decide)
  have hd230 : Disjoint (S2 ∪ S3) S0 := by
    rw [Finset.disjoint_left]; intro m h23 h0
    simp only [S0, S2, S3, Finset.mem_union, Finset.mem_filter] at h23 h0
    rcases h23 with h2 | h3
    · rw [h0.2.2.1] at h2; exact absurd h2.2.2.1 (by decide)
    · rw [h0.2.2.1] at h3; exact absurd h3.2.2.1 (by decide)
  rw [hunion, Finset.card_union_of_disjoint hd230, Finset.card_union_of_disjoint hd23]
  have hS0 : S0.card = cmat (f0 a) (g0 b) p0 1 1 := card_via_block0 a b p0 1 1
  have hS2 : S2.card = if u2 = 1 ∧ v2 = 1 then 1 else 0 := by
    have hfilt : S2 = if u2 = 1 ∧ v2 = 1 then {π₁⁻¹ ⟨16, by omega⟩} else ∅ := by
      split_ifs with h
      · ext m; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_two_iff]
        constructor
        · rintro ⟨_, hm, _⟩; rw [← hm, perm_inv_apply]
        · rintro rfl
          refine ⟨h.1, perm_apply_inv _ _, ?_⟩
          rw [perm_apply_inv]
          change block4 8 (π₂ (embedH 8 p0 1 ⟨16, by omega⟩)) = 1
          rw [embedH_p0_1_ge8 p0 ⟨16, by omega⟩ (by norm_num)]; exact h.2
      · ext m; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_two_iff]
        rintro ⟨hm1, hm2, hm3⟩; apply h
        have hm_eq : m = π₁⁻¹ ⟨16, by omega⟩ := by rw [← hm2, perm_inv_apply]
        rw [hm_eq] at hm1
        refine ⟨hm1, ?_⟩
        rw [hm2] at hm3
        change block4 8 (π₂ (embedH 8 p0 1 ⟨16, by omega⟩)) = 1 at hm3
        rwa [embedH_p0_1_ge8 p0 ⟨16, by omega⟩ (by norm_num)] at hm3
    rw [hfilt]; split_ifs <;> simp
  have hS3 : S3.card = if u3 = 1 ∧ v3 = 1 then 1 else 0 := by
    have hfilt : S3 = if u3 = 1 ∧ v3 = 1 then {π₁⁻¹ ⟨17, by omega⟩} else ∅ := by
      split_ifs with h
      · ext m; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_three_iff]
        constructor
        · rintro ⟨_, hm, _⟩; rw [← hm, perm_inv_apply]
        · rintro rfl
          refine ⟨h.1, perm_apply_inv _ _, ?_⟩
          rw [perm_apply_inv]
          change block4 8 (π₂ (embedH 8 p0 1 ⟨17, by omega⟩)) = 1
          rw [embedH_p0_1_ge8 p0 ⟨17, by omega⟩ (by norm_num)]; exact h.2
      · ext m; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_three_iff]
        rintro ⟨hm1, hm2, hm3⟩; apply h
        have hm_eq : m = π₁⁻¹ ⟨17, by omega⟩ := by rw [← hm2, perm_inv_apply]
        rw [hm_eq] at hm1
        refine ⟨hm1, ?_⟩
        rw [hm2] at hm3
        change block4 8 (π₂ (embedH 8 p0 1 ⟨17, by omega⟩)) = 1 at hm3
        rwa [embedH_p0_1_ge8 p0 ⟨17, by omega⟩ (by norm_num)] at hm3
    rw [hfilt]; split_ifs <;> simp
  rw [hS0, hS2, hS3]

lemma card_nonLeftBridge_fiber (a b : Fin 262) (p0 : Equiv.Perm (Fin 8)) (j : Fin 4) :
    let π₁ := rep8 a
    let π₂' := rep8 b * embedH 8 p0 1
    let u2 := block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩)
    let v2 := block4 8 (rep8 b ⟨16, by omega⟩)
    let u3 := block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩)
    let v3 := block4 8 (rep8 b ⟨17, by omega⟩)
    Fintype.card { m : { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false } //
        block4 8 (leftTarget 8 π₁ π₂' m.1) = j } =
    if j = 1 then (mat8 a).m11
    else (if u2 = 1 ∧ v2 = j then 1 else 0) + (if u3 = 1 ∧ v3 = j then 1 else 0) +
      cmat (f0 a) (g0 b) p0 j 1 := by
  intro π₁ π₂' u2 v2 u3 v3
  by_cases hj : j = 1
  · subst hj; simp only [↓reduceIte]
    have hrep := card_rep8_block a 1 1
    change (Finset.univ.filter fun m : Fin 18 => block4 8 m = 1 ∧ block4 8 (π₁ m) = 1).card = (mat8 a).m11 at hrep
    rw [← hrep, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨⟨m, hm⟩, hnb⟩, ht⟩ =>
          ⟨m, (symDual_8_eq_true_iff m).mp hm, by
            unfold leftTarget at ht
            by_cases h1 : symDual 8 (π₁ m) = true
            · exact (symDual_8_eq_true_iff _).mp h1
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ht
              exfalso
              have hbr : isLeftBridge 8 π₁ π₂' ⟨m, hm⟩ = true := by
                simp only [isLeftBridge, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.eq_false_iff.mpr h1, (symDual_8_eq_true_iff _).mpr ht, and_self]
              rw [hnb] at hbr; exact Bool.false_ne_true hbr⟩
        invFun := fun ⟨m, hm1, hm2⟩ =>
          ⟨⟨⟨m, (symDual_8_eq_true_iff m).mpr hm1⟩, by
            simp [isLeftBridge, (symDual_8_eq_true_iff _).mpr hm2]⟩, by
            unfold leftTarget; simp [(symDual_8_eq_true_iff _).mpr hm2, hm2]⟩
        left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
  · simp only [hj, ↓reduceIte]
    have hbij : Fintype.card { m : { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false } //
          block4 8 (leftTarget 8 π₁ π₂' m.1) = j } =
        (Finset.univ.filter fun m : Fin 18 =>
          block4 8 m = 1 ∧ block4 8 (π₁ m) ≠ 1 ∧ block4 8 (π₂' (π₁ m)) = j).card := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨⟨m, hm⟩, _⟩, ht⟩ =>
            ⟨m, (symDual_8_eq_true_iff m).mp hm, by
              unfold leftTarget at ht
              by_cases h1 : symDual 8 (π₁ m) = true
              · simp only [h1, ↓reduceIte] at ht
                exact absurd ((symDual_8_eq_true_iff _).mp h1 |>.symm.trans ht) (Ne.symm hj)
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at ht
                exact ⟨(symDual_8_eq_false_iff _).mp (Bool.eq_false_iff.mpr h1), ht⟩⟩
          invFun := fun ⟨m, hm1, hm2, hm3⟩ =>
            ⟨⟨⟨m, (symDual_8_eq_true_iff m).mpr hm1⟩, by
              simp only [isLeftBridge, Bool.and_eq_false_iff, Bool.not_eq_false',
                symDual_8_eq_false_iff]
              exact Or.inr (by rw [hm3]; exact hj)⟩, by
              unfold leftTarget
              have hnf : symDual 8 (π₁ m) = false := (symDual_8_eq_false_iff _).mpr hm2
              simp [hnf, hm3]⟩
          left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
    rw [hbij]
    let S0 := Finset.univ.filter fun m : Fin 18 => block4 8 m = 1 ∧ block4 8 (π₁ m) = 0 ∧ block4 8 (π₂' (π₁ m)) = j
    let S2 := Finset.univ.filter fun m : Fin 18 => block4 8 m = 1 ∧ block4 8 (π₁ m) = 2 ∧ block4 8 (π₂' (π₁ m)) = j
    let S3 := Finset.univ.filter fun m : Fin 18 => block4 8 m = 1 ∧ block4 8 (π₁ m) = 3 ∧ block4 8 (π₂' (π₁ m)) = j
    have hunion : (Finset.univ.filter fun m : Fin 18 =>
          block4 8 m = 1 ∧ block4 8 (π₁ m) ≠ 1 ∧ block4 8 (π₂' (π₁ m)) = j) = S2 ∪ S3 ∪ S0 := by
      ext m; simp only [S0, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, hne, h3⟩
        have hc : block4 8 (π₁ m) = 0 ∨ block4 8 (π₁ m) = 2 ∨ block4 8 (π₁ m) = 3 := by
          exact fin4_ne_one _ hne
        rcases hc with h | h | h
        · exact Or.inr ⟨h1, h, h3⟩
        · exact Or.inl (Or.inl ⟨h1, h, h3⟩)
        · exact Or.inl (Or.inr ⟨h1, h, h3⟩)
      · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by rw [h2]; decide, h3⟩
    have hd23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro m h2 h3
      simp only [S2, S3, Finset.mem_filter] at h2 h3; rw [h2.2.2.1] at h3; exact absurd h3.2.2.1 (by decide)
    have hd230 : Disjoint (S2 ∪ S3) S0 := by
      rw [Finset.disjoint_left]; intro m h23 h0
      simp only [S0, S2, S3, Finset.mem_union, Finset.mem_filter] at h23 h0
      rcases h23 with h2 | h3
      · rw [h0.2.2.1] at h2; exact absurd h2.2.2.1 (by decide)
      · rw [h0.2.2.1] at h3; exact absurd h3.2.2.1 (by decide)
    rw [hunion, Finset.card_union_of_disjoint hd230, Finset.card_union_of_disjoint hd23]
    have hS0 : S0.card = cmat (f0 a) (g0 b) p0 j 1 := card_via_block0 a b p0 1 j
    have hS2 : S2.card = if u2 = 1 ∧ v2 = j then 1 else 0 := by
      have hfilt : S2 = if u2 = 1 ∧ v2 = j then {π₁⁻¹ ⟨16, by omega⟩} else ∅ := by
        split_ifs with h
        · ext m; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_two_iff]
          constructor
          · rintro ⟨_, hm, _⟩; rw [← hm, perm_inv_apply]
          · rintro rfl; refine ⟨h.1, perm_apply_inv _ _, ?_⟩
            rw [perm_apply_inv]; change block4 8 (rep8 b (embedH 8 p0 1 ⟨16, by omega⟩)) = j
            rw [embedH_p0_1_ge8 p0 ⟨16, by omega⟩ (by norm_num)]; exact h.2
        · ext m; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_two_iff]
          rintro ⟨hm1, hm2, hm3⟩; apply h
          have hm_eq : m = π₁⁻¹ ⟨16, by omega⟩ := by rw [← hm2, perm_inv_apply]
          rw [hm_eq] at hm1; refine ⟨hm1, ?_⟩
          rw [hm2] at hm3; change block4 8 (rep8 b (embedH 8 p0 1 ⟨16, by omega⟩)) = j at hm3
          rwa [embedH_p0_1_ge8 p0 ⟨16, by omega⟩ (by norm_num)] at hm3
      rw [hfilt]; split_ifs <;> simp
    have hS3 : S3.card = if u3 = 1 ∧ v3 = j then 1 else 0 := by
      have hfilt : S3 = if u3 = 1 ∧ v3 = j then {π₁⁻¹ ⟨17, by omega⟩} else ∅ := by
        split_ifs with h
        · ext m; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_three_iff]
          constructor
          · rintro ⟨_, hm, _⟩; rw [← hm, perm_inv_apply]
          · rintro rfl; refine ⟨h.1, perm_apply_inv _ _, ?_⟩
            rw [perm_apply_inv]; change block4 8 (rep8 b (embedH 8 p0 1 ⟨17, by omega⟩)) = j
            rw [embedH_p0_1_ge8 p0 ⟨17, by omega⟩ (by norm_num)]; exact h.2
        · ext m; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_three_iff]
          rintro ⟨hm1, hm2, hm3⟩; apply h
          have hm_eq : m = π₁⁻¹ ⟨17, by omega⟩ := by rw [← hm2, perm_inv_apply]
          rw [hm_eq] at hm1; refine ⟨hm1, ?_⟩
          rw [hm2] at hm3; change block4 8 (rep8 b (embedH 8 p0 1 ⟨17, by omega⟩)) = j at hm3
          rwa [embedH_p0_1_ge8 p0 ⟨17, by omega⟩ (by norm_num)] at hm3
      rw [hfilt]; split_ifs <;> simp
    rw [hS0, hS2, hS3]

lemma card_nonRightBridge_fiber (a b : Fin 262) (p0 : Equiv.Perm (Fin 8)) (i : Fin 4) :
    let π₁ := rep8 a
    let π₂' := rep8 b * embedH 8 p0 1
    let u2 := block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩)
    let v2 := block4 8 (rep8 b ⟨16, by omega⟩)
    let u3 := block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩)
    let v3 := block4 8 (rep8 b ⟨17, by omega⟩)
    Fintype.card { v : { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } //
        block4 8 (rightSource 8 π₁ π₂' v.1) = i } =
    if i = 1 then (mat8 b).m11
    else (if v2 = 1 ∧ u2 = i then 1 else 0) + (if v3 = 1 ∧ u3 = i then 1 else 0) +
      cmat (f0 a) (g0 b) p0 1 i := by
  intro π₁ π₂' u2 v2 u3 v3
  by_cases hi : i = 1
  · subst hi; simp only [↓reduceIte]
    have hrep := card_rep8_block b 1 1
    change (Finset.univ.filter fun m : Fin 18 => block4 8 m = 1 ∧ block4 8 (rep8 b m) = 1).card = (mat8 b).m11 at hrep
    rw [← hrep, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨⟨v, hv⟩, hnb⟩, hs⟩ =>
          ⟨π₂'⁻¹ v, by
            unfold rightSource at hs
            by_cases h1 : symDual 8 (π₂'⁻¹ v) = true
            · exact (symDual_8_eq_true_iff _).mp h1
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
              exfalso
              have hbr : isRightBridge 8 π₁ π₂' ⟨v, hv⟩ = true := by
                simp only [isRightBridge, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.eq_false_iff.mpr h1, (symDual_8_eq_true_iff _).mpr hs, and_self]
              rw [hnb] at hbr; exact Bool.false_ne_true hbr, by
            have hge : ¬ (π₂'⁻¹ v).1 < 8 := by
              have h1 : block4 8 (π₂'⁻¹ v) = 1 := by
                unfold rightSource at hs
                by_cases ht : symDual 8 (π₂'⁻¹ v) = true
                · exact (symDual_8_eq_true_iff _).mp ht
                · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hs
                  exfalso
                  have hbr : isRightBridge 8 π₁ π₂' ⟨v, hv⟩ = true := by
                    simp only [isRightBridge, Bool.and_eq_true, Bool.not_eq_true',
                      Bool.eq_false_iff.mpr ht, (symDual_8_eq_true_iff _).mpr hs, and_self]
                  rw [hnb] at hbr; exact Bool.false_ne_true hbr
              have := (block4_8_eq_one_iff _).mp h1; omega
            have heq : rep8 b (π₂'⁻¹ v) = v := by
              have h := perm_apply_inv π₂' v
              change rep8 b (embedH 8 p0 1 (π₂'⁻¹ v)) = v at h
              rwa [embedH_p0_1_ge8 p0 _ hge] at h
            rw [heq]; exact (symDual_8_eq_true_iff v).mp hv⟩
        invFun := fun ⟨m, hm1, hm2⟩ =>
          ⟨⟨⟨rep8 b m, (symDual_8_eq_true_iff _).mpr hm2⟩, by
            have hge : ¬ m.1 < 8 := by have := (block4_8_eq_one_iff m).mp hm1; omega
            have hinv : π₂'⁻¹ (rep8 b m) = m := by
              rw [Equiv.Perm.inv_eq_iff_eq]; symm
              change rep8 b (embedH 8 p0 1 m) = rep8 b m
              rw [embedH_p0_1_ge8 p0 m hge]
            simp [isRightBridge, hinv, (symDual_8_eq_true_iff m).mpr hm1]⟩, by
            have hge : ¬ m.1 < 8 := by have := (block4_8_eq_one_iff m).mp hm1; omega
            have hinv : π₂'⁻¹ (rep8 b m) = m := by
              rw [Equiv.Perm.inv_eq_iff_eq]; symm
              change rep8 b (embedH 8 p0 1 m) = rep8 b m
              rw [embedH_p0_1_ge8 p0 m hge]
            unfold rightSource; simp [hinv, (symDual_8_eq_true_iff m).mpr hm1, hm1]⟩
        left_inv := fun ⟨⟨⟨v, hv⟩, hnb⟩, hs⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; dsimp only
          have h1 : block4 8 (π₂'⁻¹ v) = 1 := by
            unfold rightSource at hs
            by_cases ht : symDual 8 (π₂'⁻¹ v) = true
            · exact (symDual_8_eq_true_iff _).mp ht
            · simp only [ht, Bool.false_eq_true, ↓reduceIte] at hs
              exfalso
              have hbr : isRightBridge 8 π₁ π₂' ⟨v, hv⟩ = true := by
                simp only [isRightBridge, Bool.and_eq_true, Bool.not_eq_true',
                  Bool.eq_false_iff.mpr ht, (symDual_8_eq_true_iff _).mpr hs, and_self]
              rw [hnb] at hbr; exact Bool.false_ne_true hbr
          have hge : ¬ (π₂'⁻¹ v).1 < 8 := by have := (block4_8_eq_one_iff _).mp h1; omega
          have h := perm_apply_inv π₂' v
          change rep8 b (embedH 8 p0 1 (π₂'⁻¹ v)) = v at h
          rwa [embedH_p0_1_ge8 p0 _ hge] at h
        right_inv := fun ⟨m, hm1, _⟩ => by
          apply Subtype.ext; dsimp only
          have hge : ¬ m.1 < 8 := by have := (block4_8_eq_one_iff m).mp hm1; omega
          rw [Equiv.Perm.inv_eq_iff_eq]; symm
          change rep8 b (embedH 8 p0 1 m) = rep8 b m
          rw [embedH_p0_1_ge8 p0 m hge] }
  · simp only [hi, ↓reduceIte]
    have hbij : Fintype.card { v : { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } //
          block4 8 (rightSource 8 π₁ π₂' v.1) = i } =
        (Finset.univ.filter fun m : Fin 18 =>
          block4 8 m = i ∧ block4 8 (π₁ m) ≠ 1 ∧ block4 8 (π₂' (π₁ m)) = 1).card := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨⟨⟨v, hv⟩, _⟩, hs⟩ =>
            ⟨π₁⁻¹ (π₂'⁻¹ v), by
              unfold rightSource at hs
              by_cases h1 : symDual 8 (π₂'⁻¹ v) = true
              · simp only [h1, ↓reduceIte] at hs
                exact absurd ((symDual_8_eq_true_iff _).mp h1 |>.symm.trans hs) (Ne.symm hi)
              · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hs
                refine ⟨hs, ?_, ?_⟩
                · rw [perm_apply_inv]; exact (symDual_8_eq_false_iff _).mp (Bool.eq_false_iff.mpr h1)
                · rw [perm_apply_inv, perm_apply_inv]; exact (symDual_8_eq_true_iff _).mp hv⟩
          invFun := fun ⟨m, hm1, hm2, hm3⟩ =>
            ⟨⟨⟨π₂' (π₁ m), (symDual_8_eq_true_iff _).mpr hm3⟩, by
              simp only [isRightBridge, perm_inv_apply, Bool.and_eq_false_iff,
                Bool.not_eq_false', symDual_8_eq_false_iff]
              exact Or.inr (by rw [hm1]; exact hi)⟩, by
              unfold rightSource
              have hnf : symDual 8 (π₁ m) = false := (symDual_8_eq_false_iff _).mpr hm2
              simp [Equiv.Perm.inv_def, hnf, hm1]⟩
          left_inv := fun ⟨⟨⟨v, _⟩, _⟩, _⟩ => by
            apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; simp
          right_inv := fun ⟨m, _, _, _⟩ => by apply Subtype.ext; simp }
    rw [hbij]
    let S0 := Finset.univ.filter fun m : Fin 18 => block4 8 m = i ∧ block4 8 (π₁ m) = 0 ∧ block4 8 (π₂' (π₁ m)) = 1
    let S2 := Finset.univ.filter fun m : Fin 18 => block4 8 m = i ∧ block4 8 (π₁ m) = 2 ∧ block4 8 (π₂' (π₁ m)) = 1
    let S3 := Finset.univ.filter fun m : Fin 18 => block4 8 m = i ∧ block4 8 (π₁ m) = 3 ∧ block4 8 (π₂' (π₁ m)) = 1
    have hunion : (Finset.univ.filter fun m : Fin 18 =>
          block4 8 m = i ∧ block4 8 (π₁ m) ≠ 1 ∧ block4 8 (π₂' (π₁ m)) = 1) = S2 ∪ S3 ∪ S0 := by
      ext m; simp only [S0, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, hne, h3⟩
        have hc : block4 8 (π₁ m) = 0 ∨ block4 8 (π₁ m) = 2 ∨ block4 8 (π₁ m) = 3 := by
          exact fin4_ne_one _ hne
        rcases hc with h | h | h
        · exact Or.inr ⟨h1, h, h3⟩
        · exact Or.inl (Or.inl ⟨h1, h, h3⟩)
        · exact Or.inl (Or.inr ⟨h1, h, h3⟩)
      · rintro ((⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2, h3⟩) <;> exact ⟨h1, by rw [h2]; decide, h3⟩
    have hd23 : Disjoint S2 S3 := by
      rw [Finset.disjoint_left]; intro m h2 h3
      simp only [S2, S3, Finset.mem_filter] at h2 h3; rw [h2.2.2.1] at h3; exact absurd h3.2.2.1 (by decide)
    have hd230 : Disjoint (S2 ∪ S3) S0 := by
      rw [Finset.disjoint_left]; intro m h23 h0
      simp only [S0, S2, S3, Finset.mem_union, Finset.mem_filter] at h23 h0
      rcases h23 with h2 | h3
      · rw [h0.2.2.1] at h2; exact absurd h2.2.2.1 (by decide)
      · rw [h0.2.2.1] at h3; exact absurd h3.2.2.1 (by decide)
    rw [hunion, Finset.card_union_of_disjoint hd230, Finset.card_union_of_disjoint hd23]
    have hS0 : S0.card = cmat (f0 a) (g0 b) p0 1 i := card_via_block0 a b p0 i 1
    have hS2 : S2.card = if v2 = 1 ∧ u2 = i then 1 else 0 := by
      have hfilt : S2 = if v2 = 1 ∧ u2 = i then {π₁⁻¹ ⟨16, by omega⟩} else ∅ := by
        split_ifs with h
        · ext m; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_two_iff]
          constructor
          · rintro ⟨_, hm, _⟩; rw [← hm, perm_inv_apply]
          · rintro rfl; refine ⟨h.2, perm_apply_inv _ _, ?_⟩
            rw [perm_apply_inv]; change block4 8 (rep8 b (embedH 8 p0 1 ⟨16, by omega⟩)) = 1
            rw [embedH_p0_1_ge8 p0 ⟨16, by omega⟩ (by norm_num)]; exact h.1
        · ext m; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_two_iff]
          rintro ⟨hm1, hm2, hm3⟩; apply h
          have hm_eq : m = π₁⁻¹ ⟨16, by omega⟩ := by rw [← hm2, perm_inv_apply]
          rw [hm_eq] at hm1; refine ⟨?_, hm1⟩
          rw [hm2] at hm3; change block4 8 (rep8 b (embedH 8 p0 1 ⟨16, by omega⟩)) = 1 at hm3
          rwa [embedH_p0_1_ge8 p0 ⟨16, by omega⟩ (by norm_num)] at hm3
      rw [hfilt]; split_ifs <;> simp
    have hS3 : S3.card = if v3 = 1 ∧ u3 = i then 1 else 0 := by
      have hfilt : S3 = if v3 = 1 ∧ u3 = i then {π₁⁻¹ ⟨17, by omega⟩} else ∅ := by
        split_ifs with h
        · ext m; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_three_iff]
          constructor
          · rintro ⟨_, hm, _⟩; rw [← hm, perm_inv_apply]
          · rintro rfl; refine ⟨h.2, perm_apply_inv _ _, ?_⟩
            rw [perm_apply_inv]; change block4 8 (rep8 b (embedH 8 p0 1 ⟨17, by omega⟩)) = 1
            rw [embedH_p0_1_ge8 p0 ⟨17, by omega⟩ (by norm_num)]; exact h.1
        · ext m; simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_three_iff]
          rintro ⟨hm1, hm2, hm3⟩; apply h
          have hm_eq : m = π₁⁻¹ ⟨17, by omega⟩ := by rw [← hm2, perm_inv_apply]
          rw [hm_eq] at hm1; refine ⟨?_, hm1⟩
          rw [hm2] at hm3; change block4 8 (rep8 b (embedH 8 p0 1 ⟨17, by omega⟩)) = 1 at hm3
          rwa [embedH_p0_1_ge8 p0 ⟨17, by omega⟩ (by norm_num)] at hm3
      rw [hfilt]; split_ifs <;> simp
    rw [hS0, hS2, hS3]


end Entanglement.LowDimK8
