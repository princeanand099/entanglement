/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8MulFiber

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

/-!
# Master Combinatorial Multiplication Soundness (`d = 4, k = 8`)

Completes Layer 4 on top of `Entanglement.LowDimK8MulFiber`:
- `reducedPerm_cmat_eq` & `reducedPerm_packMat4Fun_eq`
- `mulClosedFormVec_models`: `Vec8.Models B40 (mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4) (mulClosedFormCoeff a b)`
- `T8_mul_of_vec8_eq`: lifts any kernel-checked `mulClosedFormVec = unpackToVec8` equality
  directly to the exact complex matrix multiplication identity for `T8 a * T8 b`.
-/

open scoped Matrix BigOperators

namespace Entanglement.LowDimK8

open Entanglement.SymPower Entanglement.SymPowerComb

/-! ### 3. `reducedPerm` Block-Transition Decomposition -/

private noncomputable def alignREquiv (π₁ π₂' : Equiv.Perm (Fin 18)) :
    Fin (8 - bridgeCount 8 π₁ π₂') ≃ { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } where
  toFun i := ⟨alignR 8 π₁ π₂' (Fin.castAdd _ i), alignR_castAdd_nonBridge 8 π₁ π₂' i⟩
  invFun v := ⟨((alignR 8 π₁ π₂').symm v.1).1, alignR_symm_lt_of_nonBridge 8 π₁ π₂' v.1 v.2⟩
  left_inv i := by ext; simp
  right_inv v := by
    apply Subtype.ext; dsimp only
    have h1 : Fin.castAdd (bridgeCount 8 π₁ π₂')
        ⟨((alignR 8 π₁ π₂').symm v.1).1, alignR_symm_lt_of_nonBridge 8 π₁ π₂' v.1 v.2⟩ =
        (alignR 8 π₁ π₂').symm v.1 := by ext; rfl
    rw [h1, Equiv.apply_symm_apply]

private noncomputable def alignLEquiv (π₁ π₂' : Equiv.Perm (Fin 18)) :
    Fin (8 - bridgeCount 8 π₁ π₂') ≃ { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false } where
  toFun i := ⟨alignL 8 π₁ π₂' (Fin.castAdd _ i), alignL_castAdd_nonBridge 8 π₁ π₂' i⟩
  invFun m := ⟨((alignL 8 π₁ π₂').symm m.1).1, alignL_symm_lt_of_nonBridge 8 π₁ π₂' m.1 m.2⟩
  left_inv i := by ext; simp
  right_inv m := by
    apply Subtype.ext; dsimp only
    have h1 : Fin.castAdd (bridgeCount 8 π₁ π₂')
        ⟨((alignL 8 π₁ π₂').symm m.1).1, alignL_symm_lt_of_nonBridge 8 π₁ π₂' m.1 m.2⟩ =
        (alignL 8 π₁ π₂').symm m.1 := by ext; rfl
    rw [h1, Equiv.apply_symm_apply]

/-- Canonical equivalence `NonRightBridge ≃ NonLeftBridge` induced by `q : Perm (Fin (8 - b))`. -/
private noncomputable def nonBridgeEquiv (π₁ π₂' : Equiv.Perm (Fin 18))
    (q : Equiv.Perm (Fin (8 - bridgeCount 8 π₁ π₂'))) :
    { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } ≃
    { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false } :=
  (alignREquiv π₁ π₂').symm.trans (q.trans (alignLEquiv π₁ π₂'))

private lemma nonBridgeEquiv_apply (π₁ π₂' : Equiv.Perm (Fin 18))
    (q : Equiv.Perm (Fin (8 - bridgeCount 8 π₁ π₂')))
    (v : { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false }) :
    (nonBridgeEquiv π₁ π₂' q v).1 =
      alignL 8 π₁ π₂' (Fin.castAdd (bridgeCount 8 π₁ π₂')
        (q ⟨((alignR 8 π₁ π₂').symm v.1).1, alignR_symm_lt_of_nonBridge 8 π₁ π₂' v.1 v.2⟩)) := rfl

/-- `q ↦ nonBridgeEquiv π₁ π₂' q` is a bijection `Perm (Fin (8 - b)) ≃ (NonRightBridge ≃ NonLeftBridge)`. -/
private noncomputable def permToNonBridgeEquiv (π₁ π₂' : Equiv.Perm (Fin 18)) :
    Equiv.Perm (Fin (8 - bridgeCount 8 π₁ π₂')) ≃
    ({ v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } ≃
     { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false }) :=
  Equiv.equivCongr (alignREquiv π₁ π₂') (alignLEquiv π₁ π₂')

private noncomputable def baseMatFun (a b : Fin 262) (i j : Fin 4) : ℕ :=
  let u2 := block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩)
  let v2 := block4 8 (rep8 b ⟨16, by omega⟩)
  let u3 := block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩)
  let v3 := block4 8 (rep8 b ⟨17, by omega⟩)
  (if i ≠ 1 ∧ j = 1 then mat4ToFun (mat8 a) i 1 else 0) +
  (if i = 1 ∧ j ≠ 1 then mat4ToFun (mat8 b) 1 j else 0) +
  (if u2 ≠ 1 ∧ v2 ≠ 1 ∧ u2 = i ∧ v2 = j then 1 else 0) +
  (if u3 ≠ 1 ∧ v3 ≠ 1 ∧ u3 = i ∧ v3 = j then 1 else 0)

private lemma packMat4Fun_baseMatFun (a b : Fin 262) :
    let A := mat8 a
    let B := mat8 b
    let b0 := A.m01 * sh10 + A.m21 * sh12 + A.m31 * sh13 +
              B.m10 * sh01 + B.m12 * sh21 + B.m13 * sh31
    let u2 := find1 A.m02 A.m12 A.m22 A.m32
    let v2 := find1 B.m20 B.m21 B.m22 B.m23
    let u3 := find1 A.m03 A.m13 A.m23 A.m33
    let v3 := find1 B.m30 B.m31 B.m32 B.m33
    let b1 := if u2 != 1 && v2 != 1 then b0 + pow16Fast (4 * u2 + v2) else b0
    let base := if u3 != 1 && v3 != 1 then b1 + pow16Fast (4 * u3 + v3) else b1
    packMat4Fun (baseMatFun a b) = base := by
  intro A B b0 u2 v2 u3 v3 b1 base
  let u2f := block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩)
  let v2f := block4 8 (rep8 b ⟨16, by omega⟩)
  let u3f := block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩)
  let v3f := block4 8 (rep8 b ⟨17, by omega⟩)
  have hu2 : u2 = u2f.1 := find1_u2_eq a
  have hv2 : v2 = v2f.1 := find1_v2_eq b
  have hu3 : u3 = u3f.1 := find1_u3_eq a
  have hv3 : v3 = v3f.1 := find1_v3_eq b
  have hsplit : baseMatFun a b =
      fun i j => ((if i ≠ 1 ∧ j = 1 then mat4ToFun A i 1 else 0) +
                  (if i = 1 ∧ j ≠ 1 then mat4ToFun B 1 j else 0)) +
                 ((if u2f ≠ 1 ∧ v2f ≠ 1 ∧ u2f = i ∧ v2f = j then 1 else 0) +
                  (if u3f ≠ 1 ∧ v3f ≠ 1 ∧ u3f = i ∧ v3f = j then 1 else 0)) := by
    funext i j; unfold baseMatFun; dsimp only [A, B, u2f, v2f, u3f, v3f]; omega
  rw [hsplit, packMat4Fun_add, packMat4Fun_add, packMat4Fun_add]
  have hb0_eq :
      packMat4Fun (fun i j => if i ≠ 1 ∧ j = 1 then mat4ToFun A i 1 else 0) +
      packMat4Fun (fun i j => if i = 1 ∧ j ≠ 1 then mat4ToFun B 1 j else 0) = b0 := by
    have hsh10 : (16 : ℕ) ^ (4 * 0 + 1) = sh10 := by decide
    have hsh12 : (16 : ℕ) ^ (4 * 2 + 1) = sh12 := by decide
    have hsh13 : (16 : ℕ) ^ (4 * 3 + 1) = sh13 := by decide
    have hsh01 : (16 : ℕ) ^ (4 * 1 + 0) = sh01 := by decide
    have hsh21 : (16 : ℕ) ^ (4 * 1 + 2) = sh21 := by decide
    have hsh31 : (16 : ℕ) ^ (4 * 1 + 3) = sh31 := by decide
    have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    unfold packMat4Fun
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, h3,
      ne_eq, not_true_eq_false, false_and, true_and, and_true, and_false, ↓reduceIte,
      zero_mul, add_zero, zero_add, hsh10, hsh12, hsh13, hsh01, hsh21, hsh31]
    have d01 : mat4ToFun A 0 1 = A.m01 := rfl
    have d21 : mat4ToFun A 2 1 = A.m21 := rfl
    have d31 : mat4ToFun A 3 1 = A.m31 := rfl
    have d10 : mat4ToFun B 1 0 = B.m10 := rfl
    have d12 : mat4ToFun B 1 2 = B.m12 := rfl
    have d13 : mat4ToFun B 1 3 = B.m13 := rfl
    have c01 : (0 : Fin 4) ≠ 1 := by decide
    have c21 : (2 : Fin 4) ≠ 1 := by decide
    have c31 : (3 : Fin 4) ≠ 1 := by decide
    have c10 : (1 : Fin 4) ≠ 0 := by decide
    have c12 : (1 : Fin 4) ≠ 2 := by decide
    have c13 : (1 : Fin 4) ≠ 3 := by decide
    simp only [c01, c21, c31, c10, c12, c13, c01.symm, c21.symm, c31.symm,
      not_false_eq_true, false_and, and_false, true_and, and_true,
      ↓reduceIte, zero_mul, add_zero, zero_add,
      d01, d21, d31, d10, d12, d13]
    dsimp only [b0]; ring
  have h2_eq : packMat4Fun (fun i j => if u2f ≠ 1 ∧ v2f ≠ 1 ∧ u2f = i ∧ v2f = j then 1 else 0) =
      if u2 != 1 && v2 != 1 then pow16Fast (4 * u2 + v2) else 0 := by
    rw [hu2, hv2, pow16Fast_eq u2f v2f]
    by_cases h : u2f ≠ 1 ∧ v2f ≠ 1
    · have hb : (u2f.1 != 1 && v2f.1 != 1) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨fun heq => h.1 (Fin.ext heq), fun heq => h.2 (Fin.ext heq)⟩
      simp only [hb, ↓reduceIte]
      have hfun : (fun i j : Fin 4 => if u2f ≠ 1 ∧ v2f ≠ 1 ∧ u2f = i ∧ v2f = j then 1 else 0) =
          (fun i j : Fin 4 => if i = u2f ∧ j = v2f then 1 else 0) := by
        funext i j; by_cases hi : i = u2f <;> by_cases hj : j = v2f <;> simp [h.1, h.2, hi, hj, eq_comm]
      rw [hfun, packMat4Fun_unit]
    · have hb : (u2f.1 != 1 && v2f.1 != 1) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
        exact h ⟨fun heq => ht.1 (congrArg Fin.val heq), fun heq => ht.2 (congrArg Fin.val heq)⟩
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hzero : (fun i j : Fin 4 => if u2f ≠ 1 ∧ v2f ≠ 1 ∧ u2f = i ∧ v2f = j then 1 else 0) = fun _ _ => 0 := by
        funext i j; simp only [ite_eq_right_iff]; rintro ⟨h1, h2, _, _⟩; exact absurd ⟨h1, h2⟩ h
      rw [hzero]; simp [packMat4Fun]
  have h3_eq : packMat4Fun (fun i j => if u3f ≠ 1 ∧ v3f ≠ 1 ∧ u3f = i ∧ v3f = j then 1 else 0) =
      if u3 != 1 && v3 != 1 then pow16Fast (4 * u3 + v3) else 0 := by
    rw [hu3, hv3, pow16Fast_eq u3f v3f]
    by_cases h : u3f ≠ 1 ∧ v3f ≠ 1
    · have hb : (u3f.1 != 1 && v3f.1 != 1) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
        exact ⟨fun heq => h.1 (Fin.ext heq), fun heq => h.2 (Fin.ext heq)⟩
      simp only [hb, ↓reduceIte]
      have hfun : (fun i j : Fin 4 => if u3f ≠ 1 ∧ v3f ≠ 1 ∧ u3f = i ∧ v3f = j then 1 else 0) =
          (fun i j : Fin 4 => if i = u3f ∧ j = v3f then 1 else 0) := by
        funext i j; by_cases hi : i = u3f <;> by_cases hj : j = v3f <;> simp [h.1, h.2, hi, hj, eq_comm]
      rw [hfun, packMat4Fun_unit]
    · have hb : (u3f.1 != 1 && v3f.1 != 1) = false := by
        rw [Bool.eq_false_iff]; intro ht
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at ht
        exact h ⟨fun heq => ht.1 (congrArg Fin.val heq), fun heq => ht.2 (congrArg Fin.val heq)⟩
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      have hzero : (fun i j : Fin 4 => if u3f ≠ 1 ∧ v3f ≠ 1 ∧ u3f = i ∧ v3f = j then 1 else 0) = fun _ _ => 0 := by
        funext i j; simp only [ite_eq_right_iff]; rintro ⟨h1, h2, _, _⟩; exact absurd ⟨h1, h2⟩ h
      rw [hzero]; simp [packMat4Fun]
  rw [hb0_eq, h2_eq, h3_eq]
  dsimp only [base, b1]; split_ifs <;> omega

private lemma reducedPerm_cmat_eq (a b : Fin 262) (p0 : Equiv.Perm (Fin 8))
    (q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1)))) (i j : Fin 4) :
    let π₁ := rep8 a
    let π₂' := rep8 b * embedH 8 p0 1
    let fR : { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } → Fin 4 :=
      fun v => block4 8 (rightSource 8 π₁ π₂' v.1)
    let fL : { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false } → Fin 4 :=
      fun m => block4 8 (leftTarget 8 π₁ π₂' m.1)
    cmat (block4 8) (block4 8) (reducedPerm 8 π₁ π₂' q) j i =
      baseMatFun a b i j +
      (if i = 1 ∨ j = 1 then 0 else cmat (f0 a) (g0 b) p0 j i) +
      cmat fR fL (nonBridgeEquiv π₁ π₂' q) j i := by
  intro π₁ π₂' fR fL
  let u2 := block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩)
  let v2 := block4 8 (rep8 b ⟨16, by omega⟩)
  let u3 := block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩)
  let v3 := block4 8 (rep8 b ⟨17, by omega⟩)
  let P (m : Fin 18) : Prop := block4 8 m = i ∧ block4 8 (reducedPerm 8 π₁ π₂' q m) = j
  let C1 := Finset.univ.filter fun m : Fin 18 => P m ∧ block4 8 m ≠ 1 ∧ block4 8 (π₁ m) = 1
  let C2 := Finset.univ.filter fun m : Fin 18 => P m ∧ block4 8 m = 1 ∧ block4 8 (π₂' m) ≠ 1
  let C3_0 := Finset.univ.filter fun m : Fin 18 => P m ∧ block4 8 m ≠ 1 ∧ block4 8 (π₁ m) = 0 ∧ block4 8 (π₂' (π₁ m)) ≠ 1
  let C3_2 := Finset.univ.filter fun m : Fin 18 => P m ∧ block4 8 m ≠ 1 ∧ block4 8 (π₁ m) = 2 ∧ block4 8 (π₂' (π₁ m)) ≠ 1
  let C3_3 := Finset.univ.filter fun m : Fin 18 => P m ∧ block4 8 m ≠ 1 ∧ block4 8 (π₁ m) = 3 ∧ block4 8 (π₂' (π₁ m)) ≠ 1
  let C4 := Finset.univ.filter fun m : Fin 18 => P m ∧
      ((block4 8 m ≠ 1 ∧ block4 8 (π₁ m) ≠ 1 ∧ block4 8 (π₂' (π₁ m)) = 1) ∨
       (block4 8 m = 1 ∧ block4 8 (π₂' m) = 1))
  have hpart : (Finset.univ.filter fun m : Fin 18 => P m) = C1 ∪ C2 ∪ C3_2 ∪ C3_3 ∪ C3_0 ∪ C4 := by
    ext m; simp only [C1, C2, C3_0, C3_2, C3_3, C4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hP
      by_cases hm : block4 8 m = 1
      · by_cases h2 : block4 8 (π₂' m) = 1
        · exact Or.inr ⟨hP, Or.inr ⟨hm, h2⟩⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hP, hm, h2⟩))))
      · by_cases h1 : block4 8 (π₁ m) = 1
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hP, hm, h1⟩))))
        · by_cases h2 : block4 8 (π₂' (π₁ m)) = 1
          · exact Or.inr ⟨hP, Or.inl ⟨hm, h1, h2⟩⟩
          · rcases fin4_ne_one _ h1 with h0 | h2' | h3'
            · exact Or.inl (Or.inr ⟨hP, hm, h0, h2⟩)
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hP, hm, h2', h2⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨hP, hm, h3', h2⟩))
    · rintro (((((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd_12 : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]; intro m h1 h2; simp only [C1, C2, Finset.mem_filter] at h1 h2; exact h1.2.2.1 h2.2.2.1
  have hd_12_32 : Disjoint (C1 ∪ C2) C3_2 := by
    rw [Finset.disjoint_left]; intro m h12 h32; simp only [C1, C2, C3_2, Finset.mem_union, Finset.mem_filter] at h12 h32
    rcases h12 with h1 | h2
    · rw [h32.2.2.2.1] at h1; exact absurd h1.2.2.2 (by decide)
    · exact h32.2.2.1 h2.2.2.1
  have hd_1232_33 : Disjoint (C1 ∪ C2 ∪ C3_2) C3_3 := by
    rw [Finset.disjoint_left]; intro m h h33; simp only [C1, C2, C3_2, C3_3, Finset.mem_union, Finset.mem_filter] at h h33
    rcases h with (h1 | h2) | h32
    · rw [h33.2.2.2.1] at h1; exact absurd h1.2.2.2 (by decide)
    · exact h33.2.2.1 h2.2.2.1
    · rw [h33.2.2.2.1] at h32; exact absurd h32.2.2.2.1 (by decide)
  have hd_prev_30 : Disjoint (C1 ∪ C2 ∪ C3_2 ∪ C3_3) C3_0 := by
    rw [Finset.disjoint_left]; intro m h h30; simp only [C1, C2, C3_2, C3_3, C3_0, Finset.mem_union, Finset.mem_filter] at h h30
    rcases h with ((h1 | h2) | h32) | h33
    · rw [h30.2.2.2.1] at h1; exact absurd h1.2.2.2 (by decide)
    · exact h30.2.2.1 h2.2.2.1
    · rw [h30.2.2.2.1] at h32; exact absurd h32.2.2.2.1 (by decide)
    · rw [h30.2.2.2.1] at h33; exact absurd h33.2.2.2.1 (by decide)
  have hd_prev_4 : Disjoint (C1 ∪ C2 ∪ C3_2 ∪ C3_3 ∪ C3_0) C4 := by
    rw [Finset.disjoint_left]; intro m h h4; simp only [C1, C2, C3_2, C3_3, C3_0, C4, Finset.mem_union, Finset.mem_filter] at h h4
    rcases h4.2.2 with ⟨hm, h1, h2⟩ | ⟨hm, h2⟩
    · rcases h with (((hA | hB) | hC) | hD) | hE
      · exact h1 hA.2.2.2
      · exact hm hB.2.2.1
      · exact hC.2.2.2.2 h2
      · exact hD.2.2.2.2 h2
      · exact hE.2.2.2.2 h2
    · rcases h with (((hA | hB) | hC) | hD) | hE
      · exact hA.2.2.1 hm
      · exact hB.2.2.2 h2
      · exact hC.2.2.1 hm
      · exact hD.2.2.1 hm
      · exact hE.2.2.1 hm
  have hC1 : C1.card = if i ≠ 1 ∧ j = 1 then mat4ToFun (mat8 a) i 1 else 0 := by
    by_cases hij : i ≠ 1 ∧ j = 1
    · rcases hij with ⟨hi, rfl⟩; simp only [hi, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [← card_rep8_block a i 1]; congr 1; ext m
      simp only [C1, P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hm1, _⟩, _, hm2⟩; exact ⟨hm1, hm2⟩
      · rintro ⟨hm1, hm2⟩
        have hrf : reducedPerm 8 π₁ π₂' q m = π₁ m := by
          change reducedToFun 8 π₁ π₂' q m = π₁ m
          unfold reducedToFun
          have hf : symDual 8 m = false := (symDual_8_eq_false_iff m).mpr (by rw [hm1]; exact hi)
          have ht : symDual 8 (π₁ m) = true := (symDual_8_eq_true_iff _).mpr hm2
          simp [hf, ht]
        exact ⟨⟨hm1, by rw [hrf]; exact hm2⟩, by rw [hm1]; exact hi, hm2⟩
    · simp only [hij, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm; simp only [C1, P, Finset.mem_filter] at hm
      have hrf : reducedPerm 8 π₁ π₂' q m = π₁ m := by
        change reducedToFun 8 π₁ π₂' q m = π₁ m
        unfold reducedToFun
        simp [(symDual_8_eq_false_iff m).mpr hm.2.2.1, (symDual_8_eq_true_iff _).mpr hm.2.2.2]
      apply hij; refine ⟨by rw [← hm.2.1.1]; exact hm.2.2.1, ?_⟩
      rw [← hm.2.1.2, hrf]; exact hm.2.2.2
  have hC2 : C2.card = if i = 1 ∧ j ≠ 1 then mat4ToFun (mat8 b) 1 j else 0 := by
    by_cases hij : i = 1 ∧ j ≠ 1
    · rcases hij with ⟨rfl, hj⟩; simp only [hj, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
      rw [← card_rep8_block b 1 j]; congr 1; ext m
      simp only [C2, P, Finset.mem_filter, Finset.mem_univ, true_and]
      have hge_of_1 : block4 8 m = 1 → π₂' m = rep8 b m := fun h1 => by
        have hge : ¬ m.1 < 8 := by have := (block4_8_eq_one_iff m).mp h1; omega
        change rep8 b (embedH 8 p0 1 m) = rep8 b m; rw [embedH_p0_1_ge8 p0 m hge]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, _, hne⟩
        have hrf : reducedPerm 8 π₁ π₂' q m = π₂' m := by
          change reducedToFun 8 π₁ π₂' q m = π₂' m
          unfold reducedToFun
          have ht : symDual 8 m = true := (symDual_8_eq_true_iff m).mpr hm1
          have hf : symDual 8 (π₂' m) = false := (symDual_8_eq_false_iff _).mpr hne
          simp [ht, hf]
        rw [hrf, hge_of_1 hm1] at hm2; exact ⟨hm1, hm2⟩
      · rintro ⟨hm1, hm2⟩
        have h2' : block4 8 (π₂' m) = j := by rw [hge_of_1 hm1]; exact hm2
        have hrf : reducedPerm 8 π₁ π₂' q m = π₂' m := by
          change reducedToFun 8 π₁ π₂' q m = π₂' m
          unfold reducedToFun
          have ht : symDual 8 m = true := (symDual_8_eq_true_iff m).mpr hm1
          have hf : symDual 8 (π₂' m) = false := (symDual_8_eq_false_iff _).mpr (by rw [h2']; exact hj)
          simp [ht, hf]
        exact ⟨⟨hm1, by rw [hrf]; exact h2'⟩, hm1, by rw [h2']; exact hj⟩
    · simp only [hij, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm; simp only [C2, P, Finset.mem_filter] at hm
      have hrf : reducedPerm 8 π₁ π₂' q m = π₂' m := by
        change reducedToFun 8 π₁ π₂' q m = π₂' m
        unfold reducedToFun
        simp [(symDual_8_eq_true_iff m).mpr hm.2.2.1, (symDual_8_eq_false_iff _).mpr hm.2.2.2]
      apply hij; refine ⟨hm.2.1.1.symm.trans hm.2.2.1, ?_⟩
      rw [← hm.2.1.2, hrf]; exact hm.2.2.2
  have hC3_rf : ∀ m : Fin 18, block4 8 m ≠ 1 → block4 8 (π₁ m) ≠ 1 → block4 8 (π₂' (π₁ m)) ≠ 1 →
      reducedPerm 8 π₁ π₂' q m = π₂' (π₁ m) := by
    intro m hm h1 h2
    change reducedToFun 8 π₁ π₂' q m = π₂' (π₁ m)
    unfold reducedToFun
    simp [(symDual_8_eq_false_iff m).mpr hm, (symDual_8_eq_false_iff _).mpr h1, (symDual_8_eq_false_iff _).mpr h2]
  have hC3_0 : C3_0.card = if i = 1 ∨ j = 1 then 0 else cmat (f0 a) (g0 b) p0 j i := by
    by_cases hij : i = 1 ∨ j = 1
    · simp only [hij, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro m hm; simp only [C3_0, P, Finset.mem_filter] at hm
      have hrf := hC3_rf m hm.2.2.1 (by rw [hm.2.2.2.1]; decide) hm.2.2.2.2
      rcases hij with rfl | rfl
      · exact hm.2.2.1 hm.2.1.1
      · apply hm.2.2.2.2; rw [← hrf]; exact hm.2.1.2
    · simp only [hij, ↓reduceIte]
      push Not at hij
      rw [← card_via_block0 a b p0 i j]; congr 1; ext m
      simp only [C3_0, P, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, hne1, h0, hne2⟩
        have hrf := hC3_rf m hne1 (by rw [h0]; decide) hne2
        rw [hrf] at hm2; exact ⟨hm1, h0, hm2⟩
      · rintro ⟨hm1, h0, hm2⟩
        have hne1 : block4 8 m ≠ 1 := by rw [hm1]; exact hij.1
        have hne2 : block4 8 (π₂' (π₁ m)) ≠ 1 := by rw [hm2]; exact hij.2
        have hrf := hC3_rf m hne1 (by rw [h0]; decide) hne2
        exact ⟨⟨hm1, by rw [hrf]; exact hm2⟩, hne1, h0, hne2⟩
  have hC3_2 : C3_2.card = if u2 ≠ 1 ∧ v2 ≠ 1 ∧ u2 = i ∧ v2 = j then 1 else 0 := by
    have hfilt : C3_2 = if u2 ≠ 1 ∧ v2 ≠ 1 ∧ u2 = i ∧ v2 = j then {π₁⁻¹ ⟨16, by omega⟩} else ∅ := by
      split_ifs with h
      · ext m; simp only [C3_2, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_two_iff]
        constructor
        · rintro ⟨_, _, hm, _⟩; rw [← hm, perm_inv_apply]
        · rintro rfl
          have h1 : π₁ (π₁⁻¹ ⟨16, by omega⟩) = ⟨16, by omega⟩ := perm_apply_inv _ _
          have h2 : π₂' (π₁ (π₁⁻¹ ⟨16, by omega⟩)) = rep8 b ⟨16, by omega⟩ := by
            rw [h1]; change rep8 b (embedH 8 p0 1 ⟨16, by omega⟩) = rep8 b ⟨16, by omega⟩
            rw [embedH_p0_1_ge8 p0 ⟨16, by omega⟩ (by norm_num)]
          have hrf := hC3_rf (π₁⁻¹ ⟨16, by omega⟩) h.1 (by rw [h1]; intro hc; have := (block4_8_eq_one_iff _).mp hc; dsimp at this; omega) (by rw [h2]; exact h.2.1)
          exact ⟨⟨h.2.2.1, by rw [hrf, h2]; exact h.2.2.2⟩, h.1, h1, by rw [h2]; exact h.2.1⟩
      · ext m; simp only [C3_2, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_two_iff]
        rintro ⟨⟨hm1, hm2⟩, hne1, h16, hne2⟩; apply h
        have hm_eq : m = π₁⁻¹ ⟨16, by omega⟩ := by rw [← h16, perm_inv_apply]
        have h2 : π₂' (π₁ m) = rep8 b ⟨16, by omega⟩ := by
          rw [h16]; change rep8 b (embedH 8 p0 1 ⟨16, by omega⟩) = rep8 b ⟨16, by omega⟩
          rw [embedH_p0_1_ge8 p0 ⟨16, by omega⟩ (by norm_num)]
        have hrf := hC3_rf m hne1 (by rw [h16]; intro hc; have := (block4_8_eq_one_iff _).mp hc; dsimp at this; omega) hne2
        rw [hm_eq] at hm1 hne1; rw [hrf, h2] at hm2; rw [h2] at hne2
        exact ⟨hne1, hne2, hm1, hm2⟩
    rw [hfilt]; split_ifs <;> simp
  have hC3_3 : C3_3.card = if u3 ≠ 1 ∧ v3 ≠ 1 ∧ u3 = i ∧ v3 = j then 1 else 0 := by
    have hfilt : C3_3 = if u3 ≠ 1 ∧ v3 ≠ 1 ∧ u3 = i ∧ v3 = j then {π₁⁻¹ ⟨17, by omega⟩} else ∅ := by
      split_ifs with h
      · ext m; simp only [C3_3, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, block4_8_eq_three_iff]
        constructor
        · rintro ⟨_, _, hm, _⟩; rw [← hm, perm_inv_apply]
        · rintro rfl
          have h1 : π₁ (π₁⁻¹ ⟨17, by omega⟩) = ⟨17, by omega⟩ := perm_apply_inv _ _
          have h2 : π₂' (π₁ (π₁⁻¹ ⟨17, by omega⟩)) = rep8 b ⟨17, by omega⟩ := by
            rw [h1]; change rep8 b (embedH 8 p0 1 ⟨17, by omega⟩) = rep8 b ⟨17, by omega⟩
            rw [embedH_p0_1_ge8 p0 ⟨17, by omega⟩ (by norm_num)]
          have hrf := hC3_rf (π₁⁻¹ ⟨17, by omega⟩) h.1 (by rw [h1]; intro hc; have := (block4_8_eq_one_iff _).mp hc; dsimp at this; omega) (by rw [h2]; exact h.2.1)
          exact ⟨⟨h.2.2.1, by rw [hrf, h2]; exact h.2.2.2⟩, h.1, h1, by rw [h2]; exact h.2.1⟩
      · ext m; simp only [C3_3, P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, block4_8_eq_three_iff]
        rintro ⟨⟨hm1, hm2⟩, hne1, h17, hne2⟩; apply h
        have hm_eq : m = π₁⁻¹ ⟨17, by omega⟩ := by rw [← h17, perm_inv_apply]
        have h2 : π₂' (π₁ m) = rep8 b ⟨17, by omega⟩ := by
          rw [h17]; change rep8 b (embedH 8 p0 1 ⟨17, by omega⟩) = rep8 b ⟨17, by omega⟩
          rw [embedH_p0_1_ge8 p0 ⟨17, by omega⟩ (by norm_num)]
        have hrf := hC3_rf m hne1 (by rw [h17]; intro hc; have := (block4_8_eq_one_iff _).mp hc; dsimp at this; omega) hne2
        rw [hm_eq] at hm1 hne1; rw [hrf, h2] at hm2; rw [h2] at hne2
        exact ⟨hne1, hne2, hm1, hm2⟩
    rw [hfilt]; split_ifs <;> simp
  have hC4 : C4.card = cmat fR fL (nonBridgeEquiv π₁ π₂' q) j i := by
    unfold cmat
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun ⟨m, hm⟩ => by
          simp only [C4, P, Finset.mem_filter, Finset.mem_univ, true_and] at hm
          rcases hm with ⟨⟨hmi, hmj⟩, hcase⟩
          by_cases hm1 : symDual 8 m = false
          · have h1 : block4 8 (π₁ m) ≠ 1 ∧ block4 8 (π₂' (π₁ m)) = 1 := by
              rcases hcase with ⟨_, h1, h2⟩ | ⟨h1, _⟩
              · exact ⟨h1, h2⟩
              · exact absurd h1 ((symDual_8_eq_false_iff m).mp hm1)
            let v : DualSlot 8 := ⟨π₂' (π₁ m), (symDual_8_eq_true_iff _).mpr h1.2⟩
            have hv : isRightBridge 8 π₁ π₂' v = false := by
              simp only [isRightBridge, v, perm_inv_apply, hm1, Bool.and_false]
            have hrf : reducedPerm 8 π₁ π₂' q m = leftTarget 8 π₁ π₂' (nonBridgeEquiv π₁ π₂' q ⟨v, hv⟩).1 := by
              change reducedToFun 8 π₁ π₂' q m = _
              unfold reducedToFun
              have hnf1 : symDual 8 (π₁ m) = false := (symDual_8_eq_false_iff _).mpr h1.1
              have ht2 : symDual 8 (π₂' (π₁ m)) = true := (symDual_8_eq_true_iff _).mpr h1.2
              simp [hm1, hnf1, ht2, nonBridgeEquiv_apply, v]
            exact ⟨⟨v, hv⟩,
              by dsimp [fR, rightSource, v]; simp [perm_inv_apply, (symDual_8_eq_false_iff _).mpr h1.1, hmi],
              by dsimp [fL]; rw [← hrf]; exact hmj⟩
          · have hmt : symDual 8 m = true := Bool.eq_true_of_not_eq_false hm1
            have h2 : block4 8 (π₂' m) = 1 := by
              rcases hcase with ⟨hne, _, _⟩ | ⟨_, h2⟩
              · exact absurd ((symDual_8_eq_true_iff m).mp hmt) hne
              · exact h2
            let v : DualSlot 8 := ⟨π₂' m, (symDual_8_eq_true_iff _).mpr h2⟩
            have hv : isRightBridge 8 π₁ π₂' v = false := by
              simp only [isRightBridge, v, perm_inv_apply, hmt, Bool.not_true, Bool.false_and]
            have hrf : reducedPerm 8 π₁ π₂' q m = leftTarget 8 π₁ π₂' (nonBridgeEquiv π₁ π₂' q ⟨v, hv⟩).1 := by
              change reducedToFun 8 π₁ π₂' q m = _
              unfold reducedToFun
              have ht2 : symDual 8 (π₂' m) = true := (symDual_8_eq_true_iff _).mpr h2
              simp [hm1, ht2, nonBridgeEquiv_apply, v]
            exact ⟨⟨v, hv⟩,
              by dsimp [fR, rightSource, v]; simp [perm_inv_apply, hmt, hmi],
              by dsimp [fL]; rw [← hrf]; exact hmj⟩
        invFun := fun ⟨⟨v, hv⟩, hvi, hvj⟩ => by
          let m := rightSource 8 π₁ π₂' v
          refine ⟨m, ?_⟩
          simp only [C4, P, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : symDual 8 (π₂'⁻¹ v.1) = true
          · have hm_eq : m = π₂'⁻¹ v.1 := by
              change (if symDual 8 (π₂'⁻¹ v.1) = true then π₂'⁻¹ v.1 else π₁⁻¹ (π₂'⁻¹ v.1)) = π₂'⁻¹ v.1
              rw [if_pos h1]
            have hmt : symDual 8 m = true := by rw [hm_eq]; exact h1
            have h2 : π₂' m = v.1 := by rw [hm_eq, perm_apply_inv]
            have hrf : reducedPerm 8 π₁ π₂' q m = leftTarget 8 π₁ π₂' (nonBridgeEquiv π₁ π₂' q ⟨v, hv⟩).1 := by
              change reducedToFun 8 π₁ π₂' q m = _
              unfold reducedToFun
              simp [hmt, h2, v.2, nonBridgeEquiv_apply]
            exact ⟨⟨hvi, by rw [hrf]; exact hvj⟩,
              Or.inr ⟨(symDual_8_eq_true_iff _).mp hmt, by rw [h2]; exact (symDual_8_eq_true_iff _).mp v.2⟩⟩
          · have h1f : symDual 8 (π₂'⁻¹ v.1) = false := Bool.eq_false_iff.mpr h1
            have hm_eq : m = π₁⁻¹ (π₂'⁻¹ v.1) := by
              change (if symDual 8 (π₂'⁻¹ v.1) = true then π₂'⁻¹ v.1 else π₁⁻¹ (π₂'⁻¹ v.1)) = π₁⁻¹ (π₂'⁻¹ v.1)
              rw [if_neg h1]
            have hmf : symDual 8 m = false := by
              rw [hm_eq]
              simp only [isRightBridge, h1f, Bool.not_false, Bool.true_and] at hv
              exact hv
            have h1' : π₁ m = π₂'⁻¹ v.1 := by rw [hm_eq, perm_apply_inv]
            have h2' : π₂' (π₁ m) = v.1 := by rw [h1', perm_apply_inv]
            have h1f' : symDual 8 (π₁ m) = false := by rw [h1']; exact h1f
            have hrf : reducedPerm 8 π₁ π₂' q m = leftTarget 8 π₁ π₂' (nonBridgeEquiv π₁ π₂' q ⟨v, hv⟩).1 := by
              change reducedToFun 8 π₁ π₂' q m = _
              unfold reducedToFun
              simp [hmf, h1f', h2', v.2, nonBridgeEquiv_apply]
            exact ⟨⟨hvi, by rw [hrf]; exact hvj⟩,
              Or.inl ⟨(symDual_8_eq_false_iff _).mp hmf,
                      (symDual_8_eq_false_iff _).mp (by rw [h1']; exact h1f),
                      by rw [h2']; exact (symDual_8_eq_true_iff _).mp v.2⟩⟩
        left_inv := fun ⟨m, hm⟩ => by
          apply Subtype.ext; dsimp only
          by_cases hm1 : symDual 8 m = false
          · rw [dif_pos hm1]; dsimp only [rightSource]
            have h1 : block4 8 (π₁ m) ≠ 1 := by
              rcases hm.2 with ⟨_, h1, _⟩ | ⟨h1, _⟩
              · exact h1
              · exact absurd h1 ((symDual_8_eq_false_iff m).mp hm1)
            have h1f : symDual 8 (π₁ m) = false := (symDual_8_eq_false_iff _).mpr h1
            simp only [perm_inv_apply, h1f, Bool.false_eq_true, ↓reduceIte]
          · have hmt : symDual 8 m = true := Bool.eq_true_of_not_eq_false hm1
            rw [dif_neg hm1]; dsimp only [rightSource]
            simp only [perm_inv_apply, hmt, ↓reduceIte]
        right_inv := fun ⟨⟨v, hv⟩, hvi, hvj⟩ => by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; dsimp only
          by_cases h1 : symDual 8 (π₂'⁻¹ v.1) = true
          · have hm_eq : rightSource 8 π₁ π₂' v = π₂'⁻¹ v.1 := by
              change (if symDual 8 (π₂'⁻¹ v.1) = true then π₂'⁻¹ v.1 else π₁⁻¹ (π₂'⁻¹ v.1)) = π₂'⁻¹ v.1
              rw [if_pos h1]
            have hmt : symDual 8 (rightSource 8 π₁ π₂' v) = true := by rw [hm_eq]; exact h1
            have hnf : ¬ (symDual 8 (rightSource 8 π₁ π₂' v) = false) := by rw [hmt]; decide
            rw [dif_neg hnf]; dsimp only; rw [hm_eq, perm_apply_inv]
          · have h1f : symDual 8 (π₂'⁻¹ v.1) = false := Bool.eq_false_iff.mpr h1
            have hm_eq : rightSource 8 π₁ π₂' v = π₁⁻¹ (π₂'⁻¹ v.1) := by
              change (if symDual 8 (π₂'⁻¹ v.1) = true then π₂'⁻¹ v.1 else π₁⁻¹ (π₂'⁻¹ v.1)) = π₁⁻¹ (π₂'⁻¹ v.1)
              rw [if_neg h1]
            have hmf : symDual 8 (rightSource 8 π₁ π₂' v) = false := by
              rw [hm_eq]; simp only [isRightBridge, h1f, Bool.not_false, Bool.true_and] at hv; exact hv
            rw [dif_pos hmf]; dsimp only; rw [hm_eq, perm_apply_inv, perm_apply_inv] }
  change (Finset.univ.filter fun m : Fin 18 => P m).card = _
  rw [hpart, Finset.card_union_of_disjoint hd_prev_4, Finset.card_union_of_disjoint hd_prev_30,
      Finset.card_union_of_disjoint hd_1232_33, Finset.card_union_of_disjoint hd_12_32,
      Finset.card_union_of_disjoint hd_12]
  rw [hC1, hC2, hC3_2, hC3_3, hC3_0, hC4]
  unfold baseMatFun; dsimp only [u2, v2, u3, v3]

private lemma reducedPerm_packMat4Fun_eq (a b : Fin 262) (p0 : Equiv.Perm (Fin 8))
    (q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1)))) :
    let A := mat8 a
    let B := mat8 b
    let b0 := A.m01 * sh10 + A.m21 * sh12 + A.m31 * sh13 +
              B.m10 * sh01 + B.m12 * sh21 + B.m13 * sh31
    let u2 := find1 A.m02 A.m12 A.m22 A.m32
    let v2 := find1 B.m20 B.m21 B.m22 B.m23
    let u3 := find1 A.m03 A.m13 A.m23 A.m33
    let v3 := find1 B.m30 B.m31 B.m32 B.m33
    let b1 := if u2 != 1 && v2 != 1 then b0 + pow16Fast (4 * u2 + v2) else b0
    let base := if u3 != 1 && v3 != 1 then b1 + pow16Fast (4 * u3 + v3) else b1
    let π₁ := rep8 a
    let π₂' := rep8 b * embedH 8 p0 1
    let fR : { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } → Fin 4 :=
      fun v => block4 8 (rightSource 8 π₁ π₂' v.1)
    let fL : { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false } → Fin 4 :=
      fun m => block4 8 (leftTarget 8 π₁ π₂' m.1)
    let K : Fin 4 → Fin 4 → Fin 9 := fun i j =>
      ⟨cmat (f0 a) (g0 b) p0 j i, by
        have hle : cmat (f0 a) (g0 b) p0 j i ≤ 8 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 8)
        omega⟩
    packMat4Fun (fun i j => cmat (block4 8) (block4 8) (reducedPerm 8 π₁ π₂' q) j i) =
      base + packMat4Fun (fun i j => (stripRowCol1 K i j).1) +
      packMat4Fun (fun i j => cmat fR fL (nonBridgeEquiv π₁ π₂' q) j i) := by
  intro A B b0 u2 v2 u3 v3 b1 base π₁ π₂' fR fL K
  have hfun : (fun i j : Fin 4 => cmat (block4 8) (block4 8) (reducedPerm 8 π₁ π₂' q) j i) =
      fun i j => (baseMatFun a b i j + (stripRowCol1 K i j).1) + cmat fR fL (nonBridgeEquiv π₁ π₂' q) j i := by
    funext i j
    rw [reducedPerm_cmat_eq a b p0 q i j]
    have hs : (stripRowCol1 K i j).1 = if i = 1 ∨ j = 1 then 0 else cmat (f0 a) (g0 b) p0 j i := by
      fin_cases i <;> fin_cases j <;> rfl
    rw [hs]
  rw [hfun, packMat4Fun_add, packMat4Fun_add, packMat4Fun_baseMatFun a b]

/-! ### 4. Complete Soundness of `mulClosedFormVec` & `T8_mul_of_vec8_eq` -/

private lemma sum_fiberwise_univ {α β : Type*} [Fintype α] [DecidableEq β]
    (t : Finset β) (g : α → β) (f : α → ℕ) (h : ∀ x, g x ∈ t) :
    (∑ y ∈ t, ∑ x ∈ Finset.univ.filter (fun x => g x = y), f x) = ∑ x : α, f x :=
  Finset.sum_fiberwise_of_maps_to (fun x _ => h x) f

private lemma fin4_indicator_sum (u v : Fin 4) :
    (if u = 1 ∧ v = 0 then 1 else 0) + (if u = 1 ∧ v = 1 then 1 else 0) +
    (if u = 1 ∧ v = 2 then 1 else 0) + (if u = 1 ∧ v = 3 then 1 else 0) = if u = 1 then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> decide

private lemma fin4_indicator_sum_symm (u v : Fin 4) :
    (if v = 1 ∧ u = 0 then 1 else 0) + (if u = 1 ∧ v = 1 then 1 else 0) +
    (if v = 1 ∧ u = 2 then 1 else 0) + (if v = 1 ∧ u = 3 then 1 else 0) = if v = 1 then 1 else 0 := by
  fin_cases u <;> fin_cases v <;> decide

private lemma fin4_indicator_le (u v c : Fin 4) :
    (if u = 1 ∧ v = c then 1 else 0) ≤ (if v = c then 1 else 0) := by
  fin_cases u <;> fin_cases v <;> fin_cases c <;> decide

private lemma fin4_beq_and_ite (x y a b : Fin 4) :
    (if (x.1 == a.1 && y.1 == b.1) = true then (1 : ℕ) else 0) =
    if x = a ∧ y = b then 1 else 0 := by
  by_cases h : x = a ∧ y = b
  · rcases h with ⟨rfl, rfl⟩; simp
  · have hb : (x.1 == a.1 && y.1 == b.1) = false := by
      rw [Bool.eq_false_iff]; intro ht
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      exact h ⟨Fin.ext ht.1, Fin.ext ht.2⟩
    simp [h, hb]

/-- **Main Combinatorial Soundness Theorem**:
`mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4` models `mulClosedFormCoeff a b` in base `B40`. -/
theorem mulClosedFormVec_models (a b : Fin 262) :
    Vec8.Models B40 (mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4) (mulClosedFormCoeff a b) := by
  classical
  unfold mulClosedFormVec
  set A := mat8 a
  set B := mat8 b
  set b0 := A.m01 * sh10 + A.m21 * sh12 + A.m31 * sh13 +
            B.m10 * sh01 + B.m12 * sh21 + B.m13 * sh31
  set i0_0 := A.m00; set i0_2 := A.m20; set i0_3 := A.m30
  set o0_0 := B.m00; set o0_2 := B.m02; set o0_3 := B.m03
  set p := A.m10; set q := B.m01
  set u2 := find1 A.m02 A.m12 A.m22 A.m32
  set v2 := find1 B.m20 B.m21 B.m22 B.m23
  set u3 := find1 A.m03 A.m13 A.m23 A.m33
  set v3 := find1 B.m30 B.m31 B.m32 B.m33
  set e := (if u2 == 1 && v2 == 1 then 1 else 0) + (if u3 == 1 && v3 == 1 then 1 else 0)
  set o1_0 := (if u2 == 1 && v2 == 0 then 1 else 0) + (if u3 == 1 && v3 == 0 then 1 else 0)
  set o1_1 := A.m11
  set o1_2 := (if u2 == 1 && v2 == 2 then 1 else 0) + (if u3 == 1 && v3 == 2 then 1 else 0)
  set o1_3 := (if u2 == 1 && v2 == 3 then 1 else 0) + (if u3 == 1 && v3 == 3 then 1 else 0)
  set i1_0 := (if v2 == 1 && u2 == 0 then 1 else 0) + (if v3 == 1 && u3 == 0 then 1 else 0)
  set i1_1 := B.m11
  set i1_2 := (if v2 == 1 && u2 == 2 then 1 else 0) + (if v3 == 1 && u3 == 2 then 1 else 0)
  set i1_3 := (if v2 == 1 && u2 == 3 then 1 else 0) + (if v3 == 1 && u3 == 3 then 1 else 0)
  set b1 := if u2 != 1 && v2 != 1 then b0 + pow16Fast (4 * u2 + v2) else b0
  set base := if u3 != 1 && v3 != 1 then b1 + pow16Fast (4 * u3 + v3) else b1
  set k1 := o1_0 + o1_1 + o1_2 + o1_3 + p + e
  let u2f := block4 8 ((rep8 a)⁻¹ ⟨16, by omega⟩)
  let v2f := block4 8 (rep8 b ⟨16, by omega⟩)
  let u3f := block4 8 ((rep8 a)⁻¹ ⟨17, by omega⟩)
  let v3f := block4 8 (rep8 b ⟨17, by omega⟩)
  have hu2 : u2 = u2f.1 := find1_u2_eq a
  have hv2 : v2 = v2f.1 := find1_v2_eq b
  have hu3 : u3 = u3f.1 := find1_u3_eq a
  have hv3 : v3 = v3f.1 := find1_v3_eq b
  have hbeq : ∀ (x y : Fin 4), (x.1 == y.1) = true ↔ x = y := fun x y => by
    simp [Fin.ext_iff]
  have hrowA := fun i => mat8_row_sum a i
  have hcolA := fun j => mat8_col_sum a j
  have hrowB := fun i => mat8_row_sum b i
  have hcolB := fun j => mat8_col_sum b j
  have hA_c0 := hcolA 0; have hA_r1 := hrowA 1; have hA_r2 := hrowA 2; have hA_r3 := hrowA 3
  have hB_r0 := hrowB 0; have hB_c1 := hcolB 1; have hB_c2 := hcolB 2; have hB_c3 := hcolB 3
  simp only [Fin.sum_univ_four] at hA_c0 hA_r1 hA_r2 hA_r3 hB_r0 hB_c1 hB_c2 hB_c3
  change A.m00 + A.m10 + A.m20 + A.m30 = 8 at hA_c0
  change A.m10 + A.m11 + A.m12 + A.m13 = 8 at hA_r1
  change A.m20 + A.m21 + A.m22 + A.m23 = 1 at hA_r2
  change A.m30 + A.m31 + A.m32 + A.m33 = 1 at hA_r3
  change B.m00 + B.m01 + B.m02 + B.m03 = 8 at hB_r0
  change B.m01 + B.m11 + B.m21 + B.m31 = 8 at hB_c1
  change B.m02 + B.m12 + B.m22 + B.m32 = 1 at hB_c2
  change B.m03 + B.m13 + B.m23 + B.m33 = 1 at hB_c3
  have hA12 : A.m12 = if u2f = 1 then 1 else 0 := mat8_col2_eq_ite a 1
  have hA13 : A.m13 = if u3f = 1 then 1 else 0 := mat8_col3_eq_ite a 1
  have hB21 : B.m21 = if v2f = 1 then 1 else 0 := mat8_row2_eq_ite b 1
  have hB31 : B.m31 = if v3f = 1 then 1 else 0 := mat8_row3_eq_ite b 1
  have hB22 : B.m22 = if v2f = 2 then 1 else 0 := mat8_row2_eq_ite b 2
  have hB32 : B.m32 = if v3f = 2 then 1 else 0 := mat8_row3_eq_ite b 2
  have hB23 : B.m23 = if v2f = 3 then 1 else 0 := mat8_row2_eq_ite b 3
  have hB33 : B.m33 = if v3f = 3 then 1 else 0 := mat8_row3_eq_ite b 3
  have hA22 : A.m22 = if u2f = 2 then 1 else 0 := mat8_col2_eq_ite a 2
  have hA23 : A.m23 = if u3f = 2 then 1 else 0 := mat8_col3_eq_ite a 2
  have hA32 : A.m32 = if u2f = 3 then 1 else 0 := mat8_col2_eq_ite a 3
  have hA33 : A.m33 = if u3f = 3 then 1 else 0 := mat8_col3_eq_ite a 3
  have he_eq : e = (if u2f = 1 ∧ v2f = 1 then 1 else 0) + (if u3f = 1 ∧ v3f = 1 then 1 else 0) := by
    dsimp only [e]; rw [hu2, hv2, hu3, hv3]
    exact congrArg₂ (· + ·) (fin4_beq_and_ite u2f v2f 1 1) (fin4_beq_and_ite u3f v3f 1 1)
  have ho1_0_eq : o1_0 = (if u2f = 1 ∧ v2f = 0 then 1 else 0) + (if u3f = 1 ∧ v3f = 0 then 1 else 0) := by
    dsimp only [o1_0]; rw [hu2, hv2, hu3, hv3]
    exact congrArg₂ (· + ·) (fin4_beq_and_ite u2f v2f 1 0) (fin4_beq_and_ite u3f v3f 1 0)
  have ho1_2_eq : o1_2 = (if u2f = 1 ∧ v2f = 2 then 1 else 0) + (if u3f = 1 ∧ v3f = 2 then 1 else 0) := by
    dsimp only [o1_2]; rw [hu2, hv2, hu3, hv3]
    exact congrArg₂ (· + ·) (fin4_beq_and_ite u2f v2f 1 2) (fin4_beq_and_ite u3f v3f 1 2)
  have ho1_3_eq : o1_3 = (if u2f = 1 ∧ v2f = 3 then 1 else 0) + (if u3f = 1 ∧ v3f = 3 then 1 else 0) := by
    dsimp only [o1_3]; rw [hu2, hv2, hu3, hv3]
    exact congrArg₂ (· + ·) (fin4_beq_and_ite u2f v2f 1 3) (fin4_beq_and_ite u3f v3f 1 3)
  have hi1_0_eq : i1_0 = (if v2f = 1 ∧ u2f = 0 then 1 else 0) + (if v3f = 1 ∧ u3f = 0 then 1 else 0) := by
    dsimp only [i1_0]; rw [hu2, hv2, hu3, hv3]
    exact congrArg₂ (· + ·) (fin4_beq_and_ite v2f u2f 1 0) (fin4_beq_and_ite v3f u3f 1 0)
  have hi1_2_eq : i1_2 = (if v2f = 1 ∧ u2f = 2 then 1 else 0) + (if v3f = 1 ∧ u3f = 2 then 1 else 0) := by
    dsimp only [i1_2]; rw [hu2, hv2, hu3, hv3]
    exact congrArg₂ (· + ·) (fin4_beq_and_ite v2f u2f 1 2) (fin4_beq_and_ite v3f u3f 1 2)
  have hi1_3_eq : i1_3 = (if v2f = 1 ∧ u2f = 3 then 1 else 0) + (if v3f = 1 ∧ u3f = 3 then 1 else 0) := by
    dsimp only [i1_3]; rw [hu2, hv2, hu3, hv3]
    exact congrArg₂ (· + ·) (fin4_beq_and_ite v2f u2f 1 3) (fin4_beq_and_ite v3f u3f 1 3)
  have hk1_eq : k1 = 8 := by
    have hsum_u2 := fin4_indicator_sum u2f v2f
    have hsum_u3 := fin4_indicator_sum u3f v3f
    dsimp only [k1, o1_1, p]
    rw [he_eq, ho1_0_eq, ho1_2_eq, ho1_3_eq]
    omega
  have hi1_sum : i1_0 + i1_1 + i1_2 + i1_3 + q + e = 8 := by
    have hsum_v2 := fin4_indicator_sum_symm u2f v2f
    have hsum_v3 := fin4_indicator_sum_symm u3f v3f
    dsimp only [i1_1, q]
    rw [he_eq, hi1_0_eq, hi1_2_eq, hi1_3_eq]
    omega
  have ho12 : o1_2 + o0_2 ≤ 1 := by
    have h1 : o1_2 ≤ B.m22 + B.m32 := by
      rw [ho1_2_eq, hB22, hB32]
      exact Nat.add_le_add (fin4_indicator_le u2f v2f 2) (fin4_indicator_le u3f v3f 2)
    dsimp only [o0_2]; omega
  have ho13 : o1_3 + o0_3 ≤ 1 := by
    have h1 : o1_3 ≤ B.m23 + B.m33 := by
      rw [ho1_3_eq, hB23, hB33]
      exact Nat.add_le_add (fin4_indicator_le u2f v2f 3) (fin4_indicator_le u3f v3f 3)
    dsimp only [o0_3]; omega
  have hi12 : i1_2 + i0_2 ≤ 1 := by
    have h1 : i1_2 ≤ A.m22 + A.m23 := by
      rw [hi1_2_eq, hA22, hA23]
      exact Nat.add_le_add (fin4_indicator_le v2f u2f 2) (fin4_indicator_le v3f u3f 2)
    dsimp only [i0_2]; omega
  have hi13 : i1_3 + i0_3 ≤ 1 := by
    have h1 : i1_3 ≤ A.m32 + A.m33 := by
      rw [hi1_3_eq, hA32, hA33]
      exact Nat.add_le_add (fin4_indicator_le v2f u2f 3) (fin4_indicator_le v3f u3f 3)
    dsimp only [i0_3]; omega
  have hloop := mulLoopR_models B40 base 4 k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
    o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) ho12 ho13 hi12 hi13 (by omega) (by omega)
    (Nat.min p q + 1) 0 (by omega) Vec8.zero (fun _ => 0) (Vec8.zero_models B40)
  have hspec_eq : (fun s : Fin 262 => 0 + ∑ idx ∈ Finset.range (Nat.min p q + 1),
      mulLoopRStepSpec base 4 k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
        o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (0 + idx) s) = mulClosedFormCoeff a b := by
    funext s
    simp only [Nat.zero_add]
    rw [sum_r_dpq_eq_sum_K (f0 a) (g0 b) base 4 k1 e p q o0_0 o0_2 o0_3 i0_0 i0_2 i0_3
      o1_0 o1_1 o1_2 o1_3 i1_0 i1_1 i1_2 i1_3 (by omega) (by omega) (by omega) (by omega)
      (card_f0_fiber a) (card_g0_fiber b) s]
    -- Partition `p0 : Perm (Fin 8)` by `K = mOf p0`
    let mOf : Equiv.Perm (Fin 8) → (Fin 4 → Fin 4 → Fin 9) := fun p0 i j =>
      ⟨cmat (f0 a) (g0 b) p0 j i, by
        have hle : cmat (f0 a) (g0 b) p0 j i ≤ 8 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 8)
        omega⟩
    have hmOf_valid : ∀ p0 : Equiv.Perm (Fin 8),
        mOf p0 ∈ validMatFinset (vec4 i0_0 p i0_2 i0_3) (vec4 o0_0 q o0_2 o0_3) := by
      intro p0; rw [mem_validMatFinset]
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hsum : ∑ j : Fin 4, (Finset.univ.filter fun u : Fin 8 => f0 a u = i ∧ g0 b (p0 u) = j).card =
            (Finset.univ.filter fun u : Fin 8 => f0 a u = i).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext u; simp
          · intro j₁ _ j₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro u hu1 hu2; simp only [Finset.mem_filter] at hu1 hu2; exact hne (hu1.2.2.symm.trans hu2.2.2)
        change ∑ j : Fin 4, (Finset.univ.filter fun u : Fin 8 => f0 a u = i ∧ g0 b (p0 u) = j).card = _
        rw [hsum, ← Fintype.card_subtype, card_f0_fiber a i]
      · have hsum : ∑ i : Fin 4, (Finset.univ.filter fun u : Fin 8 => f0 a u = i ∧ g0 b (p0 u) = j).card =
            (Finset.univ.filter fun u : Fin 8 => g0 b (p0 u) = j).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext u; simp
          · intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro u hu1 hu2; simp only [Finset.mem_filter] at hu1 hu2; exact hne (hu1.2.1.symm.trans hu2.2.1)
        change ∑ i : Fin 4, (Finset.univ.filter fun u : Fin 8 => f0 a u = i ∧ g0 b (p0 u) = j).card = _
        rw [hsum, ← Fintype.card_subtype]
        have hbij : Fintype.card { u : Fin 8 // g0 b (p0 u) = j } = Fintype.card { u : Fin 8 // g0 b u = j } :=
          Fintype.card_congr
            { toFun := fun u => ⟨p0 u.1, u.2⟩
              invFun := fun u => ⟨p0⁻¹ u.1, by simp [perm_apply_inv, u.2]⟩
              left_inv := fun u => by ext; simp [perm_inv_apply]
              right_inv := fun u => by ext; simp [perm_apply_inv] }
        rw [hbij, card_g0_fiber b j]
    let F : Equiv.Perm (Fin 8) → ℕ := fun p0 =>
      SymPowerComb.falling 11 (bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1)) *
        (Finset.univ.filter fun q : Equiv.Perm (Fin (8 - bridgeCount 8 (rep8 a) (rep8 b * embedH 8 p0 1))) =>
          s.1 = matIdx (packMat4Fun (fun i j =>
            cmat (block4 8) (block4 8) (reducedPerm 8 (rep8 a) (rep8 b * embedH 8 p0 1) q) j i))).card
    have hfib : (∑ K ∈ validMatFinset (vec4 i0_0 p i0_2 i0_3) (vec4 o0_0 q o0_2 o0_3),
        ∑ p0 ∈ Finset.univ.filter (fun p0 : Equiv.Perm (Fin 8) => mOf p0 = K), F p0) =
        ∑ p0 : Equiv.Perm (Fin 8), F p0 := by
      generalize validMatFinset (vec4 i0_0 p i0_2 i0_3) (vec4 o0_0 q o0_2 o0_3) = V at hmOf_valid ⊢
      exact sum_fiberwise_univ V mOf F hmOf_valid
    have hcoeff_def : ∑ p0 : Equiv.Perm (Fin 8), F p0 = mulClosedFormCoeff a b s := by
      unfold mulClosedFormCoeff
      exact Finset.sum_congr rfl fun p0 _ => rfl
    refine Eq.trans ?_ (hfib.trans hcoeff_def)
    refine Finset.sum_congr rfl fun K hK => ?_
    -- If fiber is empty, both sides are 0; if p0 ∈ fiber, use matSum_eq_sum_equiv!
    have hfilt_card : (Finset.univ.filter fun p0 : Equiv.Perm (Fin 8) => mOf p0 = K).card =
        Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat (f0 a) (g0 b) p0 j i = (K i j).1 } := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr
        { toFun := fun ⟨p0, hp⟩ => ⟨p0, fun i j => congrArg Fin.val (congr_fun (congr_fun hp i) j)⟩
          invFun := fun ⟨p0, hp⟩ => ⟨p0, by funext i j; exact Fin.ext (hp i j)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    by_cases hne : (Finset.univ.filter fun p0 : Equiv.Perm (Fin 8) => mOf p0 = K).Nonempty
    · obtain ⟨p0_rep, hp0_rep⟩ := hne
      have hper : ∀ p0 ∈ Finset.univ.filter (fun p0 : Equiv.Perm (Fin 8) => mOf p0 = K),
          F p0 =
          matSum matIdx
            (SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
              ((o1_0 + (K 1 0).1).factorial * o1_1.factorial * (i1_0 + (K 0 1).1).factorial * i1_1.factorial))
            (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
            (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
            (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1)) s := by
        intro p0 hp0
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp0
        have hcmat_eq : ∀ i j : Fin 4, cmat (f0 a) (g0 b) p0 j i = (K i j).1 :=
          fun i j => congrArg Fin.val (congr_fun (congr_fun hp0 i) j)
        let π₁ := rep8 a
        let π₂' := rep8 b * embedH 8 p0 1
        let fR : { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } → Fin 4 :=
          fun v => block4 8 (rightSource 8 π₁ π₂' v.1)
        let fL : { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false } → Fin 4 :=
          fun m => block4 8 (leftTarget 8 π₁ π₂' m.1)
        have hbr : bridgeCount 8 π₁ π₂' = e + (K 1 1).1 := by
          rw [bridgeCount_eq a b p0, ← he_eq, hcmat_eq 1 1]
        have hfR : ∀ i : Fin 4, Fintype.card { v // fR v = i } =
            vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) i := by
          intro i; rw [card_nonRightBridge_fiber a b p0 i]
          fin_cases i
          · rw [hi1_0_eq, ← hcmat_eq 0 1]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
          · dsimp only [vec4]; simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]; rfl
          · rw [hi1_2_eq, ← hcmat_eq 2 1]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
          · rw [hi1_3_eq, ← hcmat_eq 3 1]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
        have hfL : ∀ j : Fin 4, Fintype.card { m // fL m = j } =
            vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) j := by
          intro j; rw [card_nonLeftBridge_fiber a b p0 j]
          fin_cases j
          · rw [ho1_0_eq, ← hcmat_eq 1 0]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
          · dsimp only [vec4]; simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]; rfl
          · rw [ho1_2_eq, ← hcmat_eq 1 2]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
          · rw [ho1_3_eq, ← hcmat_eq 1 3]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
        have hcardR : Fintype.card { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } ≤ 8 := by
          calc Fintype.card { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false }
              ≤ Fintype.card (DualSlot 8) := Fintype.card_subtype_le _
            _ = 8 := (Fintype.card_congr (finToDual 8).symm).trans (Fintype.card_fin 8)
        rw [mem_validMatFinset] at hK
        have hK_c2 : (K 1 2).1 ≤ o0_2 := by
          have := hK.2 2; simp only [Fin.sum_univ_four, vec4] at this; omega
        have hK_c3 : (K 1 3).1 ≤ o0_3 := by
          have := hK.2 3; simp only [Fin.sum_univ_four, vec4] at this; omega
        have hK_r2 : (K 2 1).1 ≤ i0_2 := by
          have := hK.1 2; simp only [Fin.sum_univ_four, vec4] at this; omega
        have hK_r3 : (K 3 1).1 ≤ i0_3 := by
          have := hK.1 3; simp only [Fin.sum_univ_four, vec4] at this; omega
        have hms := congrFun (matSum_eq_sum_equiv matIdx fR fL
          (SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1))
          (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
          (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
          (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1))
          hfR hfL hcardR (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega)) s
        have hfact : SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
            ((vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) 0).factorial *
             (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) 1).factorial *
             (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) 0).factorial *
             (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) 1).factorial) =
            SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
            ((o1_0 + (K 1 0).1).factorial * o1_1.factorial * (i1_0 + (K 0 1).1).factorial * i1_1.factorial) := rfl
        refine Eq.trans ?_ (hms.symm.trans (congrArg (fun w => matSum matIdx w
          (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
          (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
          (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1)) s) hfact))
        dsimp only [F]
        refine congrArg₂ (· * ·) (by rw [hk1_eq, ← hbr]) ?_
        rw [← Fintype.card_subtype, ← Fintype.card_subtype]
        refine Fintype.card_congr
          { toFun := fun ⟨q, hq⟩ => ⟨permToNonBridgeEquiv π₁ π₂' q, by
              have hpm : packMat4Fun (fun i j => cmat (block4 8) (block4 8) (reducedPerm 8 π₁ π₂' q) j i) =
                  base + packMat4Fun (fun i j => (stripRowCol1 K i j).1) +
                  packMat4Fun (fun i j => cmat fR fL (permToNonBridgeEquiv π₁ π₂' q) j i) := by
                have h0 := reducedPerm_packMat4Fun_eq a b p0 q
                dsimp only at h0
                have hmOf_eq : (fun i j : Fin 4 => (⟨cmat (f0 a) (g0 b) p0 j i, by
                    have hle : cmat (f0 a) (g0 b) p0 j i ≤ 8 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 8)
                    omega⟩ : Fin 9)) = K := hp0
                rw [hmOf_eq] at h0
                exact h0
              exact hq.trans (congrArg matIdx hpm)⟩
            invFun := fun ⟨e_nb, he⟩ => ⟨(permToNonBridgeEquiv π₁ π₂').symm e_nb, by
              have hpm : packMat4Fun (fun i j => cmat (block4 8) (block4 8) (reducedPerm 8 π₁ π₂' ((permToNonBridgeEquiv π₁ π₂').symm e_nb)) j i) =
                  base + packMat4Fun (fun i j => (stripRowCol1 K i j).1) +
                  packMat4Fun (fun i j => cmat fR fL e_nb j i) := by
                have h0 := reducedPerm_packMat4Fun_eq a b p0 ((permToNonBridgeEquiv π₁ π₂').symm e_nb)
                dsimp only at h0
                have hinv : nonBridgeEquiv π₁ π₂' ((permToNonBridgeEquiv π₁ π₂').symm e_nb) = e_nb :=
                  Equiv.apply_symm_apply (permToNonBridgeEquiv π₁ π₂') e_nb
                have hmOf_eq : (fun i j : Fin 4 => (⟨cmat (f0 a) (g0 b) p0 j i, by
                    have hle : cmat (f0 a) (g0 b) p0 j i ≤ 8 := (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin 8)
                    omega⟩ : Fin 9)) = K := hp0
                rw [hmOf_eq, hinv] at h0
                exact h0
              exact he.trans (congrArg matIdx hpm.symm)⟩
            left_inv := fun ⟨q, _⟩ => by apply Subtype.ext; exact Equiv.symm_apply_apply (permToNonBridgeEquiv π₁ π₂') q
            right_inv := fun ⟨e_nb, _⟩ => by apply Subtype.ext; exact Equiv.apply_symm_apply (permToNonBridgeEquiv π₁ π₂') e_nb }
      -- Now use `hper` on both the fiber sum AND `p0_rep`!
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul, hfilt_card]
      -- And `cardK * matSum (w * fact) = matSum ((w * cardK) * fact)` via `matSum_eq_sum_equiv` at `p0_rep`!
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp0_rep
      have hcmat_eq : ∀ i j : Fin 4, cmat (f0 a) (g0 b) p0_rep j i = (K i j).1 :=
        fun i j => congrArg Fin.val (congr_fun (congr_fun hp0_rep i) j)
      let π₁ := rep8 a
      let π₂' := rep8 b * embedH 8 p0_rep 1
      let fR : { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } → Fin 4 :=
        fun v => block4 8 (rightSource 8 π₁ π₂' v.1)
      let fL : { m : DualSlot 8 // isLeftBridge 8 π₁ π₂' m = false } → Fin 4 :=
        fun m => block4 8 (leftTarget 8 π₁ π₂' m.1)
      have hfR : ∀ i : Fin 4, Fintype.card { v // fR v = i } =
          vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) i := by
        intro i; rw [card_nonRightBridge_fiber a b p0_rep i]
        fin_cases i
        · rw [hi1_0_eq, ← hcmat_eq 0 1]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
        · dsimp only [vec4]; simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]; rfl
        · rw [hi1_2_eq, ← hcmat_eq 2 1]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
        · rw [hi1_3_eq, ← hcmat_eq 3 1]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
      have hfL : ∀ j : Fin 4, Fintype.card { m // fL m = j } =
          vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) j := by
        intro j; rw [card_nonLeftBridge_fiber a b p0_rep j]
        fin_cases j
        · rw [ho1_0_eq, ← hcmat_eq 1 0]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
        · dsimp only [vec4]; simp only [Fin.mk_one, Fin.isValue, ↓reduceIte]; rfl
        · rw [ho1_2_eq, ← hcmat_eq 1 2]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
        · rw [ho1_3_eq, ← hcmat_eq 1 3]; dsimp only [vec4, u2f, v2f, u3f, v3f]; simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, ↓reduceIte]; rw [if_neg (by decide)]
      have hcardR : Fintype.card { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false } ≤ 8 := by
        calc Fintype.card { v : DualSlot 8 // isRightBridge 8 π₁ π₂' v = false }
            ≤ Fintype.card (DualSlot 8) := Fintype.card_subtype_le _
          _ = 8 := (Fintype.card_congr (finToDual 8).symm).trans (Fintype.card_fin 8)
      rw [mem_validMatFinset] at hK
      have hK_c2 : (K 1 2).1 ≤ o0_2 := by have := hK.2 2; simp only [Fin.sum_univ_four, vec4] at this; omega
      have hK_c3 : (K 1 3).1 ≤ o0_3 := by have := hK.2 3; simp only [Fin.sum_univ_four, vec4] at this; omega
      have hK_r2 : (K 2 1).1 ≤ i0_2 := by have := hK.1 2; simp only [Fin.sum_univ_four, vec4] at this; omega
      have hK_r3 : (K 3 1).1 ≤ i0_3 := by have := hK.1 3; simp only [Fin.sum_univ_four, vec4] at this; omega
      have hms1 := congrFun (matSum_eq_sum_equiv matIdx fR fL
        (SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1))
        (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
        (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
        (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1))
        hfR hfL hcardR (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega)) s
      have hms2 := congrFun (matSum_eq_sum_equiv matIdx fR fL
        (SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
          Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat (f0 a) (g0 b) p0 j i = (K i j).1 })
        (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
        (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
        (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1))
        hfR hfL hcardR (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega) (by dsimp only [vec4]; omega)) s
      have hfact1 : SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
          ((o1_0 + (K 1 0).1).factorial * o1_1.factorial * (i1_0 + (K 0 1).1).factorial * i1_1.factorial) =
          SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
          ((vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) 0).factorial *
           (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) 1).factorial *
           (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) 0).factorial *
           (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) 1).factorial) := rfl
      have hfact2 : SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
          Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat (f0 a) (g0 b) p0 j i = (K i j).1 } *
          ((o1_0 + (K 1 0).1).factorial * o1_1.factorial * (i1_0 + (K 0 1).1).factorial * i1_1.factorial) =
          SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
          Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat (f0 a) (g0 b) p0 j i = (K i j).1 } *
          ((vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) 0).factorial *
           (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1) 1).factorial *
           (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) 0).factorial *
           (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1) 1).factorial) := rfl
      have hms1' := (congrArg (fun w => matSum matIdx w
        (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
        (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
        (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1)) s) hfact1).trans hms1
      have hms2' := (congrArg (fun w => matSum matIdx w
        (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
        (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
        (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1)) s) hfact2).trans hms2
      exact hms2'.trans ((by ring : _ = Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat (f0 a) (g0 b) p0 j i = (K i j).1 } * _).trans (congrArg _ hms1'.symm))
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hcard0 : Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat (f0 a) (g0 b) p0 j i = (K i j).1 } = 0 := by
        rw [← hfilt_card, hne, Finset.card_empty]
      have hrhs : ∑ p0 ∈ Finset.univ.filter (fun p0 : Equiv.Perm (Fin 8) => mOf p0 = K), F p0 = 0 := by
        rw [hne, Finset.sum_empty]
      have hlhs : matSum matIdx
          (SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
            Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat (f0 a) (g0 b) p0 j i = (K i j).1 } *
            ((o1_0 + (K 1 0).1).factorial * o1_1.factorial * (i1_0 + (K 0 1).1).factorial * i1_1.factorial))
          (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
          (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
          (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1)) s = 0 := by
        have hw0 : SymPowerComb.falling (4 + k1 - 1) (e + (K 1 1).1) *
            Fintype.card { p0 : Equiv.Perm (Fin 8) // ∀ i j, cmat (f0 a) (g0 b) p0 j i = (K i j).1 } *
            ((o1_0 + (K 1 0).1).factorial * o1_1.factorial * (i1_0 + (K 0 1).1).factorial * i1_1.factorial) = 0 := by
          rw [hcard0]; simp
        exact Eq.trans (congrArg (fun w => matSum matIdx w
          (base + packMat4Fun (fun i j => (stripRowCol1 K i j).1))
          (vec4 (i1_0 + (K 0 1).1) i1_1 (i1_2 + (K 2 1).1) (i1_3 + (K 3 1).1))
          (vec4 (o1_0 + (K 1 0).1) o1_1 (o1_2 + (K 1 2).1) (o1_3 + (K 1 3).1)) s) hw0) (by unfold matSum; simp)
      exact hlhs.trans hrhs.symm
  exact Eq.subst (motive := fun f => Vec8.Models B40 _ f) hspec_eq hloop

/-- **Master Multiplication Lifting Theorem**:
Any kernel-checked equality `mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4 = unpackToVec8 (mkPow33 B40) 130 p Vec8.zero`
with a valid, non-overflowing packed entry `p` immediately implies the exact complex matrix identity
`T8 a * T8 b = (1 / (8!)^2) • ∑ s, decodePacked 130 p s • T8 s`. -/
theorem T8_mul_of_vec8_eq (a b : Fin 262) (p : ℕ)
    (hval : PackedValid 130 p)
    (hbound : ∀ s : Fin 262, decodePacked 130 p s < B40)
    (heq : mulClosedFormVec (mkPow33 B40) (mat8 a) (mat8 b) 4 =
      unpackToVec8 (mkPow33 B40) 130 p Vec8.zero) :
    T8 a * T8 b =
    ((((1 : ℚ) / ((Nat.factorial 8 : ℚ) * (Nat.factorial 8 : ℚ))) : ℂ)) •
      ∑ s : Fin 262, ((decodePacked 130 p s : ℕ) : ℂ) • T8 s := by
  have hm1 := mulClosedFormVec_models a b
  have hm2 : Vec8.Models B40 (unpackToVec8 (mkPow33 B40) 130 p Vec8.zero) (decodePacked 130 p) := by
    have h := unpackToVec8_models B40 130 p Vec8.zero (fun _ => 0) hval (Vec8.zero_models B40)
    have hfun : (fun s : Fin 262 => (0 : ℕ) + decodePacked 130 p s) = decodePacked 130 p := by
      funext s; exact Nat.zero_add _
    exact hfun ▸ h
  rw [heq] at hm1
  have hcoeff := Vec8.eq_of_models hm1 hm2 (mulClosedFormCoeff_lt_B40 a b) hbound
  rw [T8_mul_eq_closedForm a b]
  exact congrArg ((((1 : ℚ) / ((Nat.factorial 8 : ℚ) * (Nat.factorial 8 : ℚ))) : ℂ) • ·)
    (Finset.sum_congr rfl fun s _ => by rw [hcoeff s])

end Entanglement.LowDimK8
