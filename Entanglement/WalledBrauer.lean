/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Relation

/-!
# Universal Walled Brauer Algebra `B_{k+2, k}(d)`

This module defines the partially transposed permutation operators `B_π` (eq. 4.9) on
`(ℂ^d)^{⊗ n}` for arbitrary slot count `n`, dual-slot indicator `dual : Fin n → Bool`,
and permutation `π : Equiv.Perm (Fin n)`, and proves:
1. `wbOp_conjTranspose`: `(B_π)ᴴ = B_{π⁻¹}`
2. `wbOp_mul_of_witness`: Universal diagram multiplication law `B_π * B_σ = d^L • B_τ`
   via a finite label/reachability witness independent of `d`.
-/

open scoped Matrix BigOperators

noncomputable section

namespace Entanglement

/-- Walled Brauer operator `B_π` on `(ℂ^d)^{⊗ n}` with dual-slot indicator `dual : Fin n → Bool`
(eq. 4.9): `(B_π)_{r, c} = ∏_m δ_{a_m, b_{π(m)}}` where `a_m = c_m` if `dual m` else `r_m`,
and `b_m = r_m` if `dual m` else `c_m`. -/
def wbOp {d n : ℕ} (dual : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of fun r c =>
    if ∀ m : Fin n,
      (if dual m then c m else r m) = (if dual (π m) then r (π m) else c (π m))
    then 1 else 0

/-- Adjoint identity `(B_π)ᴴ = B_{π⁻¹}` (Subsection 4.3). -/
lemma wbOp_conjTranspose {d n : ℕ} (dual : Fin n → Bool) (π : Equiv.Perm (Fin n)) :
    (wbOp (d := d) dual π)ᴴ = wbOp (d := d) dual π⁻¹ := by
  ext r c
  simp only [wbOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hiff :
      (∀ m : Fin n,
        (if dual m then r m else c m) = (if dual (π m) then c (π m) else r (π m))) ↔
      (∀ m : Fin n,
        (if dual m then c m else r m) = (if dual (π⁻¹ m) then r (π⁻¹ m) else c (π⁻¹ m))) := by
    constructor
    · intro h m
      have hm := h (π⁻¹ m)
      simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hm
      exact hm.symm
    · intro h m
      have hm := h (π m)
      simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hm
      exact hm.symm
  by_cases h1 : ∀ m : Fin n,
      (if dual m then r m else c m) = (if dual (π m) then c (π m) else r (π m))
  · have h2 := hiff.mp h1
    simp only [h1, h2, ↓reduceIte, star_one]
  · have h2 : ¬∀ m : Fin n,
        (if dual m then c m else r m) = (if dual (π⁻¹ m) then r (π⁻¹ m) else c (π⁻¹ m)) :=
      fun h => h1 (hiff.mpr h)
    simp only [h1, h2, ↓reduceIte, star_zero]

/-- Vertex type `Fin 3 × Fin n` for diagram composition:
`0` = row `r`, `1` = column `c`, `2` = internal summation index `x`. -/
abbrev WBVert (n : ℕ) := Fin 3 × Fin n

/-- Evaluate a `WBVert n` at `(r, c, x)`. -/
def wbEvalVert {d n : ℕ} (r c x : Fin n → Fin d) : WBVert n → Fin d
  | (⟨0, _⟩, m) => r m
  | (⟨1, _⟩, m) => c m
  | (⟨2, _⟩, m) => x m

/-- Left boundary vertex `a_out m` (`c m` if `dual m` else `r m`). -/
def wbAOut {n : ℕ} (dual : Fin n → Bool) (m : Fin n) : WBVert n :=
  if dual m then (1, m) else (0, m)

/-- Right boundary vertex `b_out m` (`r m` if `dual m` else `c m`). -/
def wbBOut {n : ℕ} (dual : Fin n → Bool) (m : Fin n) : WBVert n :=
  if dual m then (0, m) else (1, m)

lemma wbEvalVert_wbAOut {d n : ℕ} (r c x : Fin n → Fin d) (dual : Fin n → Bool) (m : Fin n) :
    wbEvalVert r c x (wbAOut dual m) = if dual m then c m else r m := by
  cases h : dual m <;> simp [wbAOut, wbEvalVert, h]

/-- The `2n` undirected edges of composing `B_π` and `B_σ`. -/
def wbAdj {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) (u v : WBVert n) : Prop :=
  (∃ m : Fin n,
    (u = (if dual m then (2, m) else (0, m)) ∧ v = (if dual (π m) then (0, π m) else (2, π m))) ∨
    (v = (if dual m then (2, m) else (0, m)) ∧ u = (if dual (π m) then (0, π m) else (2, π m)))) ∨
  (∃ m : Fin n,
    (u = (if dual m then (1, m) else (2, m)) ∧ v = (if dual (σ m) then (2, σ m) else (1, σ m))) ∨
    (v = (if dual m then (1, m) else (2, m)) ∧ u = (if dual (σ m) then (2, σ m) else (1, σ m))))

/-- Boolean single-step adjacency for `wbAdj`. -/
def wbAdjBool {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) (u v : WBVert n) : Bool :=
  (List.finRange n).any (fun m =>
    let u1 : WBVert n := if dual m then (2, m) else (0, m)
    let v1 : WBVert n := if dual (π m) then (0, π m) else (2, π m)
    let u2 : WBVert n := if dual m then (1, m) else (2, m)
    let v2 : WBVert n := if dual (σ m) then (2, σ m) else (1, σ m)
    (u == u1 && v == v1) || (v == u1 && u == v1) ||
    (u == u2 && v == v2) || (v == u2 && u == v2))

/-- Bounded-depth reachability in `wbAdjBool`. -/
def wbReach {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ℕ → WBVert n → WBVert n → Bool
  | 0, u, v => u == v
  | fuel + 1, u, v =>
      (u == v) ||
      (List.finRange 3).any (fun k =>
        (List.finRange n).any (fun m =>
          wbAdjBool dual π σ u (k, m) && wbReach dual π σ fuel (k, m) v))

lemma wbAdjBool_sound {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n))
    (u v : WBVert n) (h : wbAdjBool dual π σ u v = true) :
    wbAdj dual π σ u v := by
  simp only [wbAdjBool, List.any_eq_true, List.mem_finRange, true_and,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨m, ((h1 | h2) | h3) | h4⟩
  · exact Or.inl ⟨m, Or.inl h1⟩
  · exact Or.inl ⟨m, Or.inr h2⟩
  · exact Or.inr ⟨m, Or.inl h3⟩
  · exact Or.inr ⟨m, Or.inr h4⟩

lemma wbReach_sound {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ∀ (fuel : ℕ) (u v : WBVert n), wbReach dual π σ fuel u v = true →
      Relation.EqvGen (wbAdj dual π σ) u v := by
  intro fuel
  induction fuel with
  | zero =>
    intro u v h
    simp only [wbReach, beq_iff_eq] at h
    subst h; exact Relation.EqvGen.refl u
  | succ fuel ih =>
    intro u v h
    simp only [wbReach, Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_finRange,
      true_and, Bool.and_eq_true] at h
    rcases h with rfl | ⟨k, m, hadj, hrec⟩
    · exact Relation.EqvGen.refl u
    · exact Relation.EqvGen.trans u (k, m) v
        (Relation.EqvGen.rel u (k, m) (wbAdjBool_sound dual π σ u (k, m) hadj))
        (ih (k, m) v hrec)

/-- If `(r, c, x)` satisfies the `π` and `σ` constraints, then `wbEvalVert r c x` is constant
on equivalence classes of `wbAdj`. -/
lemma wbEvalVert_eq_of_eqv {d n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n))
    (r c x : Fin n → Fin d)
    (hπ : ∀ m : Fin n,
      (if dual m then x m else r m) = (if dual (π m) then r (π m) else x (π m)))
    (hσ : ∀ m : Fin n,
      (if dual m then c m else x m) = (if dual (σ m) then x (σ m) else c (σ m)))
    {u v : WBVert n} (h : Relation.EqvGen (wbAdj dual π σ) u v) :
    wbEvalVert r c x u = wbEvalVert r c x v := by
  induction h with
  | rel a b hab =>
    rcases hab with ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hm := hπ m; cases h1 : dual m <;> cases h2 : dual (π m) <;> simp_all [wbEvalVert]
    · have hm := (hπ m).symm; cases h1 : dual m <;> cases h2 : dual (π m) <;> simp_all [wbEvalVert]
    · have hm := hσ m; cases h1 : dual m <;> cases h2 : dual (σ m) <;> simp_all [wbEvalVert]
    · have hm := (hσ m).symm; cases h1 : dual m <;> cases h2 : dual (σ m) <;> simp_all [wbEvalVert]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- Canonical representative vertex of component `k : Fin (n + L)`. -/
def wbCanonVert {n L : ℕ} (dual : Fin n → Bool) (loopRep : Fin L → Fin n)
    (k : Fin (n + L)) : WBVert n :=
  if h : k.1 < n then wbAOut dual ⟨k.1, h⟩
  else (2, loopRep ⟨k.1 - n, by omega⟩)

/-- **Universal Walled Brauer Multiplication Law** (from a finite `d`-independent witness).
For any `d, n, dual, π, σ`, if `(L, τ, label, loopRep)` satisfies the finite component-labeling
and reachability checks, then `B_π * B_σ = d^L • B_τ`. -/
lemma wbOp_mul_of_witness {d n L : ℕ} (dual : Fin n → Bool)
    (π σ τ : Equiv.Perm (Fin n))
    (label : WBVert n → Fin (n + L))
    (loopRep : Fin L → Fin n)
    (h_aout : ∀ m : Fin n, label (wbAOut dual m) = ⟨m.1, by omega⟩)
    (h_bout : ∀ m : Fin n, label (wbBOut dual (τ m)) = ⟨m.1, by omega⟩)
    (h_loop : ∀ ℓ : Fin L, label (2, loopRep ℓ) = ⟨n + ℓ.1, by omega⟩)
    (h_pi : ∀ m : Fin n,
      label (if dual m then (2, m) else (0, m)) =
      label (if dual (π m) then (0, π m) else (2, π m)))
    (h_sigma : ∀ m : Fin n,
      label (if dual m then (1, m) else (2, m)) =
      label (if dual (σ m) then (2, σ m) else (1, σ m)))
    (h_reach_tau : ∀ m : Fin n,
      wbReach dual π σ (3 * n) (wbAOut dual m) (wbBOut dual (τ m)) = true)
    (h_reach_x : ∀ m : Fin n,
      wbReach dual π σ (3 * n) (2, m) (wbCanonVert dual loopRep (label (2, m))) = true) :
    wbOp (d := d) dual π * wbOp (d := d) dual σ = (d : ℂ) ^ L • wbOp (d := d) dual τ := by
  ext r c
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, wbOp, Matrix.of_apply]
  let P (x : Fin n → Fin d) : Prop :=
    (∀ m : Fin n, (if dual m then x m else r m) = (if dual (π m) then r (π m) else x (π m))) ∧
    (∀ m : Fin n, (if dual m then c m else x m) = (if dual (σ m) then x (σ m) else c (σ m)))
  have hsum_card :
      ∑ x : Fin n → Fin d,
        (if ∀ m : Fin n, (if dual m then x m else r m) = (if dual (π m) then r (π m) else x (π m))
          then (1 : ℂ) else 0) *
        (if ∀ m : Fin n, (if dual m then c m else x m) = (if dual (σ m) then x (σ m) else c (σ m))
          then (1 : ℂ) else 0) =
      ((Finset.univ.filter P).card : ℂ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    congr 1; ext x
    by_cases h1 : ∀ m : Fin n, (if dual m then x m else r m) = (if dual (π m) then r (π m) else x (π m))
    · by_cases h2 : ∀ m : Fin n, (if dual m then c m else x m) = (if dual (σ m) then x (σ m) else c (σ m))
      · simp [P, h1, h2]
      · simp [P, h1, h2]
    · simp [P, h1]
  rw [hsum_card]
  by_cases hτ : ∀ m : Fin n,
      (if dual m then c m else r m) = (if dual (τ m) then r (τ m) else c (τ m))
  · simp only [hτ, ↓reduceIte, mul_one]
    let evalComp (lv : Fin L → Fin d) (k : Fin (n + L)) : Fin d :=
      if h : k.1 < n then
        (if dual ⟨k.1, h⟩ then c ⟨k.1, h⟩ else r ⟨k.1, h⟩)
      else
        lv ⟨k.1 - n, by omega⟩
    let mkX (lv : Fin L → Fin d) : Fin n → Fin d := fun m => evalComp lv (label (2, m))
    have hcard : (Finset.univ.filter P).card = Fintype.card (Fin L → Fin d) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun (x : Fin n → Fin d) _ => fun ℓ => x (loopRep ℓ)) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro x1 hx1 x2 hx2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
        funext m
        have eq1 := wbEvalVert_eq_of_eqv dual π σ r c x1 hx1.1 hx1.2
          (wbReach_sound dual π σ (3 * n) _ _ (h_reach_x m))
        have eq2 := wbEvalVert_eq_of_eqv dual π σ r c x2 hx2.1 hx2.2
          (wbReach_sound dual π σ (3 * n) _ _ (h_reach_x m))
        simp only [wbCanonVert] at eq1 eq2
        split_ifs at eq1 eq2 with hlt
        · rw [wbEvalVert_wbAOut] at eq1 eq2
          exact eq1.trans eq2.symm
        · simp only [wbEvalVert] at eq1 eq2
          exact eq1.trans ((congr_fun heq _).trans eq2.symm)
      · intro lv _
        refine ⟨mkX lv, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hval : ∀ v : WBVert n, wbEvalVert r c (mkX lv) v = evalComp lv (label v) := by
            rintro ⟨k, m⟩
            fin_cases k
            · change wbEvalVert r c (mkX lv) (0, m) = evalComp lv (label (0, m))
              by_cases hd : dual m
              · have h1 := h_bout (τ⁻¹ m)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
                have hbo : wbBOut dual m = (0, m) := by simp [wbBOut, hd]
                rw [hbo] at h1
                rw [h1]
                simp only [wbEvalVert, evalComp, (τ.symm m).isLt, ↓reduceDIte]
                have hτm := hτ (τ⁻¹ m)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hτm
                simp [hd] at hτm
                exact hτm.symm
              · have hao : wbAOut dual m = (0, m) := by simp [wbAOut, hd]
                have h1 := h_aout m; rw [hao] at h1
                rw [h1]
                simp [wbEvalVert, evalComp, hd]
            · change wbEvalVert r c (mkX lv) (1, m) = evalComp lv (label (1, m))
              by_cases hd : dual m
              · have hao : wbAOut dual m = (1, m) := by simp [wbAOut, hd]
                have h1 := h_aout m; rw [hao] at h1
                rw [h1]
                simp [wbEvalVert, evalComp, hd]
              · have h1 := h_bout (τ⁻¹ m)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h1
                have hbo : wbBOut dual m = (1, m) := by simp [wbBOut, hd]
                rw [hbo] at h1
                rw [h1]
                simp only [wbEvalVert, evalComp, (τ.symm m).isLt, ↓reduceDIte]
                have hτm := hτ (τ⁻¹ m)
                simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hτm
                simp [hd] at hτm
                exact hτm.symm
            · rfl
          constructor
          · intro m
            have h1 := hval (if dual m then (2, m) else (0, m))
            have h2 := hval (if dual (π m) then (0, π m) else (2, π m))
            have he : wbEvalVert r c (mkX lv) (if dual m then (2, m) else (0, m)) =
                wbEvalVert r c (mkX lv) (if dual (π m) then (0, π m) else (2, π m)) := by
              rw [h1, h2, h_pi m]
            cases hd1 : dual m <;> cases hd2 : dual (π m) <;> simp_all [wbEvalVert]
          · intro m
            have h1 := hval (if dual m then (1, m) else (2, m))
            have h2 := hval (if dual (σ m) then (2, σ m) else (1, σ m))
            have he : wbEvalVert r c (mkX lv) (if dual m then (1, m) else (2, m)) =
                wbEvalVert r c (mkX lv) (if dual (σ m) then (2, σ m) else (1, σ m)) := by
              rw [h1, h2, h_sigma m]
            cases hd1 : dual m <;> cases hd2 : dual (σ m) <;> simp_all [wbEvalVert]
        · funext ℓ
          simp only [mkX, h_loop ℓ, evalComp]
          split_ifs with hlt
          · omega
          · exact congr_arg lv (Fin.ext (by omega))
    rw [hcard, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    push_cast; simp
  · simp only [hτ, ↓reduceIte, mul_zero]
    have hempty : Finset.univ.filter P = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      apply hτ
      intro m
      have he := wbEvalVert_eq_of_eqv dual π σ r c x hx.1 hx.2
        (wbReach_sound dual π σ (3 * n) _ _ (h_reach_tau m))
      cases hd1 : dual m <;> cases hd2 : dual (τ m) <;> simp_all [wbAOut, wbBOut, wbEvalVert]
    rw [hempty]; simp

end Entanglement

end
