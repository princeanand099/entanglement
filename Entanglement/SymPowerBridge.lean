/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerAlgebra
import Entanglement.SchurWeyl

/-!
# Symmetric-Power Channel Bridge (`bipartiteChoi_symJL_symJM_eq` & `choiApply_symJL_symJM_maxEnt`)

Bridges the local symmetric-power Choi operators `symJL k d l1` and `symJM k d hk m1`
to the double-coset basis `symOp` (4-term expansion) and evaluates their action on the
maximally entangled input `|Φ⁺_{d^k}⟩⟨Φ⁺_{d^k}|` to recover `wernerState d (wernerParam d k l1 m1)`.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace SymPower

/-- Swap operator between coordinate `0` of `Fin k → Fin d` and the output `Fin d`. -/
def swap0LastMat (k d : ℕ) (hk : 0 < k) :
    Matrix ((Fin k → Fin d) × Fin d) ((Fin k → Fin d) × Fin d) ℂ :=
  Matrix.of fun (x, i) (y, j) =>
    if x ⟨0, hk⟩ = j ∧ i = y ⟨0, hk⟩ ∧ (∀ r : Fin k, r.1 ≠ 0 → x r = y r) then 1 else 0

/-- Extension of `p ∈ S_k` to `S_{k+1}` fixing `k`. -/
private def extPerm (k : ℕ) (p : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun i := if h : i.1 < k then ⟨(p ⟨i.1, h⟩).1, by omega⟩ else i
  invFun i := if h : i.1 < k then ⟨(p⁻¹ ⟨i.1, h⟩).1, by omega⟩ else i
  left_inv i := by
    by_cases h : i.1 < k
    · have hp := (p ⟨i.1, h⟩).2; simp [h, hp]
    · simp [h]
  right_inv i := by
    by_cases h : i.1 < k
    · have hp := (p⁻¹ ⟨i.1, h⟩).2; simp [h, hp]
    · simp [h]

private lemma extPerm_injective (k : ℕ) : Function.Injective (extPerm k) := by
  intro p q h
  ext i
  have hi := Equiv.congr_fun h ⟨i.1, by omega⟩
  simp only [extPerm, Equiv.coe_fn_mk, i.2, ↓reduceDIte, Fin.mk.injEq] at hi
  exact hi

/-- Permutation matrix on `(ℂ^d)^{⊗ m}`. -/
def permMat {m d : ℕ} (σ : Equiv.Perm (Fin m)) :
    Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
  Matrix.of fun x y => if ∀ i : Fin m, x i = y (σ i) then 1 else 0

lemma permMat_mul {m d : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    permMat (d := d) σ * permMat (d := d) τ = permMat (d := d) (τ * σ) := by
  ext x y
  simp only [permMat, Matrix.mul_apply, Matrix.of_apply]
  let z0 : Fin m → Fin d := fun j => x (σ⁻¹ j)
  rw [Finset.sum_eq_single z0]
  · have hz : ∀ i, x i = z0 (σ i) := fun i => by simp [z0]
    simp only [hz, implies_true, ↓reduceIte, one_mul]
    congr 1; apply propext
    constructor
    · intro h i; have hi := h (σ i); simpa [z0, Equiv.Perm.mul_apply] using hi
    · intro h i; have hi := h (σ⁻¹ i); simpa [z0, Equiv.Perm.mul_apply] using hi
  · intro z _ hne
    have hnot : ¬ ∀ i, x i = z (σ i) := by
      intro h; apply hne; funext j; have hj := h (σ⁻¹ j); simpa [z0] using hj.symm
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ z0) h

/-- Decomposition `P_{Sym^{k+1}} = (1/(k+1)) P_0 + (k/(k+1)) P_0 S_0 P_0`. -/
lemma symProjNext_eq_kron_add_swap (k d : ℕ) (hk : 0 < k) :
    symProjNext k d =
      ((1 / ((k : ℂ) + 1)) : ℂ) • kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ) +
      (((k : ℂ) / ((k : ℂ) + 1)) : ℂ) •
        (kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ) *
         swap0LastMat k d hk *
         kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)) := by
  let P0 := kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)
  let s0k : Equiv.Perm (Fin (k + 1)) := Equiv.swap ⟨0, by omega⟩ ⟨k, by omega⟩
  have hP0_sub : P0 =
      (((1 / (Nat.factorial k : ℂ)) : ℂ) •
        ∑ p : Equiv.Perm (Fin k), permMat (d := d) (extPerm k p)).submatrix
        (snocEquiv k d) (snocEquiv k d) := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [P0, kronMat, symProjSingle, permMat, Matrix.submatrix_apply,
      Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply, smul_eq_mul]
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    have hiff : ((∀ i : Fin k, x i = y (p i)) ∧ a = b) ↔
        (∀ i : Fin (k + 1), snocEquiv k d (x, a) i = snocEquiv k d (y, b) (extPerm k p i)) := by
      constructor
      · rintro ⟨hx, rfl⟩ i
        by_cases h : i.1 < k
        · have hp := (p ⟨i.1, h⟩).2; simp [snocEquiv, extPerm, h, hp, hx]
        · simp [snocEquiv, extPerm, h]
      · intro h
        refine ⟨fun i => ?_, ?_⟩
        · have hi := h ⟨i.1, by omega⟩; have hp := (p i).2; simpa [snocEquiv, extPerm, i.2, hp] using hi
        · simpa [snocEquiv, extPerm] using h ⟨k, by omega⟩
    by_cases h1 : ∀ i : Fin k, x i = y (p i)
    · by_cases h2 : a = b
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩), mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1), zero_mul]
  have hS_sub : swap0LastMat k d hk =
      (permMat (d := d) s0k).submatrix (snocEquiv k d) (snocEquiv k d) := by
    ext ⟨x, a⟩ ⟨y, b⟩
    simp only [swap0LastMat, permMat, snocEquiv, Matrix.submatrix_apply, Matrix.of_apply,
      Equiv.coe_fn_mk]
    congr 1; apply propext
    constructor
    · rintro ⟨h0, ha, hrest⟩ i
      by_cases hi0 : i = ⟨0, by omega⟩
      · subst hi0; simp [s0k, hk, h0]
      · by_cases hik : i = ⟨k, by omega⟩
        · subst hik; simp [s0k, hk, ha]
        · have hne0 : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
          have hnek : i.1 ≠ k := fun h => hik (Fin.ext h)
          have hlt : i.1 < k := by have := i.2; omega
          have hs : s0k i = i := Equiv.swap_apply_of_ne_of_ne hi0 hik
          simp [hs, hlt, hrest ⟨i.1, hlt⟩ hne0]
    · intro h
      refine ⟨?_, ?_, fun r hr => ?_⟩
      · have h0 := h ⟨0, by omega⟩; simpa [s0k, hk] using h0
      · have hk' := h ⟨k, by omega⟩; simpa [s0k, hk] using hk'
      · have hi := h ⟨r.1, by omega⟩
        have hne0 : (⟨r.1, by omega⟩ : Fin (k + 1)) ≠ ⟨0, by omega⟩ := fun h' => hr (congr_arg Fin.val h')
        have hnek : (⟨r.1, by omega⟩ : Fin (k + 1)) ≠ ⟨k, by omega⟩ := fun h' => by
          have := congr_arg Fin.val h'; dsimp at this; have := r.2; omega
        have hs : s0k ⟨r.1, by omega⟩ = ⟨r.1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hnek
        simpa [hs, r.2] using hi
  have hsub_lin : ∀ (c1 c2 : ℂ) (A B : Matrix (Fin (k + 1) → Fin d) (Fin (k + 1) → Fin d) ℂ),
      c1 • A.submatrix (snocEquiv k d) (snocEquiv k d) +
      c2 • B.submatrix (snocEquiv k d) (snocEquiv k d) =
      (c1 • A + c2 • B).submatrix (snocEquiv k d) (snocEquiv k d) := by
    intro c1 c2 A B; ext i j; simp [Matrix.submatrix_apply]
  change symProjNext k d = ((1 / ((k : ℂ) + 1)) : ℂ) • P0 + (((k : ℂ) / ((k : ℂ) + 1)) : ℂ) • (P0 * swap0LastMat k d hk * P0)
  rw [hP0_sub, hS_sub, symProjNext,
    submatrix_mul_equiv_eq (snocEquiv k d),
    submatrix_mul_equiv_eq (snocEquiv k d),
    hsub_lin]
  congr 1
  have hprod :
      (((1 / (Nat.factorial k : ℂ)) : ℂ) • ∑ p : Equiv.Perm (Fin k), permMat (d := d) (extPerm k p)) *
        permMat (d := d) s0k *
      (((1 / (Nat.factorial k : ℂ)) : ℂ) • ∑ q : Equiv.Perm (Fin k), permMat (d := d) (extPerm k q)) =
      ((1 / ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ))) : ℂ) •
        ∑ pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          permMat (d := d) (extPerm k pq.2 * s0k * extPerm k pq.1) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, one_div_mul_one_div]
    congr 1
    rw [Fintype.sum_prod_type, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [permMat_mul, permMat_mul, ← mul_assoc]
  rw [hprod, smul_smul, smul_smul]
  have hfiber_card : ∀ a : Fin k,
      (Finset.univ.filter (fun q : Equiv.Perm (Fin k) => q ⟨0, hk⟩ = a)).card = Nat.factorial (k - 1) := by
    have hconst : ∀ a : Fin k,
        (Finset.univ.filter (fun q : Equiv.Perm (Fin k) => q ⟨0, hk⟩ = a)).card =
        (Finset.univ.filter (fun q : Equiv.Perm (Fin k) => q ⟨0, hk⟩ = ⟨0, hk⟩)).card := by
      intro a
      refine Finset.card_bij (fun q _ => Equiv.swap ⟨0, hk⟩ a * q) ?_ ?_ ?_
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        simp [hq]
      · intro q1 _ q2 _ h; exact mul_left_cancel h
      · intro q hq
        refine ⟨Equiv.swap ⟨0, hk⟩ a * q, ?_, by simp [← mul_assoc]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        simp [hq]
    have hsum_fib : ∑ a : Fin k,
        (Finset.univ.filter (fun q : Equiv.Perm (Fin k) => q ⟨0, hk⟩ = a)).card = Nat.factorial k := by
      rw [← Finset.card_biUnion]
      · have : Finset.univ.biUnion (fun a : Fin k => Finset.univ.filter (fun q : Equiv.Perm (Fin k) => q ⟨0, hk⟩ = a)) = Finset.univ := by
          ext q; simp
        rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      · intro a _ b _ hab
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hqa hqb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hqa hqb
        exact hab (hqa.symm.trans hqb)
    simp_rw [hconst] at hsum_fib
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_fib
    have hfac : Nat.factorial k = k * Nat.factorial (k - 1) := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    rw [hfac] at hsum_fib
    have h0 := Nat.eq_of_mul_eq_mul_left hk hsum_fib
    intro a; rw [hconst a, h0]
  have hsum_ne :
      ∑ pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        permMat (d := d) (extPerm k pq.2 * s0k * extPerm k pq.1) =
      (Nat.factorial (k - 1) : ℂ) •
        ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => σ ⟨k, by omega⟩ ≠ ⟨k, by omega⟩),
          permMat (d := d) σ := by
    rw [Finset.smul_sum]
    have hgroup := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Equiv.Perm (Fin k) × Equiv.Perm (Fin k))))
      (t := Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => σ ⟨k, by omega⟩ ≠ ⟨k, by omega⟩))
      (g := fun pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) => extPerm k pq.2 * s0k * extPerm k pq.1)
      (f := fun pq => permMat (d := d) (extPerm k pq.2 * s0k * extPerm k pq.1))
      (fun pq _ => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply]
        have h1 : extPerm k pq.1 ⟨k, by omega⟩ = ⟨k, by omega⟩ := by simp [extPerm]
        rw [h1]
        have h2 : s0k ⟨k, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
        rw [h2]
        have h3 : (extPerm k pq.2 ⟨0, by omega⟩).1 = (pq.2 ⟨0, hk⟩).1 := by simp [extPerm, hk]
        intro heq
        have hval := congr_arg Fin.val heq
        rw [h3] at hval; dsimp at hval
        have hlt := (pq.2 ⟨0, hk⟩).2
        omega)
    rw [← hgroup]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    have hconst_val :
        ∑ pq ∈ Finset.univ.filter (fun pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
          extPerm k pq.2 * s0k * extPerm k pq.1 = σ),
          permMat (d := d) (extPerm k pq.2 * s0k * extPerm k pq.1) =
        ((Finset.univ.filter (fun pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
          extPerm k pq.2 * s0k * extPerm k pq.1 = σ)).card : ℂ) • permMat (d := d) σ := by
      have : ∑ pq ∈ Finset.univ.filter (fun pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
          extPerm k pq.2 * s0k * extPerm k pq.1 = σ),
          permMat (d := d) (extPerm k pq.2 * s0k * extPerm k pq.1) =
        ∑ _pq ∈ Finset.univ.filter (fun pq : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) =>
          extPerm k pq.2 * s0k * extPerm k pq.1 = σ), permMat (d := d) σ :=
        Finset.sum_congr rfl fun pq hpq => by
          simp only [Finset.mem_filter] at hpq; rw [hpq.2]
      rw [this, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hconst_val]
    congr 1
    norm_cast
    have ha_lt : (σ ⟨k, by omega⟩).1 < k := by
      have := (σ ⟨k, by omega⟩).2
      have hne : (σ ⟨k, by omega⟩).1 ≠ k := fun h => hσ (Fin.ext h)
      omega
    let a : Fin k := ⟨(σ ⟨k, by omega⟩).1, ha_lt⟩
    rw [← hfiber_card a]
    refine Finset.card_bij (fun pq _ => pq.2) ?_ ?_ ?_
    · intro pq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq ⊢
      have hk_eq := Equiv.congr_fun hpq ⟨k, by omega⟩
      simp only [Equiv.Perm.mul_apply, extPerm, Equiv.coe_fn_mk, lt_irrefl, ↓reduceDIte] at hk_eq
      have hs : s0k ⟨k, by omega⟩ = ⟨0, by omega⟩ := Equiv.swap_apply_right _ _
      rw [hs] at hk_eq
      simp only [hk, ↓reduceDIte] at hk_eq
      exact Fin.ext (by simpa [a] using congr_arg Fin.val hk_eq)
    · intro pq1 hpq1 pq2 hpq2 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpq1 hpq2
      have h1 : extPerm k pq1.1 = extPerm k pq2.1 := by
        have := hpq1.trans hpq2.symm
        rw [h2] at this
        exact mul_left_cancel this
      exact Prod.ext (extPerm_injective k h1) h2
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let τ : Equiv.Perm (Fin (k + 1)) := (extPerm k q * s0k)⁻¹ * σ
      have hτk : τ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
        simp only [τ, Equiv.Perm.mul_apply]
        rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]
        simp only [Equiv.Perm.mul_apply, s0k, Equiv.swap_apply_right, extPerm, Equiv.coe_fn_mk,
          hk, ↓reduceDIte, hq]
        exact Fin.ext rfl
      have hτ_lt : ∀ i : Fin k, (τ ⟨i.1, by omega⟩).1 < k := by
        intro i
        have hne : τ ⟨i.1, by omega⟩ ≠ ⟨k, by omega⟩ := by
          intro h
          have hinj := τ.injective (h.trans hτk.symm)
          have := congr_arg Fin.val hinj; dsimp at this; have := i.2; omega
        have := (τ ⟨i.1, by omega⟩).2
        have hne' : (τ ⟨i.1, by omega⟩).1 ≠ k := fun h => hne (Fin.ext h)
        omega
      have hτinv_lt : ∀ i : Fin k, (τ⁻¹ ⟨i.1, by omega⟩).1 < k := by
        intro i
        have hτinvk : τ⁻¹ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hτk.symm
        have hne : τ⁻¹ ⟨i.1, by omega⟩ ≠ ⟨k, by omega⟩ := by
          intro h
          have hinj := τ⁻¹.injective (h.trans hτinvk.symm)
          have := congr_arg Fin.val hinj; dsimp at this; have := i.2; omega
        have := (τ⁻¹ ⟨i.1, by omega⟩).2
        have hne' : (τ⁻¹ ⟨i.1, by omega⟩).1 ≠ k := fun h => hne (Fin.ext h)
        omega
      let p : Equiv.Perm (Fin k) :=
        { toFun := fun i => ⟨(τ ⟨i.1, by omega⟩).1, hτ_lt i⟩
          invFun := fun i => ⟨(τ⁻¹ ⟨i.1, by omega⟩).1, hτinv_lt i⟩
          left_inv := fun i => Fin.ext (by simp)
          right_inv := fun i => Fin.ext (by simp) }
      have hp_eq : extPerm k p = τ := by
        ext i
        by_cases h : i.1 < k
        · simp [extPerm, p, h]
        · have hik : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
          rw [hik]; simp [extPerm, hτk]
      refine ⟨(p, q), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hp_eq]; simp [τ, ← mul_assoc]
  have hsum_eq :
      ∑ p : Equiv.Perm (Fin k), permMat (d := d) (extPerm k p) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => σ ⟨k, by omega⟩ = ⟨k, by omega⟩),
        permMat (d := d) σ := by
    refine Finset.sum_bij (fun p _ => extPerm k p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _; simp [extPerm]
    · intro p1 _ p2 _ h; exact extPerm_injective k h
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      have hσ_lt : ∀ i : Fin k, (σ ⟨i.1, by omega⟩).1 < k := by
        intro i
        have hne : σ ⟨i.1, by omega⟩ ≠ ⟨k, by omega⟩ := by
          intro h; have := congr_arg Fin.val (σ.injective (h.trans hσ.symm)); dsimp at this; have := i.2; omega
        have := (σ ⟨i.1, by omega⟩).2
        have hne' : (σ ⟨i.1, by omega⟩).1 ≠ k := fun h => hne (Fin.ext h)
        omega
      have hσinv_lt : ∀ i : Fin k, (σ⁻¹ ⟨i.1, by omega⟩).1 < k := by
        intro i
        have hσinvk : σ⁻¹ ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
          rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq]; exact hσ.symm
        have hne : σ⁻¹ ⟨i.1, by omega⟩ ≠ ⟨k, by omega⟩ := by
          intro h; have := congr_arg Fin.val (σ⁻¹.injective (h.trans hσinvk.symm)); dsimp at this; have := i.2; omega
        have := (σ⁻¹ ⟨i.1, by omega⟩).2
        have hne' : (σ⁻¹ ⟨i.1, by omega⟩).1 ≠ k := fun h => hne (Fin.ext h)
        omega
      let p : Equiv.Perm (Fin k) :=
        { toFun := fun i => ⟨(σ ⟨i.1, by omega⟩).1, hσ_lt i⟩
          invFun := fun i => ⟨(σ⁻¹ ⟨i.1, by omega⟩).1, hσinv_lt i⟩
          left_inv := fun i => Fin.ext (by simp)
          right_inv := fun i => Fin.ext (by simp) }
      refine ⟨p, Finset.mem_univ _, ?_⟩
      ext i
      by_cases h : i.1 < k
      · simp [extPerm, p, h]
      · have hik : i = ⟨k, by omega⟩ := Fin.ext (by dsimp; have := i.2; omega)
        rw [hik]; simp [extPerm, hσ]
  rw [hsum_ne, hsum_eq, smul_smul]
  have hc1 : (1 / ((k : ℂ) + 1)) * (1 / (Nat.factorial k : ℂ)) = 1 / (Nat.factorial (k + 1) : ℂ) := by
    have hkp1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hfk : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.factorial_succ]; push_cast; field_simp [hkp1, hfk]
  have hc2 : ((k : ℂ) / ((k : ℂ) + 1)) * (1 / ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ))) *
      (Nat.factorial (k - 1) : ℂ) = 1 / (Nat.factorial (k + 1) : ℂ) := by
    have hfac1 : (Nat.factorial k : ℂ) = (k : ℂ) * (Nat.factorial (k - 1) : ℂ) := by
      cases k with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hfac2 : (Nat.factorial (k + 1) : ℂ) = ((k : ℂ) + 1) * (Nat.factorial k : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hkp1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hfm : (Nat.factorial (k - 1) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    rw [hfac2, hfac1]
    field_simp [hkp1, hk0, hfm]
  rw [hc1, hc2, ← smul_add]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Equiv.Perm (Fin (k + 1)))))
    (p := fun σ : Equiv.Perm (Fin (k + 1)) => σ ⟨k, by omega⟩ = ⟨k, by omega⟩)
    (f := fun σ => permMat (d := d) σ)
  rw [hsplit]
  rfl

/-- Multiplicativity of `bipartiteChoi`. -/
lemma bipartiteChoi_mul {α₁ β₁ α₂ β₂ : Type*}
    [Fintype α₁] [Fintype β₁] [Fintype α₂] [Fintype β₂]
    (A1 A2 : Matrix (α₁ × β₁) (α₁ × β₁) ℂ) (B1 B2 : Matrix (α₂ × β₂) (α₂ × β₂) ℂ) :
    bipartiteChoi (A1 * A2) (B1 * B2) = bipartiteChoi A1 B1 * bipartiteChoi A2 B2 := by
  ext ⟨⟨a1, a2⟩, ⟨i1, i2⟩⟩ ⟨⟨b1, b2⟩, ⟨j1, j2⟩⟩
  simp only [bipartiteChoi, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun c1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c2 _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => by ring

/-- `bipartiteChoi P0 P0` under `eK` is `symProj k d`. -/
lemma bipartiteChoi_P0_P0 (k d : ℕ) :
    let P0 := kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)
    (bipartiteChoi P0 P0).submatrix (eK k d).symm (eK k d).symm = symProj k d := by
  intro P0
  ext x y
  simp only [bipartiteChoi, P0, kronMat, symProjSingle, symProj, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  have halg : ∀ (c : ℂ) (f g : Equiv.Perm (Fin k) → ℂ) (a b : ℂ),
      ((c * ∑ p, f p) * a) * ((c * ∑ q, g q) * b) =
      (c * c) * ∑ p, ∑ q, f p * g q * a * b := by
    intro c f g a b
    rw [show ((c * ∑ p, f p) * a) * ((c * ∑ q, g q) * b) =
      (c * c) * (((∑ p, f p) * (∑ q, g q)) * (a * b)) by ring]
    congr 1
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => by ring
  refine Eq.trans (halg _ _ _ _ _) ?_
  rw [one_div_mul_one_div]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin k))) _ _ fun q => ?_
  simp only [wbOp, Matrix.of_apply, Equiv.inv_apply]
  have hiff :
      ((∀ i : Fin k, ((eK k d).symm x).1.1 i = ((eK k d).symm y).1.1 (p i)) ∧
       (∀ i : Fin k, ((eK k d).symm x).1.2 i = ((eK k d).symm y).1.2 (q i)) ∧
       ((eK k d).symm x).2.1 = ((eK k d).symm y).2.1 ∧
       ((eK k d).symm x).2.2 = ((eK k d).symm y).2.2) ↔
      (∀ m : Fin (2 * k + 2),
        ((if symDual k m then y m else x m) =
         (if symDual k (embedH k p q⁻¹ m) then x (embedH k p q⁻¹ m) else y (embedH k p q⁻¹ m)))) := by
    constructor
    · rintro ⟨hp, hq, hi0, hi1⟩ m
      rw [symDual_embedH]
      by_cases h1 : m.1 < k
      · have hdm : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
        rw [hdm]; simp only [Bool.false_eq_true, ↓reduceIte]
        have := hp ⟨m.1, h1⟩
        simpa [eK, embedH, h1] using this
      · by_cases h2 : m.1 < 2 * k
        · have hdm : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
          rw [hdm]; simp only [↓reduceIte]
          have hq' := hq (q⁻¹ ⟨m.1 - k, by omega⟩)
          simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hq'
          have hm_eq : (⟨k + (m.1 - k), by omega⟩ : Fin (2 * k + 2)) = m := Fin.ext (by dsimp; omega)
          have hq'' : y ⟨k + (m.1 - k), by omega⟩ = x ⟨k + (q.symm ⟨m.1 - k, by omega⟩).1, by omega⟩ := by
            simpa [eK, embedH, h1, h2] using hq'.symm
          rw [hm_eq] at hq''
          simpa [eK, embedH, h1, h2, Equiv.Perm.inv_def] using hq''
        · have hdm : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
          rw [hdm]; simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases h3 : m.1 = 2 * k
          · have hm : m = ⟨2 * k, by omega⟩ := Fin.ext h3
            rw [hm]
            have h1' : ¬ (2 * k < k) := by omega
            have h2' : ¬ (2 * k < 2 * k) := by omega
            simpa [eK, embedH, h1', h2'] using hi0
          · have hm : m = ⟨2 * k + 1, by omega⟩ := Fin.ext (by dsimp; have := m.2; omega)
            rw [hm]
            have h1' : ¬ (2 * k + 1 < k) := by omega
            have h2' : ¬ (2 * k + 1 < 2 * k) := by omega
            simpa [eK, embedH, h1', h2'] using hi1
    · intro h
      refine ⟨fun i => ?_, fun i => ?_, ?_, ?_⟩
      · have hm := h ⟨i.1, by omega⟩
        rw [symDual_embedH] at hm
        have hdm : symDual k ⟨i.1, by omega⟩ = false := by
          simp only [symDual, decide_eq_false_iff_not]; have := i.2; omega
        rw [hdm] at hm; simpa [eK, embedH, i.2] using hm
      · have hm := h ⟨k + (q i).1, by omega⟩
        rw [symDual_embedH] at hm
        have hdm : symDual k ⟨k + (q i).1, by omega⟩ = true := by
          simp only [symDual, decide_eq_true_eq]; have := (q i).2; omega
        rw [hdm] at hm
        have h1 : ¬ k + (q i).1 < k := by omega
        have h2 : k + (q i).1 < 2 * k := by omega
        have hsub : k + (q i).1 - k = (q i).1 := by omega
        simpa [eK, embedH, h1, h2, hsub] using hm.symm
      · have hm := h ⟨2 * k, by omega⟩
        rw [symDual_embedH] at hm
        have hdm : symDual k ⟨2 * k, by omega⟩ = false := by
          simp only [symDual, decide_eq_false_iff_not]; omega
        have h1' : ¬ (2 * k < k) := by omega
        have h2' : ¬ (2 * k < 2 * k) := by omega
        rw [hdm] at hm; simpa [eK, embedH, h1', h2'] using hm
      · have hm := h ⟨2 * k + 1, by omega⟩
        rw [symDual_embedH] at hm
        have hdm : symDual k ⟨2 * k + 1, by omega⟩ = false := by
          simp only [symDual, decide_eq_false_iff_not]; omega
        have h1' : ¬ (2 * k + 1 < k) := by omega
        have h2' : ¬ (2 * k + 1 < 2 * k) := by omega
        rw [hdm] at hm; simpa [eK, embedH, h1', h2'] using hm
  by_cases ha : ∀ i : Fin k, ((eK k d).symm x).1.1 i = ((eK k d).symm y).1.1 (p i)
  · by_cases hb : ∀ i : Fin k, ((eK k d).symm x).1.2 i = ((eK k d).symm y).1.2 (q i)
    · by_cases hc : ((eK k d).symm x).2.1 = ((eK k d).symm y).2.1
      · by_cases hd' : ((eK k d).symm x).2.2 = ((eK k d).symm y).2.2
        · rw [if_pos ha, if_pos hb, if_pos hc, if_pos hd', if_pos (hiff.mp ⟨ha, hb, hc, hd'⟩)]; ring
        · rw [if_pos ha, if_pos hb, if_pos hc, if_neg hd', if_neg (fun h => hd' (hiff.mpr h).2.2.2)]; ring
      · rw [if_pos ha, if_pos hb, if_neg hc, if_neg (fun h => hc (hiff.mpr h).2.2.1)]; ring
    · rw [if_pos ha, if_neg hb, if_neg (fun h => hb (hiff.mpr h).2.1)]; ring
  · rw [if_neg ha, if_neg (fun h => ha (hiff.mpr h).1)]; ring

/-- Entrywise identification of `eContraCore` matrix entries. -/
lemma eContraCore_apply (k d : ℕ) (hk : 0 < k) (a b : (Fin k → Fin d) × Fin d) :
    eContraCore k d hk a b =
      if a.1 ⟨0, hk⟩ = a.2 ∧ b.1 ⟨0, hk⟩ = b.2 ∧ (∀ r : Fin k, r.1 ≠ 0 → a.1 r = b.1 r)
      then 1 else 0 := by
  simp only [eContraCore, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  let w0 : Fin (k - 1) → Fin d := fun j => a.1 ⟨j.1 + 1, by omega⟩
  rw [Finset.sum_eq_single w0]
  · have ha : ∀ j : Fin (k - 1), a.1 ⟨j.1 + 1, by omega⟩ = w0 j := fun _ => rfl
    have hiff : (b.1 ⟨0, hk⟩ = b.2 ∧ ∀ j : Fin (k - 1), b.1 ⟨j.1 + 1, by omega⟩ = w0 j) ↔
        (b.1 ⟨0, hk⟩ = b.2 ∧ ∀ r : Fin k, r.1 ≠ 0 → a.1 r = b.1 r) := by
      constructor
      · rintro ⟨hb0, hbr⟩
        refine ⟨hb0, fun r hr => ?_⟩
        have := hbr ⟨r.1 - 1, by omega⟩
        have hr_eq : (⟨r.1 - 1 + 1, by omega⟩ : Fin k) = r := Fin.ext (by dsimp; omega)
        simpa [w0, hr_eq] using this.symm
      · rintro ⟨hb0, hbr⟩
        refine ⟨hb0, fun j => (hbr ⟨j.1 + 1, by omega⟩ (by dsimp; omega)).symm⟩
    by_cases h1 : a.1 ⟨0, hk⟩ = a.2
    · by_cases h2 : b.1 ⟨0, hk⟩ = b.2 ∧ ∀ r : Fin k, r.1 ≠ 0 → a.1 r = b.1 r
      · rw [if_pos ⟨h1, ha⟩, if_pos (hiff.mpr h2), if_pos ⟨h1, h2⟩]; simp
      · rw [if_pos ⟨h1, ha⟩, if_neg (fun h => h2 (hiff.mp h)), if_neg (fun h => h2 h.2)]; simp
    · simp only [h1, false_and, ↓reduceIte, star_zero, zero_mul]
  · intro w _ hne
    have hnot : ¬ ∀ j : Fin (k - 1), a.1 ⟨j.1 + 1, by omega⟩ = w j := by
      intro h; apply hne; funext j; exact (h j).symm
    simp [hnot]
  · intro h; exact absurd (Finset.mem_univ w0) h

/-- Exact 4-term `symOp` expansion of `bipartiteChoi (symJL k d l1) (symJM k d hk m1)`. -/
lemma bipartiteChoi_symJL_symJM_eq (k d : ℕ) (hk : 0 < k) (l1 m1 : ℚ) :
    let cL0 : ℚ := ((k : ℚ) + l1) / ((k : ℚ) + 1)
    let cL1 : ℚ := (l1 - 1) / ((k : ℚ) + 1)
    let cM0 : ℚ := m1
    let cM1 : ℚ := (1 - m1) / ((d + k - 1 : ℕ) : ℚ)
    let πS : Equiv.Perm (Fin (2 * k + 2)) := Equiv.swap ⟨0, by omega⟩ ⟨2 * k, by omega⟩
    let πE : Equiv.Perm (Fin (2 * k + 2)) := Equiv.swap ⟨k, by omega⟩ ⟨2 * k + 1, by omega⟩
    (bipartiteChoi (symJL k d l1) (symJM k d hk m1)).submatrix
      (eKFin k d).symm (eKFin k d).symm =
    ((cL0 * cM0 : ℚ) : ℂ) • symOp k d 1 1 +
    ((cL1 * cM0 : ℚ) : ℂ) • symOp k d k πS +
    ((cL0 * cM1 : ℚ) : ℂ) • symOp k d k πE +
    ((cL1 * cM1 : ℚ) : ℂ) • symOp k d ((k : ℚ) ^ 2) (πS * πE) := by
  intro cL0 cL1 cM0 cM1 πS πE
  let P0 := kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)
  let S0 := swap0LastMat k d hk
  let E0 := eContraCore k d hk
  have hdm0 : symDual k ⟨0, by omega⟩ = false := by
    simp only [symDual, decide_eq_false_iff_not]; omega
  have hdm_k : symDual k ⟨k, by omega⟩ = true := by
    simp only [symDual, decide_eq_true_eq]; omega
  have hdm_2k : symDual k ⟨2 * k, by omega⟩ = false := by
    simp only [symDual, decide_eq_false_iff_not]; omega
  have hdm_2k1 : symDual k ⟨2 * k + 1, by omega⟩ = false := by
    simp only [symDual, decide_eq_false_iff_not]; omega
  have hJL_eq : symJL k d l1 =
      (((cL0 : ℚ) : ℂ) • P0 + ((cL1 : ℚ) : ℂ) • ((k : ℂ) • (P0 * S0 * P0))).submatrix
        (Prod.map (finPowEquiv k d) id) (Prod.map (finPowEquiv k d) id) := by
    simp only [symJL]
    congr 1
    rw [symProjNext_eq_kron_add_swap k d hk]
    have hkp1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hcL0 : ((cL0 : ℚ) : ℂ) = ((l1 : ℚ) : ℂ) * (1 / ((k : ℂ) + 1)) + (1 - 1 / ((k : ℂ) + 1)) := by
      simp only [cL0]; push_cast; field_simp [hkp1]; ring
    have hcL1 : ((cL1 : ℚ) : ℂ) * (k : ℂ) = ((l1 : ℚ) : ℂ) * ((k : ℂ) / ((k : ℂ) + 1)) - ((k : ℂ) / ((k : ℂ) + 1)) := by
      simp only [cL1]; push_cast; field_simp [hkp1]
    ext a b
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, P0, S0]
    rw [hcL0, ← mul_assoc ((cL1 : ℚ) : ℂ), hcL1]; ring
  have hJM_eq : symJM k d hk m1 =
      (((cM0 : ℚ) : ℂ) • P0 + ((cM1 : ℚ) : ℂ) • ((k : ℂ) • (P0 * E0 * P0))).submatrix
        (Prod.map (finPowEquiv k d) id) (Prod.map (finPowEquiv k d) id) := rfl
  have hsub_fin : ∀ (A B : Matrix ((Fin k → Fin d) × Fin d) ((Fin k → Fin d) × Fin d) ℂ),
      (bipartiteChoi (A.submatrix (Prod.map (finPowEquiv k d) id) (Prod.map (finPowEquiv k d) id))
                     (B.submatrix (Prod.map (finPowEquiv k d) id) (Prod.map (finPowEquiv k d) id))).submatrix
        (eKFin k d).symm (eKFin k d).symm =
      (bipartiteChoi A B).submatrix (eK k d).symm (eK k d).symm := by
    intro A B; ext x y
    simp only [bipartiteChoi, eKFin, Matrix.submatrix_apply, Matrix.of_apply]
    rcases hx : (eK k d).symm x with ⟨⟨a1, a2⟩, ⟨i1, i2⟩⟩
    rcases hy : (eK k d).symm y with ⟨⟨b1, b2⟩, ⟨j1, j2⟩⟩
    simp [hx, hy]
  rw [hJL_eq, hJM_eq, hsub_fin]
  have hexp :
      bipartiteChoi (((cL0 : ℚ) : ℂ) • P0 + ((cL1 : ℚ) : ℂ) • ((k : ℂ) • (P0 * S0 * P0)))
                    (((cM0 : ℚ) : ℂ) • P0 + ((cM1 : ℚ) : ℂ) • ((k : ℂ) • (P0 * E0 * P0))) =
      ((cL0 * cM0 : ℚ) : ℂ) • bipartiteChoi P0 P0 +
      ((cL1 * cM0 : ℚ) : ℂ) • ((k : ℂ) • bipartiteChoi (P0 * S0 * P0) P0) +
      ((cL0 * cM1 : ℚ) : ℂ) • ((k : ℂ) • bipartiteChoi P0 (P0 * E0 * P0)) +
      ((cL1 * cM1 : ℚ) : ℂ) • (((k : ℂ) ^ 2) • bipartiteChoi (P0 * S0 * P0) (P0 * E0 * P0)) := by
    ext ⟨⟨a1, a2⟩, ⟨i1, i2⟩⟩ ⟨⟨b1, b2⟩, ⟨j1, j2⟩⟩
    simp only [bipartiteChoi, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hsub_lin4 :
      ∀ (a1 a2 a3 a4 s2 s3 s4 : ℂ)
        (M1 M2 M3 M4 : Matrix (((Fin k → Fin d) × (Fin k → Fin d)) × (Fin d × Fin d))
                              (((Fin k → Fin d) × (Fin k → Fin d)) × (Fin d × Fin d)) ℂ),
        (a1 • M1 + a2 • (s2 • M2) + a3 • (s3 • M3) + a4 • (s4 • M4)).submatrix (eK k d).symm (eK k d).symm =
        a1 • M1.submatrix (eK k d).symm (eK k d).symm +
        a2 • (s2 • M2.submatrix (eK k d).symm (eK k d).symm) +
        a3 • (s3 • M3.submatrix (eK k d).symm (eK k d).symm) +
        a4 • (s4 • M4.submatrix (eK k d).symm (eK k d).symm) := by
    intros; ext i j; simp [Matrix.submatrix_apply]
  rw [hexp, hsub_lin4]
  have hP0_sq : P0 * P0 = P0 := by
    simp only [P0, kronMat_mul, symProjSingle_sq, Matrix.one_mul]
  have hP0_eq : (bipartiteChoi P0 P0).submatrix (eK k d).symm (eK k d).symm = symProj k d :=
    bipartiteChoi_P0_P0 k d
  have hcore : ∀ (A B : Matrix ((Fin k → Fin d) × Fin d) ((Fin k → Fin d) × Fin d) ℂ),
      (bipartiteChoi (P0 * A * P0) (P0 * B * P0)).submatrix (eK k d).symm (eK k d).symm =
      symProj k d * ((bipartiteChoi A B).submatrix (eK k d).symm (eK k d).symm) * symProj k d := by
    intro A B
    rw [bipartiteChoi_mul, bipartiteChoi_mul,
      ← submatrix_mul_equiv_eq (eK k d).symm,
      ← submatrix_mul_equiv_eq (eK k d).symm, hP0_eq]
  have hT_I : (bipartiteChoi P0 P0).submatrix (eK k d).symm (eK k d).symm = symOp k d 1 1 := by
    rw [hP0_eq, symOp, show ((1 : ℚ) : ℂ) = 1 by norm_num, one_smul]
    have h1 : wbOp (d := d) (symDual k) 1 = 1 := by
      ext x y; simp only [wbOp, Matrix.of_apply, Matrix.one_apply]
      have hiff : (∀ m : Fin (2 * k + 2),
          (if symDual k m then y m else x m) =
          (if symDual k ((1 : Equiv.Perm (Fin (2 * k + 2))) m) then x ((1 : Equiv.Perm (Fin (2 * k + 2))) m) else y ((1 : Equiv.Perm (Fin (2 * k + 2))) m))) ↔ x = y := by
        constructor
        · intro h; funext m; have hm := h m; simp only [Equiv.Perm.one_apply] at hm; cases hdm : symDual k m <;> simp [hdm] at hm <;> [exact hm; exact hm.symm]
        · rintro rfl m; simp only [Equiv.Perm.one_apply]; by_cases hdm : symDual k m = true <;> simp [hdm]
      by_cases h : x = y
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (fun hm => h (hiff.mp hm))]
    rw [h1, Matrix.mul_one, symProj_sq]
  have hS_wb : (bipartiteChoi S0 1).submatrix (eK k d).symm (eK k d).symm = wbOp (symDual k) πS := by
    ext x y
    simp only [bipartiteChoi, S0, swap0LastMat, wbOp, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    have hiff :
        ((((eK k d).symm x).1.1 ⟨0, hk⟩ = ((eK k d).symm y).2.1 ∧
          ((eK k d).symm x).2.1 = ((eK k d).symm y).1.1 ⟨0, hk⟩ ∧
          ∀ r : Fin k, r.1 ≠ 0 → ((eK k d).symm x).1.1 r = ((eK k d).symm y).1.1 r) ∧
         (((eK k d).symm x).1.2 = ((eK k d).symm y).1.2 ∧ ((eK k d).symm x).2.2 = ((eK k d).symm y).2.2)) ↔
        (∀ m : Fin (2 * k + 2),
          (if symDual k m then y m else x m) = (if symDual k (πS m) then x (πS m) else y (πS m))) := by
      constructor
      · rintro ⟨⟨h0, h2k, hrest⟩, ⟨ha1, hi1⟩⟩ m
        by_cases hm0 : m = ⟨0, by omega⟩
        · rw [hm0]; simp only [πS, Equiv.swap_apply_left, hdm0, hdm_2k, Bool.false_eq_true, ↓reduceIte]; simpa [eK] using h0
        · by_cases hm2k : m = ⟨2 * k, by omega⟩
          · rw [hm2k]; simp only [πS, Equiv.swap_apply_right, hdm0, hdm_2k, Bool.false_eq_true, ↓reduceIte]; simpa [eK] using h2k
          · have hfix : πS m = m := Equiv.swap_apply_of_ne_of_ne hm0 hm2k
            rw [hfix]
            by_cases h1 : m.1 < k
            · have hdm : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
              rw [hdm]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hrest ⟨m.1, h1⟩ (fun h => hm0 (Fin.ext h))
            · by_cases h2 : m.1 < 2 * k
              · have hdm : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
                rw [hdm]; simp only [↓reduceIte]
                have := congr_fun ha1 ⟨m.1 - k, by omega⟩
                have hmk : k + (m.1 - k) = m.1 := by omega
                simpa [eK, hmk] using this.symm
              · have hdm : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
                rw [hdm]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hm : m = ⟨2 * k + 1, by omega⟩ := Fin.ext (by
                  have := m.2; have hne : m.1 ≠ 2 * k := fun h => hm2k (Fin.ext h); dsimp; omega)
                rw [hm]; simpa [eK] using hi1
      · intro h
        refine ⟨⟨?_, ?_, fun r hr => ?_⟩, ⟨funext fun r => ?_, ?_⟩⟩
        · have := h ⟨0, by omega⟩
          simp only [πS, Equiv.swap_apply_left, hdm0, hdm_2k, Bool.false_eq_true, ↓reduceIte] at this
          simpa [eK] using this
        · have := h ⟨2 * k, by omega⟩
          simp only [πS, Equiv.swap_apply_right, hdm0, hdm_2k, Bool.false_eq_true, ↓reduceIte] at this
          simpa [eK] using this
        · have hm := h ⟨r.1, by omega⟩
          have hne0 : (⟨r.1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨0, by omega⟩ := fun h' => hr (congr_arg Fin.val h')
          have hne2k : (⟨r.1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨2 * k, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; have := r.2; omega
          have hfix : πS ⟨r.1, by omega⟩ = ⟨r.1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne2k
          have hdm : symDual k ⟨r.1, by omega⟩ = false := by
            simp only [symDual, decide_eq_false_iff_not]; have := r.2; omega
          rw [hfix, hdm] at hm; simpa [eK] using hm
        · have hm := h ⟨k + r.1, by omega⟩
          have hne0 : (⟨k + r.1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨0, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; omega
          have hne2k : (⟨k + r.1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨2 * k, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; have := r.2; omega
          have hfix : πS ⟨k + r.1, by omega⟩ = ⟨k + r.1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne2k
          have hdm : symDual k ⟨k + r.1, by omega⟩ = true := by
            simp only [symDual, decide_eq_true_eq]; have := r.2; omega
          rw [hfix, hdm] at hm; simpa [eK] using hm.symm
        · have hm := h ⟨2 * k + 1, by omega⟩
          have hne0 : (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨0, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; omega
          have hne2k : (⟨2 * k + 1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨2 * k, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; omega
          have hfix : πS ⟨2 * k + 1, by omega⟩ = ⟨2 * k + 1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne2k
          rw [hfix, hdm_2k1] at hm; simpa [eK] using hm
    by_cases h1 : ((eK k d).symm x).1.1 ⟨0, hk⟩ = ((eK k d).symm y).2.1 ∧
        ((eK k d).symm x).2.1 = ((eK k d).symm y).1.1 ⟨0, hk⟩ ∧
        ∀ r : Fin k, r.1 ≠ 0 → ((eK k d).symm x).1.1 r = ((eK k d).symm y).1.1 r
    · by_cases h2 : ((eK k d).symm x).1.2 = ((eK k d).symm y).1.2 ∧ ((eK k d).symm x).2.2 = ((eK k d).symm y).2.2
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩), mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1), zero_mul]
  have hE_wb : (bipartiteChoi 1 E0).submatrix (eK k d).symm (eK k d).symm = wbOp (symDual k) πE := by
    ext x y
    simp only [bipartiteChoi, E0, eContraCore_apply, wbOp, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq]
    have hiff :
        ((((eK k d).symm x).1.1 = ((eK k d).symm y).1.1 ∧ ((eK k d).symm x).2.1 = ((eK k d).symm y).2.1) ∧
         (((eK k d).symm x).1.2 ⟨0, hk⟩ = ((eK k d).symm x).2.2 ∧
          ((eK k d).symm y).1.2 ⟨0, hk⟩ = ((eK k d).symm y).2.2 ∧
          ∀ r : Fin k, r.1 ≠ 0 → ((eK k d).symm x).1.2 r = ((eK k d).symm y).1.2 r)) ↔
        (∀ m : Fin (2 * k + 2),
          (if symDual k m then y m else x m) = (if symDual k (πE m) then x (πE m) else y (πE m))) := by
      constructor
      · rintro ⟨⟨ha0, hi0⟩, ⟨hx0, hy0, hrest⟩⟩ m
        by_cases hmk : m = ⟨k, by omega⟩
        · rw [hmk]
          simp only [πE, Equiv.swap_apply_left, hdm_k, hdm_2k1, Bool.false_eq_true, ↓reduceIte]
          simpa [eK] using hy0
        · by_cases hm2k1 : m = ⟨2 * k + 1, by omega⟩
          · rw [hm2k1]
            simp only [πE, Equiv.swap_apply_right, hdm_k, hdm_2k1, Bool.false_eq_true, ↓reduceIte]
            simpa [eK] using hx0.symm
          · have hfix : πE m = m := Equiv.swap_apply_of_ne_of_ne hmk hm2k1
            rw [hfix]
            by_cases h1 : m.1 < k
            · have hdm : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
              rw [hdm]; simp only [Bool.false_eq_true, ↓reduceIte]; exact congr_fun ha0 ⟨m.1, h1⟩
            · by_cases h2 : m.1 < 2 * k
              · have hdm : symDual k m = true := by simp only [symDual, decide_eq_true_eq]; omega
                rw [hdm]; simp only [↓reduceIte]
                have hne : m.1 - k ≠ 0 := fun h => hmk (Fin.ext (by dsimp; omega))
                have := hrest ⟨m.1 - k, by omega⟩ hne
                have hmk' : k + (m.1 - k) = m.1 := by omega
                simpa [eK, hmk'] using this.symm
              · have hdm : symDual k m = false := by simp only [symDual, decide_eq_false_iff_not]; omega
                rw [hdm]; simp only [Bool.false_eq_true, ↓reduceIte]
                have hm : m = ⟨2 * k, by omega⟩ := Fin.ext (by
                  have := m.2; have hne : m.1 ≠ 2 * k + 1 := fun h => hm2k1 (Fin.ext h); dsimp; omega)
                rw [hm]; simpa [eK] using hi0
      · intro h
        refine ⟨⟨funext fun r => ?_, ?_⟩, ⟨?_, ?_, fun r hr => ?_⟩⟩
        · have hm := h ⟨r.1, by omega⟩
          have hne1 : (⟨r.1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨k, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; have := r.2; omega
          have hne2 : (⟨r.1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨2 * k + 1, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; have := r.2; omega
          have hfix : πE ⟨r.1, by omega⟩ = ⟨r.1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
          have hdm : symDual k ⟨r.1, by omega⟩ = false := by
            simp only [symDual, decide_eq_false_iff_not]; have := r.2; omega
          rw [hfix, hdm] at hm; simpa [eK] using hm
        · have hm := h ⟨2 * k, by omega⟩
          have hne1 : (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨k, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; omega
          have hne2 : (⟨2 * k, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨2 * k + 1, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; omega
          have hfix : πE ⟨2 * k, by omega⟩ = ⟨2 * k, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
          rw [hfix, hdm_2k] at hm; simpa [eK] using hm
        · have hm := h ⟨2 * k + 1, by omega⟩
          simp only [πE, Equiv.swap_apply_right, hdm_k, hdm_2k1, Bool.false_eq_true, ↓reduceIte] at hm
          simpa [eK] using hm.symm
        · have hm := h ⟨k, by omega⟩
          simp only [πE, Equiv.swap_apply_left, hdm_k, hdm_2k1, Bool.false_eq_true, ↓reduceIte] at hm
          simpa [eK] using hm
        · have hm := h ⟨k + r.1, by omega⟩
          have hne1 : (⟨k + r.1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨k, by omega⟩ := fun h' => hr (by
            have := congr_arg Fin.val h'; dsimp at this; omega)
          have hne2 : (⟨k + r.1, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨2 * k + 1, by omega⟩ := fun h' => by
            have := congr_arg Fin.val h'; dsimp at this; have := r.2; omega
          have hfix : πE ⟨k + r.1, by omega⟩ = ⟨k + r.1, by omega⟩ := Equiv.swap_apply_of_ne_of_ne hne1 hne2
          have hdm : symDual k ⟨k + r.1, by omega⟩ = true := by
            simp only [symDual, decide_eq_true_eq]; have := r.2; omega
          rw [hfix, hdm] at hm; simpa [eK] using hm.symm
    by_cases h1 : ((eK k d).symm x).1.1 = ((eK k d).symm y).1.1 ∧ ((eK k d).symm x).2.1 = ((eK k d).symm y).2.1
    · by_cases h2 : ((eK k d).symm x).1.2 ⟨0, hk⟩ = ((eK k d).symm x).2.2 ∧
          ((eK k d).symm y).1.2 ⟨0, hk⟩ = ((eK k d).symm y).2.2 ∧
          ∀ r : Fin k, r.1 ≠ 0 → ((eK k d).symm x).1.2 r = ((eK k d).symm y).1.2 r
      · rw [if_pos h1, if_pos h2, if_pos (hiff.mp ⟨h1, h2⟩), mul_one]
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 (hiff.mpr h).2), mul_zero]
    · rw [if_neg h1, if_neg (fun h => h1 (hiff.mpr h).1), zero_mul]
  have hSE_wb : (bipartiteChoi S0 E0).submatrix (eK k d).symm (eK k d).symm = wbOp (symDual k) (πS * πE) := by
    have hmul : bipartiteChoi S0 E0 = bipartiteChoi S0 1 * bipartiteChoi 1 E0 := by
      rw [← bipartiteChoi_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hmul, ← submatrix_mul_equiv_eq (eK k d).symm, hS_wb, hE_wb]
    have h0_ne_2k : (⟨0, by omega⟩ : Fin (2 * k + 2)) ≠ ⟨2 * k, by omega⟩ := fun h => by
      have := congr_arg Fin.val h; dsimp at this; omega
    have hfixE0 : πE ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hfixE2k : πE ⟨2 * k, by omega⟩ = ⟨2 * k, by omega⟩ := by
      apply Equiv.swap_apply_of_ne_of_ne
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
      · intro h; have := congr_arg Fin.val h; dsimp at this; omega
    have hSE0 : (πS * πE) ⟨0, by omega⟩ = ⟨2 * k, by omega⟩ := by
      simp only [Equiv.Perm.mul_apply, hfixE0, πS, Equiv.swap_apply_left]
    have hSE2k : (πS * πE) ⟨2 * k, by omega⟩ = ⟨0, by omega⟩ := by
      simp only [Equiv.Perm.mul_apply, hfixE2k, πS, Equiv.swap_apply_right]
    ext x y
    simp only [wbOp, Matrix.mul_apply, Matrix.of_apply]
    let z0 : Fin (2 * k + 2) → Fin d := fun m =>
      if m = ⟨0, by omega⟩ then x ⟨2 * k, by omega⟩
      else if m = ⟨2 * k, by omega⟩ then x ⟨0, by omega⟩
      else x m
    have hz0_0 : z0 ⟨0, by omega⟩ = x ⟨2 * k, by omega⟩ := by dsimp only [z0]; rw [if_pos rfl]
    have hz0_2k : z0 ⟨2 * k, by omega⟩ = x ⟨0, by omega⟩ := by
      dsimp only [z0]; rw [if_neg h0_ne_2k.symm, if_pos rfl]
    have hz0_other : ∀ m : Fin (2 * k + 2), m ≠ ⟨0, by omega⟩ → m ≠ ⟨2 * k, by omega⟩ → z0 m = x m := by
      intro m hm0 hm2k; dsimp only [z0]; rw [if_neg hm0, if_neg hm2k]
    rw [Finset.sum_eq_single z0]
    · have hz0_S : ∀ m : Fin (2 * k + 2),
          (if symDual k m then z0 m else x m) = (if symDual k (πS m) then x (πS m) else z0 (πS m)) := by
        intro m
        by_cases hm0 : m = ⟨0, by omega⟩
        · rw [hm0]; simp only [πS, Equiv.swap_apply_left, hdm0, hdm_2k, Bool.false_eq_true, ↓reduceIte, hz0_2k]
        · by_cases hm2k : m = ⟨2 * k, by omega⟩
          · rw [hm2k]; simp only [πS, Equiv.swap_apply_right, hdm0, hdm_2k, Bool.false_eq_true, ↓reduceIte, hz0_0]
          · have hfix : πS m = m := Equiv.swap_apply_of_ne_of_ne hm0 hm2k
            rw [hfix, hz0_other m hm0 hm2k]
      simp only [hz0_S, implies_true, ↓reduceIte, one_mul]
      congr 1; apply propext
      constructor
      · intro h m
        by_cases hm0 : m = ⟨0, by omega⟩
        · rw [hm0, hSE0, hdm0, hdm_2k]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hm := h ⟨2 * k, by omega⟩
          rw [hfixE2k, hdm_2k] at hm; simp only [Bool.false_eq_true, ↓reduceIte, hz0_2k] at hm
          exact hm
        · by_cases hm2k : m = ⟨2 * k, by omega⟩
          · rw [hm2k, hSE2k, hdm0, hdm_2k]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hm := h ⟨0, by omega⟩
            rw [hfixE0, hdm0] at hm; simp only [Bool.false_eq_true, ↓reduceIte, hz0_0] at hm
            exact hm
          · have hne0 : πE m ≠ ⟨0, by omega⟩ := fun heq => hm0 (πE.injective (heq.trans hfixE0.symm))
            have hne2k : πE m ≠ ⟨2 * k, by omega⟩ := fun heq => hm2k (πE.injective (heq.trans hfixE2k.symm))
            have hSfix : πS (πE m) = πE m := Equiv.swap_apply_of_ne_of_ne hne0 hne2k
            have hmul_m : (πS * πE) m = πE m := by simp only [Equiv.Perm.mul_apply, hSfix]
            rw [hmul_m]
            have hz_m : z0 m = x m := hz0_other m hm0 hm2k
            have hz_Em : z0 (πE m) = x (πE m) := hz0_other (πE m) hne0 hne2k
            have hm := h m
            cases hd1 : symDual k m <;> cases hd2 : symDual k (πE m) <;>
              simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, hz_m, hz_Em] at hm ⊢ <;> exact hm
      · intro h m
        by_cases hm0 : m = ⟨0, by omega⟩
        · rw [hm0, hfixE0, hdm0]; simp only [Bool.false_eq_true, ↓reduceIte, hz0_0]
          have h2k := h ⟨2 * k, by omega⟩
          rw [hSE2k, hdm_2k, hdm0] at h2k; simp only [Bool.false_eq_true, ↓reduceIte] at h2k
          exact h2k
        · by_cases hm2k : m = ⟨2 * k, by omega⟩
          · rw [hm2k, hfixE2k, hdm_2k]; simp only [Bool.false_eq_true, ↓reduceIte, hz0_2k]
            have h0 := h ⟨0, by omega⟩
            rw [hSE0, hdm0, hdm_2k] at h0; simp only [Bool.false_eq_true, ↓reduceIte] at h0
            exact h0
          · have hne0 : πE m ≠ ⟨0, by omega⟩ := fun heq => hm0 (πE.injective (heq.trans hfixE0.symm))
            have hne2k : πE m ≠ ⟨2 * k, by omega⟩ := fun heq => hm2k (πE.injective (heq.trans hfixE2k.symm))
            have hSfix : πS (πE m) = πE m := Equiv.swap_apply_of_ne_of_ne hne0 hne2k
            have hmul_m : (πS * πE) m = πE m := by simp only [Equiv.Perm.mul_apply, hSfix]
            have hz_m : z0 m = x m := hz0_other m hm0 hm2k
            have hz_Em : z0 (πE m) = x (πE m) := hz0_other (πE m) hne0 hne2k
            have hm := h m; rw [hmul_m] at hm
            cases hd1 : symDual k m <;> cases hd2 : symDual k (πE m) <;>
              simp only [hd1, hd2, Bool.false_eq_true, ↓reduceIte, hz_m, hz_Em] at hm ⊢ <;> exact hm
    · intro z _ hne
      have hnot : ¬ ∀ m : Fin (2 * k + 2),
          (if symDual k m then z m else x m) = (if symDual k (πS m) then x (πS m) else z (πS m)) := by
        intro h; apply hne; funext m
        by_cases hm0 : m = ⟨0, by omega⟩
        · rw [hm0, hz0_0]
          have := h ⟨2 * k, by omega⟩
          simp only [πS, Equiv.swap_apply_right, hdm0, hdm_2k, Bool.false_eq_true, ↓reduceIte] at this
          exact this.symm
        · by_cases hm2k : m = ⟨2 * k, by omega⟩
          · rw [hm2k, hz0_2k]
            have := h ⟨0, by omega⟩
            simp only [πS, Equiv.swap_apply_left, hdm0, hdm_2k, Bool.false_eq_true, ↓reduceIte] at this
            exact this.symm
          · have hfix : πS m = m := Equiv.swap_apply_of_ne_of_ne hm0 hm2k
            have hm := h m; rw [hfix] at hm
            rw [hz0_other m hm0 hm2k]
            cases hdm : symDual k m <;> simp only [hdm, Bool.false_eq_true, ↓reduceIte] at hm <;>
              [exact hm.symm; exact hm]
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ z0) h
  have hT_S : (k : ℂ) • (bipartiteChoi (P0 * S0 * P0) P0).submatrix (eK k d).symm (eK k d).symm =
      symOp k d k πS := by
    have hB : bipartiteChoi (P0 * S0 * P0) P0 = bipartiteChoi (P0 * S0 * P0) (P0 * 1 * P0) := by
      rw [Matrix.mul_one, hP0_sq]
    rw [hB, hcore, hS_wb, symOp]; push_cast; rfl
  have hT_E : (k : ℂ) • (bipartiteChoi P0 (P0 * E0 * P0)).submatrix (eK k d).symm (eK k d).symm =
      symOp k d k πE := by
    have hB : bipartiteChoi P0 (P0 * E0 * P0) = bipartiteChoi (P0 * 1 * P0) (P0 * E0 * P0) := by
      rw [Matrix.mul_one, hP0_sq]
    rw [hB, hcore, hE_wb, symOp]; push_cast; rfl
  have hT_SE : ((k : ℂ) ^ 2) • (bipartiteChoi (P0 * S0 * P0) (P0 * E0 * P0)).submatrix (eK k d).symm (eK k d).symm =
      symOp k d ((k : ℚ) ^ 2) (πS * πE) := by
    rw [hcore, hSE_wb, symOp]; push_cast; rfl
  rw [hT_I, hT_S, hT_E, hT_SE]

end SymPower

end Entanglement
