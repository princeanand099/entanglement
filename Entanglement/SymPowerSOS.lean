/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerChannel

/-!
# Fast Integer-Factored SOS Positivity & Affine Annihilation Engine

Provides:
1. `haff_of_mul_swap01Perm`: reduces the Section 3 affine annihilation condition
   `∑ b, M (a, i) (b, j) * maxEntVec (d^k) b = 0` directly to the algebraic identity
   `M * symOp k d 1 (swap01Perm k) = 0`.
2. `linComb_posSemidef_of_intSOS` and `linComb_posSemidef_of_scaledIntSOS`: fast
   integer-accumulated SOS positivity theorems keeping all arithmetic in pure GMP `ℤ`.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace SymPower

/-! ### 1. Affine Annihilation via Right Multiplication by `swap01Perm k` -/

lemma symProj_apply_constZero (k d : ℕ) (hd : 0 < d) (j : Fin d × Fin d)
    (w : Fin (2 * k + 2) → Fin d) :
    let z0 : Fin (2 * k + 2) → Fin d := eK k d ((fun _ => ⟨0, hd⟩, fun _ => ⟨0, hd⟩), j)
    symProj k d w z0 = if w = z0 then 1 else 0 := by
  intro z0
  simp only [symProj, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  have hterm : ∀ p : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      wbOp (d := d) (symDual k) (embedH k p.1 p.2) w z0 = if w = z0 then 1 else 0 := by
    intro ⟨p0, p1⟩
    simp only [wbOp, Matrix.of_apply]
    have hiff :
        (∀ m : Fin (2 * k + 2),
          (if symDual k m then z0 m else w m) =
          (if symDual k (embedH k p0 p1 m) then w (embedH k p0 p1 m) else z0 (embedH k p0 p1 m))) ↔ w = z0 := by
      have hz_inv : ∀ m : Fin (2 * k + 2), z0 (embedH k p0 p1 m) = z0 m := by
        intro m
        by_cases h0 : m.1 < k
        · have hp := (p0 ⟨m.1, h0⟩).2; simp [z0, eK, embedH, h0, hp]
        · by_cases h1 : m.1 < 2 * k
          · have hp1 : ¬ (k + (p1 ⟨m.1 - k, by omega⟩).1 < k) := by omega
            have hp2 : k + (p1 ⟨m.1 - k, by omega⟩).1 < 2 * k := by
              have := (p1 ⟨m.1 - k, by omega⟩).2; omega
            simp [z0, eK, embedH, h0, h1, hp1, hp2]
          · simp [z0, eK, embedH, h0, h1]
      constructor
      · intro h; funext m
        have hm := h m
        rw [symDual_embedH] at hm
        cases hdm : symDual k m
        · rw [hdm] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm; exact hm.trans (hz_inv m)
        · have hcancel : embedH k p0 p1 ((embedH k p0 p1)⁻¹ m) = m := by
            rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
          have hm' := h ((embedH k p0 p1)⁻¹ m)
          rw [symDual_embedH, hcancel] at hm'
          have hdm' : symDual k ((embedH k p0 p1)⁻¹ m) = true := by
            have := symDual_embedH k p0 p1 ((embedH k p0 p1)⁻¹ m)
            rw [hcancel] at this; exact this.symm.trans hdm
          rw [hdm'] at hm'; simp only [↓reduceIte] at hm'
          have hz' := hz_inv ((embedH k p0 p1)⁻¹ m)
          rw [hcancel] at hz'
          exact hm'.symm.trans hz'.symm
      · rintro rfl m
        rw [symDual_embedH]
        cases hdm : symDual k m <;> simp [hdm, hz_inv m]
    by_cases h : w = z0
    · rw [if_pos (hiff.mpr h), if_pos h]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]
  have hne : ((Nat.factorial k : ℂ) * (Nat.factorial k : ℂ)) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  by_cases h : w = z0
  · rw [if_pos h, mul_one]; push_cast; exact one_div_mul_cancel hne
  · simp [h]

lemma haff_of_mul_swap01Perm {k d : ℕ} (hd : 0 < d)
    (M : Matrix (Fin (2 * k + 2) → Fin d) (Fin (2 * k + 2) → Fin d) ℂ)
    (hM_proj : M * symProj k d = M)
    (hM_zero : M * symOp k d 1 (swap01Perm k) = 0) :
    ∀ (a : Fin (d ^ k) × Fin (d ^ k)) (i j : Fin d × Fin d),
      ∑ b : Fin (d ^ k) × Fin (d ^ k),
        (M.submatrix (eKFin k d) (eKFin k d)) (a, i) (b, j) * maxEntVec (d ^ k) b = 0 := by
  intro a i j
  let x : Fin (2 * k + 2) → Fin d := eKFin k d (a, i)
  let z0 : Fin (2 * k + 2) → Fin d := eK k d ((fun _ => ⟨0, hd⟩, fun _ => ⟨0, hd⟩), j)
  have h0 : (M * wbOp (d := d) (symDual k) (swap01Perm k) * symProj k d) x z0 = 0 := by
    have heq : M * symOp k d 1 (swap01Perm k) =
        M * wbOp (d := d) (symDual k) (swap01Perm k) * symProj k d := by
      simp only [symOp, show ((1 : ℚ) : ℂ) = 1 by norm_num, one_smul]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hM_proj]
    rw [← heq, hM_zero]; rfl
  have hstep1 : (M * wbOp (d := d) (symDual k) (swap01Perm k) * symProj k d) x z0 =
      (M * wbOp (d := d) (symDual k) (swap01Perm k)) x z0 := by
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_single z0]
    · rw [symProj_apply_constZero k d hd j z0, if_pos rfl, mul_one]
    · intro w _ hw; rw [symProj_apply_constZero k d hd j w, if_neg hw, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hstep1] at h0
  rw [← h0]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply]
  -- Reindex `∑ y` via `eKFin k d`
  symm
  rw [Fintype.sum_equiv (eKFin k d).symm _
    (fun p : (Fin (d ^ k) × Fin (d ^ k)) × (Fin d × Fin d) =>
      M x (eKFin k d p) * wbOp (d := d) (symDual k) (swap01Perm k) (eKFin k d p) z0)
    (fun y => by simp)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single j]
  · simp only [wbOp, Matrix.of_apply, maxEntVec]
    have hiff :
        (∀ m : Fin (2 * k + 2),
          (if symDual k m then z0 m else eKFin k d (b, j) m) =
          (if symDual k (swap01Perm k m) then eKFin k d (b, j) (swap01Perm k m) else z0 (swap01Perm k m))) ↔ b.1 = b.2 := by
      constructor
      · intro h
        apply (finPowEquiv k d).injective
        funext r
        have hm := h ⟨r.1, by omega⟩
        have h1 : symDual k ⟨r.1, by omega⟩ = false := by simp [symDual, r.2]
        have h2 : swap01Perm k ⟨r.1, by omega⟩ = ⟨k + r.1, by omega⟩ := by
          ext; simp [swap01Perm, r.2]
        have h3 : symDual k ⟨k + r.1, by omega⟩ = true := by simp [symDual]; omega
        rw [h1, h2, h3] at hm
        have hlt1 : ¬ (k + r.1 < k) := by omega
        have hlt2 : k + r.1 < 2 * k := by omega
        have hsub : k + r.1 - k = r.1 := by omega
        simpa [eKFin, eK, hlt1, hlt2, hsub, r.2] using hm
      · intro hb m
        by_cases h1 : m.1 < k
        · have hd1 : symDual k m = false := by simp [symDual]; omega
          have hsw : swap01Perm k m = ⟨k + m.1, by omega⟩ := by ext; simp [swap01Perm, h1]
          have hd2 : symDual k (swap01Perm k m) = true := by rw [hsw]; simp [symDual]; omega
          rw [hd1, hd2, hsw]
          have hlt1 : ¬ (k + m.1 < k) := by omega
          have hlt2 : k + m.1 < 2 * k := by omega
          have hsub : k + m.1 - k = m.1 := by omega
          simp [eKFin, eK, h1, hlt1, hlt2, hsub, hb]
        · by_cases h2 : m.1 < 2 * k
          · have hd1 : symDual k m = true := by simp [symDual]; omega
            have hsw : swap01Perm k m = ⟨m.1 - k, by omega⟩ := by ext; simp [swap01Perm, h1, h2]
            have hd2 : symDual k (swap01Perm k m) = false := by rw [hsw]; simp [symDual]; omega
            rw [hd1, hd2, hsw]
            have hlt : m.1 - k < k := by omega
            simp [z0, eK, h1, h2, hlt]
          · have hd1 : symDual k m = false := by simp [symDual]; omega
            have hsw : swap01Perm k m = m := by ext; simp [swap01Perm, h1, h2]
            rw [hd1, hsw]
            have h2k : ¬ (2 * k < k) := by omega
            by_cases h3 : m.1 = 2 * k
            · simp [eKFin, eK, z0, h1, h2, h3, h2k]
            · simp [eKFin, eK, z0, h1, h2, h3]
    by_cases hb : b.1 = b.2
    · rw [if_pos (hiff.mpr hb), if_pos hb]
    · rw [if_neg (fun h' => hb (hiff.mp h')), if_neg hb]
  · intro j' _ hj'
    suffices h0' : wbOp (d := d) (symDual k) (swap01Perm k) (eKFin k d (b, j')) z0 = 0 by
      rw [h0', mul_zero]
    simp only [wbOp, Matrix.of_apply]
    suffices hnot : ¬ ∀ m : Fin (2 * k + 2),
        (if symDual k m then z0 m else eKFin k d (b, j') m) =
        (if symDual k (swap01Perm k m) then eKFin k d (b, j') (swap01Perm k m) else z0 (swap01Perm k m)) by simp [hnot]
    intro h
    apply hj'; apply Prod.ext
    · have hm := h ⟨2 * k, by omega⟩
      have hlt1 : ¬ (2 * k < k) := by omega
      have hlt2 : ¬ (2 * k < 2 * k) := by omega
      have hsw : swap01Perm k ⟨2 * k, by omega⟩ = ⟨2 * k, by omega⟩ := by ext; simp [swap01Perm, hlt1, hlt2]
      have hd1 : symDual k ⟨2 * k, by omega⟩ = false := by simp [symDual, hlt1, hlt2]
      rw [hsw, hd1] at hm; simpa [eKFin, eK, z0, hlt1, hlt2] using hm
    · have hm := h ⟨2 * k + 1, by omega⟩
      have hlt1 : ¬ (2 * k + 1 < k) := by omega
      have hlt2 : ¬ (2 * k + 1 < 2 * k) := by omega
      have hne : 2 * k + 1 ≠ 2 * k := by omega
      have hsw : swap01Perm k ⟨2 * k + 1, by omega⟩ = ⟨2 * k + 1, by omega⟩ := by ext; simp [swap01Perm, hlt1, hlt2]
      have hd1 : symDual k ⟨2 * k + 1, by omega⟩ = false := by simp [symDual, hlt1, hlt2]
      rw [hsw, hd1] at hm; simpa [eKFin, eK, z0, hlt1, hlt2, hne] using hm
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Fast Integer-Accumulated SOS Positivity Engine -/

/-- Add `val` to entry `idx` of a fixed-length integer list `l`. -/
def listAddAt (l : List ℤ) (idx : ℕ) (val : ℤ) : List ℤ :=
  l.set idx (l.getD idx 0 + val)

lemma listAddAt_length (l : List ℤ) (idx : ℕ) (val : ℤ) :
    (listAddAt l idx val).length = l.length :=
  List.length_set

lemma listAddAt_getD (l : List ℤ) (idx k : ℕ) (val : ℤ) (hk : k < l.length) :
    (listAddAt l idx val).getD k 0 = l.getD k 0 + if k = idx then val else 0 := by
  simp only [listAddAt, List.getD_eq_getElem?_getD]
  rw [List.getElem?_set]
  by_cases h : idx = k
  · subst h
    rw [if_pos rfl, if_pos rfl, List.getElem?_eq_getElem hk, if_pos hk]
    rfl
  · have h' : k ≠ idx := Ne.symm h
    rw [if_neg h, if_neg h', add_zero]

/-- Base `2^256` for O(1) GMP polynomial accumulation in `intTermVec`. -/
private def sosPolyBase : ℕ := 2 ^ 256

private def intTermPoly {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (v : List (Fin N × ℤ)) : ℕ × ℕ × ℕ :=
  v.foldl (fun acc1 (a, na) =>
    let aa := adj a
    v.foldl (fun acc2 (b, nb) =>
      let prod := na * nb
      (mulTable aa b).foldl (fun (p, n, bnd) (c, mc) =>
        let val := prod * mc
        let sh := 2 ^ (256 * c.1)
        if 0 ≤ val then (p + val.toNat * sh, n, bnd + val.toNat)
        else (p, n + (-val).toNat * sh, bnd + (-val).toNat)) acc2) acc1) (0, 0, 0)

/-- Reference list accumulator for a single integer SOS vector `v`. -/
private def intTermVecSlow {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (v : List (Fin N × ℤ)) : List ℤ :=
  v.foldl (fun acc1 (a, na) =>
    v.foldl (fun acc2 (b, nb) =>
      let prod := na * nb
      (mulTable (adj a) b).foldl (fun acc3 (c, mc) =>
        listAddAt acc3 c.1 (prod * mc)) acc2) acc1) (List.replicate N 0)

/-- Accumulate a single integer SOS vector `v` into a length-`N` integer list
using O(1) GMP base-`2^256` polynomial arithmetic (falling back to `intTermVecSlow` if needed). -/
def intTermVec {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (v : List (Fin N × ℤ)) : List ℤ :=
  let res := intTermPoly adj mulTable v
  if res.2.2 < sosPolyBase then
    (List.range N).map fun i =>
      (((res.1 / 2 ^ (256 * i)) % sosPolyBase : ℕ) : ℤ) -
      (((res.2.1 / 2 ^ (256 * i)) % sosPolyBase : ℕ) : ℤ)
  else
    intTermVecSlow adj mulTable v

/-- Rational SOS coefficient at basis index `c` computed via pure-integer inner accumulation. -/
def intSOSCoeff {N : ℕ} (adj : Fin N → Fin N) (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (sosTerms : List (ℚ × List (Fin N × ℤ))) : List ℚ :=
  sosTerms.foldl (fun acc (w, v) =>
    let iv := intTermVec adj mulTable v
    let sc := w * intScale
    List.zipWith (fun (q : ℚ) (z : ℤ) => q + sc * (z : ℚ)) acc iv) (List.replicate N 0)

/-- Sum of `List (Fin N × ℤ)` against basis matrices `T`. -/
def intLinComb {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (v : List (Fin N × ℤ)) : Matrix ι ι ℂ :=
  v.foldr (fun (a, na) acc => ((na : ℤ) : ℂ) • T a + acc) 0

private lemma intTermVecSlow_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (v : List (Fin N × ℤ)) :
    (intTermVecSlow adj mulTable v).length = N ∧
    (intLinComb T v)ᴴ * intLinComb T v =
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, (((intTermVecSlow adj mulTable v).getD c.1 0 : ℤ) : ℂ) • T c := by
  -- Helper: folding `listAddAt` adds `intLinComb`
  have hfold_add : ∀ (l : List ℤ) (pairs : List (Fin N × ℤ)) (s : ℤ),
      l.length = N →
      (pairs.foldl (fun acc (c, mc) => listAddAt acc c.1 (s * mc)) l).length = N ∧
      ∑ c : Fin N, (((pairs.foldl (fun acc (c, mc) => listAddAt acc c.1 (s * mc)) l).getD c.1 0 : ℤ) : ℂ) • T c =
        (∑ c : Fin N, ((l.getD c.1 0 : ℤ) : ℂ) • T c) + ((s : ℤ) : ℂ) • intLinComb T pairs := by
    intro l pairs s hl
    induction pairs generalizing l with
    | nil => simp [intLinComb, hl]
    | cons p rest ih =>
      rcases p with ⟨c0, mc⟩
      simp only [List.foldl_cons, intLinComb, List.foldr_cons]
      have hl' : (listAddAt l c0.1 (s * mc)).length = N := by rw [listAddAt_length, hl]
      obtain ⟨hlen, hsum⟩ := ih (listAddAt l c0.1 (s * mc)) hl'
      refine ⟨hlen, ?_⟩
      rw [hsum]
      have hstep : ∑ c : Fin N, (((listAddAt l c0.1 (s * mc)).getD c.1 0 : ℤ) : ℂ) • T c =
          (∑ c : Fin N, ((l.getD c.1 0 : ℤ) : ℂ) • T c) + (((s * mc : ℤ) : ℂ) • T c0) := by
        have hterm : ∀ c : Fin N,
            (((listAddAt l c0.1 (s * mc)).getD c.1 0 : ℤ) : ℂ) • T c =
            ((l.getD c.1 0 : ℤ) : ℂ) • T c + (if c = c0 then (((s * mc : ℤ) : ℂ) • T c) else 0) := by
          intro c
          rw [listAddAt_getD l c0.1 c.1 (s * mc) (by rw [hl]; exact c.2)]
          by_cases hc : c = c0
          · subst hc; simp [add_smul]
          · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
            simp [hc, hne]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib]
        simp [Finset.sum_ite_eq']
      change _ = (∑ c : Fin N, ((l.getD c.1 0 : ℤ) : ℂ) • T c) +
        ((s : ℤ) : ℂ) • (((mc : ℤ) : ℂ) • T c0 + intLinComb T rest)
      rw [hstep, smul_add, smul_smul, Int.cast_mul]; abel
  have hfold_b : ∀ (l : List ℤ) (a : Fin N) (na : ℤ) (vs : List (Fin N × ℤ)),
      l.length = N →
      (vs.foldl (fun acc2 (b, nb) =>
        (mulTable (adj a) b).foldl (fun acc3 (c, mc) => listAddAt acc3 c.1 (na * nb * mc)) acc2) l).length = N ∧
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, (((vs.foldl (fun acc2 (b, nb) =>
          (mulTable (adj a) b).foldl (fun acc3 (c, mc) => listAddAt acc3 c.1 (na * nb * mc)) acc2) l).getD c.1 0 : ℤ) : ℂ) • T c =
        ((intScale : ℚ) : ℂ) • (∑ c : Fin N, ((l.getD c.1 0 : ℤ) : ℂ) • T c) +
          (((na : ℤ) : ℂ) • T a)ᴴ * intLinComb T vs := by
    intro l a na vs hl
    induction vs generalizing l with
    | nil => simp [intLinComb, hl]
    | cons p rest ih =>
      rcases p with ⟨b, nb⟩
      simp only [List.foldl_cons, intLinComb, List.foldr_cons]
      obtain ⟨hl', hstep⟩ := hfold_add l (mulTable (adj a) b) (na * nb) hl
      obtain ⟨hlen, hsum⟩ := ih _ hl'
      refine ⟨hlen, ?_⟩
      rw [hsum, hstep, smul_add, mul_add]
      have hterm : ((intScale : ℚ) : ℂ) • (((na * nb : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)) =
          (((na : ℤ) : ℂ) • T a)ᴴ * (((nb : ℤ) : ℂ) • T b) := by
        rw [Matrix.conjTranspose_smul, hadj a, Matrix.smul_mul, Matrix.mul_smul, hmul (adj a) b,
          smul_smul, smul_smul, smul_smul]
        congr 1; simp [Complex.star_def]; ring
      rw [hterm, add_assoc]; rfl
  have hfold_a : ∀ (l : List ℤ) (us : List (Fin N × ℤ)),
      l.length = N →
      (us.foldl (fun acc1 (a, na) =>
        v.foldl (fun acc2 (b, nb) =>
          (mulTable (adj a) b).foldl (fun acc3 (c, mc) => listAddAt acc3 c.1 (na * nb * mc)) acc2) acc1) l).length = N ∧
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, (((us.foldl (fun acc1 (a, na) =>
          v.foldl (fun acc2 (b, nb) =>
            (mulTable (adj a) b).foldl (fun acc3 (c, mc) => listAddAt acc3 c.1 (na * nb * mc)) acc2) acc1) l).getD c.1 0 : ℤ) : ℂ) • T c =
        ((intScale : ℚ) : ℂ) • (∑ c : Fin N, ((l.getD c.1 0 : ℤ) : ℂ) • T c) +
          (intLinComb T us)ᴴ * intLinComb T v := by
    intro l us hl
    induction us generalizing l with
    | nil => simp [intLinComb, hl]
    | cons p rest ih =>
      rcases p with ⟨a, na⟩
      simp only [List.foldl_cons, intLinComb, List.foldr_cons, Matrix.conjTranspose_add, add_mul]
      obtain ⟨hl', hstep⟩ := hfold_b l a na v hl
      obtain ⟨hlen, hsum⟩ := ih _ hl'
      refine ⟨hlen, ?_⟩
      rw [hsum, hstep, add_assoc]; rfl
  obtain ⟨hlen, hsum⟩ := hfold_a (List.replicate N 0) v (List.length_replicate)
  refine ⟨hlen, ?_⟩
  have hzero : ∑ c : Fin N, (((List.replicate N (0 : ℤ)).getD c.1 0 : ℤ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, c.2]
  rw [hzero, smul_zero, zero_add] at hsum
  exact hsum.symm

private lemma nat_poly_lt_pow {N : ℕ} (B : ℕ) (hB : 0 < B) (f : Fin N → ℕ)
    (hf : ∀ j : Fin N, f j < B) :
    ∀ k : ℕ, ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k), f j * B ^ j.1 < B ^ k := by
  intro k
  induction k with
  | zero =>
    have h0 : Finset.univ.filter (fun j : Fin N => j.1 < 0) = ∅ := by ext j; simp
    rw [h0, Finset.sum_empty, pow_zero]; omega
  | succ k ih =>
    by_cases hk : k < N
    · let jk : Fin N := ⟨k, hk⟩
      have hsplit : Finset.univ.filter (fun j : Fin N => j.1 < k + 1) =
          insert jk (Finset.univ.filter (fun j : Fin N => j.1 < k)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, jk]; omega
      have hnotmem : jk ∉ Finset.univ.filter (fun j : Fin N => j.1 < k) := by simp [jk]
      rw [hsplit, Finset.sum_insert hnotmem]
      calc f jk * B ^ k + ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k), f j * B ^ j.1
          < f jk * B ^ k + B ^ k := Nat.add_lt_add_left ih _
        _ = (f jk + 1) * B ^ k := by ring
        _ ≤ B * B ^ k := Nat.mul_le_mul_right _ (hf jk)
        _ = B ^ (k + 1) := by rw [pow_succ']
    · have hsame : Finset.univ.filter (fun j : Fin N => j.1 < k + 1) =
          Finset.univ.filter (fun j : Fin N => j.1 < k) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; have := j.2; omega
      rw [hsame]
      calc ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < k), f j * B ^ j.1
          < B ^ k := ih
        _ ≤ B ^ (k + 1) := Nat.pow_le_pow_right hB (Nat.le_succ k)

private lemma nat_poly_digit {N : ℕ} (B : ℕ) (f : Fin N → ℕ)
    (hf : ∀ j : Fin N, f j < B) (i : Fin N) :
    ((∑ j : Fin N, f j * B ^ j.1) / B ^ i.1) % B = f i := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hf i)
  have hBi : 0 < B ^ i.1 := pow_pos hB i.1
  let lo := ∑ j ∈ Finset.univ.filter (fun j : Fin N => j.1 < i.1), f j * B ^ j.1
  let hi := ∑ j ∈ Finset.univ.filter (fun j : Fin N => i.1 < j.1), f j * B ^ j.1
  have hsum_eq : ∑ j : Fin N, f j * B ^ j.1 = lo + f i * B ^ i.1 + hi := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N => j.1 < i.1)]
    have hnot : Finset.univ.filter (fun j : Fin N => ¬ j.1 < i.1) =
        insert i (Finset.univ.filter (fun j : Fin N => i.1 < j.1)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hni : i ∉ Finset.univ.filter (fun j : Fin N => i.1 < j.1) := by simp
    rw [hnot, Finset.sum_insert hni]; ring
  have hlo : lo < B ^ i.1 := nat_poly_lt_pow B hB f hf i.1
  have hdvd : B ^ (i.1 + 1) ∣ hi := by
    apply Finset.dvd_sum
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact dvd_mul_of_dvd_right (pow_dvd_pow B hj) _
  rcases hdvd with ⟨q, hq⟩
  have hdecomp : ∑ j : Fin N, f j * B ^ j.1 = lo + (f i + B * q) * B ^ i.1 := by
    rw [hsum_eq, hq, pow_succ']; ring
  rw [hdecomp, Nat.add_mul_div_right _ _ hBi, Nat.div_eq_of_lt hlo, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf i)]

private lemma intTermVec_eq_slow {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (v : List (Fin N × ℤ)) :
    (intTermVec adj mulTable v).length = N ∧
    ∀ c : Fin N, (intTermVec adj mulTable v).getD c.1 0 = (intTermVecSlow adj mulTable v).getD c.1 0 := by
  let PInv (p n bnd : ℕ) (l : List ℤ) : Prop :=
    l.length = N ∧
    ∃ (pf nf : Fin N → ℕ),
      p = ∑ c : Fin N, pf c * sosPolyBase ^ c.1 ∧
      n = ∑ c : Fin N, nf c * sosPolyBase ^ c.1 ∧
      (∀ c : Fin N, pf c ≤ bnd ∧ nf c ≤ bnd) ∧
      (∀ c : Fin N, (pf c : ℤ) - (nf c : ℤ) = l.getD c.1 0)
  have hstep_pair : ∀ (p n bnd : ℕ) (l : List ℤ) (c0 : Fin N) (val : ℤ),
      PInv p n bnd l →
      let sh := 2 ^ (256 * c0.1)
      let st' := if 0 ≤ val then (p + val.toNat * sh, n, bnd + val.toNat)
                 else (p, n + (-val).toNat * sh, bnd + (-val).toNat)
      PInv st'.1 st'.2.1 st'.2.2 (listAddAt l c0.1 val) := by
    intro p n bnd l c0 val ⟨hlen, pf, nf, hp, hn, hbnd, hdiff⟩
    have hsh : 2 ^ (256 * c0.1) = sosPolyBase ^ c0.1 := by
      simp only [sosPolyBase, ← pow_mul]
    dsimp only
    split_ifs with hval
    · refine ⟨by rw [listAddAt_length, hlen],
        fun c => pf c + if c = c0 then val.toNat else 0, nf, ?_, hn, ?_, ?_⟩
      · rw [hp, hsh]
        have hsum : ∑ c : Fin N, (pf c + if c = c0 then val.toNat else 0) * sosPolyBase ^ c.1 =
            (∑ c : Fin N, pf c * sosPolyBase ^ c.1) +
            ∑ c : Fin N, (if c = c0 then val.toNat * sosPolyBase ^ c.1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        rw [hsum, Finset.sum_ite_eq']; simp
      · intro c
        dsimp only
        have ⟨h1, h2⟩ := hbnd c
        split_ifs <;> omega
      · intro c
        rw [listAddAt_getD l c0.1 c.1 val (by rw [hlen]; exact c.2), ← hdiff c]
        by_cases hc : c = c0
        · subst hc; simp only [↓reduceIte, Nat.cast_add, Int.toNat_of_nonneg hval]; ring
        · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
          simp [hc, hne]
    · have hneg : 0 ≤ -val := by omega
      refine ⟨by rw [listAddAt_length, hlen],
        pf, fun c => nf c + if c = c0 then (-val).toNat else 0, hp, ?_, ?_, ?_⟩
      · rw [hn, hsh]
        have hsum : ∑ c : Fin N, (nf c + if c = c0 then (-val).toNat else 0) * sosPolyBase ^ c.1 =
            (∑ c : Fin N, nf c * sosPolyBase ^ c.1) +
            ∑ c : Fin N, (if c = c0 then (-val).toNat * sosPolyBase ^ c.1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring
        rw [hsum, Finset.sum_ite_eq']; simp
      · intro c
        dsimp only
        have ⟨h1, h2⟩ := hbnd c
        split_ifs <;> omega
      · intro c
        rw [listAddAt_getD l c0.1 c.1 val (by rw [hlen]; exact c.2), ← hdiff c]
        by_cases hc : c = c0
        · subst hc; simp only [↓reduceIte, Nat.cast_add, Int.toNat_of_nonneg hneg]; ring
        · have hne : c.1 ≠ c0.1 := fun h => hc (Fin.ext h)
          simp [hc, hne]
  have hfold_pairs : ∀ (st : ℕ × ℕ × ℕ) (l : List ℤ) (pairs : List (Fin N × ℤ)) (prod : ℤ),
      PInv st.1 st.2.1 st.2.2 l →
      let st' := pairs.foldl (fun (p, n, bnd) (c, mc) =>
        let val := prod * mc
        let sh := 2 ^ (256 * c.1)
        if 0 ≤ val then (p + val.toNat * sh, n, bnd + val.toNat)
        else (p, n + (-val).toNat * sh, bnd + (-val).toNat)) st
      let l' := pairs.foldl (fun acc (c, mc) => listAddAt acc c.1 (prod * mc)) l
      PInv st'.1 st'.2.1 st'.2.2 l' := by
    intro st l pairs prod hinv
    induction pairs generalizing st l with
    | nil => exact hinv
    | cons x rest ih =>
      rcases x with ⟨c0, mc⟩
      exact ih _ _ (hstep_pair st.1 st.2.1 st.2.2 l c0 (prod * mc) hinv)
  have hfold_b : ∀ (st : ℕ × ℕ × ℕ) (l : List ℤ) (a : Fin N) (na : ℤ) (vs : List (Fin N × ℤ)),
      PInv st.1 st.2.1 st.2.2 l →
      let st' := vs.foldl (fun acc2 (b, nb) =>
        let prod := na * nb
        (mulTable (adj a) b).foldl (fun (p, n, bnd) (c, mc) =>
          let val := prod * mc
          let sh := 2 ^ (256 * c.1)
          if 0 ≤ val then (p + val.toNat * sh, n, bnd + val.toNat)
          else (p, n + (-val).toNat * sh, bnd + (-val).toNat)) acc2) st
      let l' := vs.foldl (fun acc2 (b, nb) =>
        let prod := na * nb
        (mulTable (adj a) b).foldl (fun acc3 (c, mc) => listAddAt acc3 c.1 (prod * mc)) acc2) l
      PInv st'.1 st'.2.1 st'.2.2 l' := by
    intro st l a na vs hinv
    induction vs generalizing st l with
    | nil => exact hinv
    | cons x rest ih =>
      rcases x with ⟨b, nb⟩
      exact ih _ _ (hfold_pairs st l (mulTable (adj a) b) (na * nb) hinv)
  have hfold_a : ∀ (st : ℕ × ℕ × ℕ) (l : List ℤ) (us : List (Fin N × ℤ)),
      PInv st.1 st.2.1 st.2.2 l →
      let st' := us.foldl (fun acc1 (a, na) =>
        let aa := adj a
        v.foldl (fun acc2 (b, nb) =>
          let prod := na * nb
          (mulTable aa b).foldl (fun (p, n, bnd) (c, mc) =>
            let val := prod * mc
            let sh := 2 ^ (256 * c.1)
            if 0 ≤ val then (p + val.toNat * sh, n, bnd + val.toNat)
            else (p, n + (-val).toNat * sh, bnd + (-val).toNat)) acc2) acc1) st
      let l' := us.foldl (fun acc1 (a, na) =>
        v.foldl (fun acc2 (b, nb) =>
          let prod := na * nb
          (mulTable (adj a) b).foldl (fun acc3 (c, mc) => listAddAt acc3 c.1 (prod * mc)) acc2) acc1) l
      PInv st'.1 st'.2.1 st'.2.2 l' := by
    intro st l us hinv
    induction us generalizing st l with
    | nil => exact hinv
    | cons x rest ih =>
      rcases x with ⟨a, na⟩
      exact ih _ _ (hfold_b st l a na v hinv)
  have hinit : PInv 0 0 0 (List.replicate N 0) := by
    refine ⟨List.length_replicate, fun _ => 0, fun _ => 0, by simp, by simp, fun _ => ⟨le_rfl, le_rfl⟩, ?_⟩
    intro c
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, c.2]
  have hfinal : PInv (intTermPoly adj mulTable v).1 (intTermPoly adj mulTable v).2.1
      (intTermPoly adj mulTable v).2.2 (intTermVecSlow adj mulTable v) :=
    hfold_a (0, 0, 0) (List.replicate N 0) v hinit
  rcases hfinal with ⟨hlen, pf, nf, hp, hn, hbnd, hdiff⟩
  unfold intTermVec
  dsimp only
  split_ifs with hlt
  · refine ⟨by simp, ?_⟩
    intro c
    have hpf : ∀ j : Fin N, pf j < sosPolyBase := fun j => lt_of_le_of_lt (hbnd j).1 hlt
    have hnf : ∀ j : Fin N, nf j < sosPolyBase := fun j => lt_of_le_of_lt (hbnd j).2 hlt
    have hsh : 2 ^ (256 * c.1) = sosPolyBase ^ c.1 := by simp only [sosPolyBase, ← pow_mul]
    have hget : ((List.range N).map fun i =>
        ((( (intTermPoly adj mulTable v).1 / 2 ^ (256 * i)) % sosPolyBase : ℕ) : ℤ) -
        ((( (intTermPoly adj mulTable v).2.1 / 2 ^ (256 * i)) % sosPolyBase : ℕ) : ℤ)).getD c.1 0 =
        ((((intTermPoly adj mulTable v).1 / 2 ^ (256 * c.1)) % sosPolyBase : ℕ) : ℤ) -
        ((((intTermPoly adj mulTable v).2.1 / 2 ^ (256 * c.1)) % sosPolyBase : ℕ) : ℤ) := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range c.2]
    rw [hget, hsh, hp, hn, nat_poly_digit sosPolyBase pf hpf c, nat_poly_digit sosPolyBase nf hnf c]
    exact hdiff c
  · exact ⟨hlen, fun _ => rfl⟩

private lemma intTermVec_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (v : List (Fin N × ℤ)) :
    (intTermVec adj mulTable v).length = N ∧
    (intLinComb T v)ᴴ * intLinComb T v =
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, (((intTermVec adj mulTable v).getD c.1 0 : ℤ) : ℂ) • T c := by
  obtain ⟨hlen, heq⟩ := intTermVec_eq_slow adj mulTable v
  obtain ⟨_, hspec⟩ := intTermVecSlow_spec T adj intScale mulTable hadj hmul v
  refine ⟨hlen, ?_⟩
  rw [hspec]
  congr 1
  refine Finset.sum_congr rfl fun c _ => by rw [heq c]

/-- **Fast Integer-Factored Rational SOS Positivity Theorem**:
If every SOS term has nonnegative weight `w ≥ 0` and `intSOSCoeff` matches `target`,
then `∑ c, (target c : ℂ) • T c` is positive semidefinite. -/
theorem linComb_posSemidef_of_intSOS {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (sosTerms : List (ℚ × List (Fin N × ℤ)))
    (target : Fin N → ℚ)
    (hw : ∀ t ∈ sosTerms, 0 ≤ t.1)
    (hmatch : ∀ c : Fin N, (intSOSCoeff adj intScale mulTable sosTerms).getD c.1 0 = target c) :
    (∑ c : Fin N, ((target c : ℚ) : ℂ) • T c).PosSemidef := by
  have hfold : ∀ (acc : List ℚ) (terms : List (ℚ × List (Fin N × ℤ))),
      acc.length = N →
      (∀ t ∈ terms, 0 ≤ t.1) →
      (terms.foldl (fun a (w, v) =>
        List.zipWith (fun (q : ℚ) (z : ℤ) => q + (w * intScale) * (z : ℚ)) a (intTermVec adj mulTable v)) acc).length = N ∧
      ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧
        ∑ c : Fin N,
          (((terms.foldl (fun a (w, v) =>
            List.zipWith (fun (q : ℚ) (z : ℤ) => q + (w * intScale) * (z : ℚ)) a (intTermVec adj mulTable v)) acc).getD c.1 0 : ℚ) : ℂ) • T c =
          (∑ c : Fin N, ((acc.getD c.1 0 : ℚ) : ℂ) • T c) + P := by
    intro acc terms hacc hwt
    induction terms generalizing acc with
    | nil => exact ⟨hacc, 0, Matrix.PosSemidef.zero, by simp⟩
    | cons t rest ih =>
      rcases t with ⟨w, v⟩
      have hw0 : 0 ≤ w := hwt (w, v) (List.mem_cons_self ..)
      have hw_rest : ∀ t' ∈ rest, 0 ≤ t'.1 := fun t' ht' => hwt t' (List.mem_cons_of_mem _ ht')
      obtain ⟨hiv_len, hiv_eq⟩ := intTermVec_spec T adj intScale mulTable hadj hmul v
      let acc' := List.zipWith (fun (q : ℚ) (z : ℤ) => q + (w * intScale) * (z : ℚ)) acc (intTermVec adj mulTable v)
      have hacc' : acc'.length = N := by simp [acc', List.length_zipWith, hacc, hiv_len]
      obtain ⟨hlen, P_rest, hP_rest, hsum_rest⟩ := ih acc' hacc' hw_rest
      refine ⟨hlen, ((w : ℚ) : ℂ) • ((intLinComb T v)ᴴ * intLinComb T v) + P_rest, ?_, ?_⟩
      · have hwc : (0 : ℂ) ≤ ((w : ℚ) : ℂ) := by rw [Complex.le_def]; exact ⟨by exact_mod_cast hw0, by simp⟩
        exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul hwc).add hP_rest
      · simp only [List.foldl_cons]
        rw [hsum_rest, hiv_eq]
        have hstep : ∑ c : Fin N, ((acc'.getD c.1 0 : ℚ) : ℂ) • T c =
            (∑ c : Fin N, ((acc.getD c.1 0 : ℚ) : ℂ) • T c) +
            ((w : ℚ) : ℂ) • (((intScale : ℚ) : ℂ) •
              ∑ c : Fin N, (((intTermVec adj mulTable v).getD c.1 0 : ℤ) : ℂ) • T c) := by
          rw [smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hc1 : c.1 < acc.length := by rw [hacc]; exact c.2
          have hc2 : c.1 < (intTermVec adj mulTable v).length := by rw [hiv_len]; exact c.2
          have hget : acc'.getD c.1 0 = acc.getD c.1 0 + (w * intScale) * ((intTermVec adj mulTable v).getD c.1 0 : ℚ) := by
            simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_zipWith,
              List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2, Option.map_some,
              Option.seq_some, Option.getD_some]
          rw [hget, smul_smul, ← add_smul]
          congr 1; push_cast; ring
        rw [hstep, add_assoc]
  obtain ⟨_, P, hP, hsum⟩ := hfold (List.replicate N 0) sosTerms List.length_replicate hw
  have hzero : ∑ c : Fin N, (((List.replicate N (0 : ℚ)).getD c.1 0 : ℚ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, c.2]
  rw [hzero, zero_add] at hsum
  have heq : ∑ c : Fin N, ((target c : ℚ) : ℂ) • T c = P := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun c _ => by rw [← hmatch c]; rfl
  rw [heq]; exact hP

/-- Pure-integer common-denominator SOS coefficient accumulator (zero `ℚ` / zero `Nat.gcd`). -/
def scaledIntSOSCoeff {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (scaledTerms : List (ℕ × List (Fin N × ℤ))) : List ℤ :=
  scaledTerms.foldl (fun acc (w, v) =>
    let iv := intTermVec adj mulTable v
    List.zipWith (fun (z0 z : ℤ) => z0 + (w : ℤ) * z) acc iv) (List.replicate N 0)

/-- Single-pass pure-integer SOS certificate checker (zero `Rat.add` / zero `Nat.gcd`). -/
def checkScaledIntSOS {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (commonDen scaleDen : ℕ)
    (scaledTerms : List (ℕ × List (Fin N × ℤ)))
    (target : Fin N → ℚ) : Bool :=
  let res := scaledIntSOSCoeff adj mulTable scaledTerms
  let ds : ℤ := ((commonDen * scaleDen : ℕ) : ℤ)
  (List.finRange N).all fun c =>
    let q := target c
    res.getD c.1 0 * (q.den : ℤ) == q.num * ds

/-- **Pure-Integer Common-Denominator SOS Positivity Theorem**:
Eliminates all rational arithmetic and `Nat.gcd` reductions from the SOS kernel check. -/
theorem linComb_posSemidef_of_scaledIntSOS {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (intScale : ℚ)
    (scaleDen : ℕ) (hS : 0 < scaleDen) (hScale : intScale = 1 / (scaleDen : ℚ))
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (commonDen : ℕ) (hD : 0 < commonDen)
    (scaledTerms : List (ℕ × List (Fin N × ℤ)))
    (target : Fin N → ℚ)
    (hmatch : checkScaledIntSOS adj mulTable commonDen scaleDen scaledTerms target = true) :
    (∑ c : Fin N, ((target c : ℚ) : ℂ) • T c).PosSemidef := by
  have hmatch' : ∀ c : Fin N,
      (scaledIntSOSCoeff adj mulTable scaledTerms).getD c.1 0 * ((target c).den : ℤ) =
      (target c).num * ((commonDen * scaleDen : ℕ) : ℤ) := by
    intro c
    exact beq_iff_eq.mp (List.all_eq_true.mp hmatch c (List.mem_finRange c))
  let invDS : ℂ := (((1 : ℚ) / ((commonDen * scaleDen : ℕ) : ℚ) : ℚ) : ℂ)
  have hfold : ∀ (acc : List ℤ) (terms : List (ℕ × List (Fin N × ℤ))),
      acc.length = N →
      (terms.foldl (fun a (w, v) =>
        List.zipWith (fun (z0 z : ℤ) => z0 + (w : ℤ) * z) a (intTermVec adj mulTable v)) acc).length = N ∧
      ∃ P : Matrix ι ι ℂ, P.PosSemidef ∧
        invDS • ∑ c : Fin N,
          (((terms.foldl (fun a (w, v) =>
            List.zipWith (fun (z0 z : ℤ) => z0 + (w : ℤ) * z) a (intTermVec adj mulTable v)) acc).getD c.1 0 : ℤ) : ℂ) • T c =
          invDS • (∑ c : Fin N, ((acc.getD c.1 0 : ℤ) : ℂ) • T c) + P := by
    intro acc terms hacc
    induction terms generalizing acc with
    | nil => exact ⟨hacc, 0, Matrix.PosSemidef.zero, by simp⟩
    | cons t rest ih =>
      rcases t with ⟨w, v⟩
      obtain ⟨hiv_len, hiv_eq⟩ := intTermVec_spec T adj intScale mulTable hadj hmul v
      let acc' := List.zipWith (fun (z0 z : ℤ) => z0 + (w : ℤ) * z) acc (intTermVec adj mulTable v)
      have hacc' : acc'.length = N := by simp [acc', List.length_zipWith, hacc, hiv_len]
      obtain ⟨hlen, P_rest, hP_rest, hsum_rest⟩ := ih acc' hacc'
      refine ⟨hlen, (((w : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) • ((intLinComb T v)ᴴ * intLinComb T v) + P_rest, ?_, ?_⟩
      · have hw0 : (0 : ℚ) ≤ (w : ℚ) / (commonDen : ℚ) := div_nonneg (Nat.cast_nonneg w) (Nat.cast_nonneg commonDen)
        have hwc : (0 : ℂ) ≤ (((w : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) := by
          rw [Complex.le_def]; exact ⟨by exact_mod_cast hw0, by simp⟩
        exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul hwc).add hP_rest
      · simp only [List.foldl_cons]
        rw [hsum_rest, hiv_eq]
        have hstep : invDS • ∑ c : Fin N, ((acc'.getD c.1 0 : ℤ) : ℂ) • T c =
            invDS • (∑ c : Fin N, ((acc.getD c.1 0 : ℤ) : ℂ) • T c) +
            (((w : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) • (((intScale : ℚ) : ℂ) •
              ∑ c : Fin N, (((intTermVec adj mulTable v).getD c.1 0 : ℤ) : ℂ) • T c) := by
          rw [smul_smul, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun c _ => ?_
          have hc1 : c.1 < acc.length := by rw [hacc]; exact c.2
          have hc2 : c.1 < (intTermVec adj mulTable v).length := by rw [hiv_len]; exact c.2
          have hget : acc'.getD c.1 0 = acc.getD c.1 0 + (w : ℤ) * (intTermVec adj mulTable v).getD c.1 0 := by
            simp only [acc', List.getD_eq_getElem?_getD, List.getElem?_zipWith,
              List.getElem?_eq_getElem hc1, List.getElem?_eq_getElem hc2, Option.map_some,
              Option.seq_some, Option.getD_some]
          rw [hget, smul_smul, smul_smul, smul_smul, ← add_smul]
          congr 1
          simp only [invDS, hScale]
          push_cast; ring
        rw [hstep, add_assoc]
  obtain ⟨_, P, hP, hsum⟩ := hfold (List.replicate N 0) scaledTerms List.length_replicate
  have hzero : ∑ c : Fin N, (((List.replicate N (0 : ℤ)).getD c.1 0 : ℤ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, c.2]
  rw [hzero, smul_zero, zero_add] at hsum
  have heq : ∑ c : Fin N, ((target c : ℚ) : ℂ) • T c = P := by
    rw [← hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul]
    congr 1
    have hq : target c = (1 / ((commonDen * scaleDen : ℕ) : ℚ)) *
        ((scaledIntSOSCoeff adj mulTable scaledTerms).getD c.1 0 : ℚ) := by
      have hden : ((target c).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (target c).den_nz
      have hDS : ((commonDen * scaleDen : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.mul_ne_zero hD.ne' hS.ne')
      have hm : (((scaledIntSOSCoeff adj mulTable scaledTerms).getD c.1 0 : ℤ) : ℚ) * ((target c).den : ℚ) =
          ((target c).num : ℚ) * ((commonDen * scaleDen : ℕ) : ℚ) := by
        exact_mod_cast hmatch' c
      rw [← Rat.num_div_den (target c)]
      field_simp
      linarith [hm]
    have hc : ((target c : ℚ) : ℂ) = invDS * (((scaledIntSOSCoeff adj mulTable scaledTerms).getD c.1 0 : ℤ) : ℂ) := by
      simp only [invDS]
      rw [hq, Rat.cast_mul, Rat.cast_intCast]
    exact hc
  rw [heq]; exact hP

end SymPower

end Entanglement
