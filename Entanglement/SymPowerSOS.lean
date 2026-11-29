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
2. `linComb_posSemidef_of_intSOS`: fast integer-accumulated SOS positivity theorem
   that keeps all inner quadratic multiplications in pure GMP `ℤ` and performs only
   `O(N · #terms)` rational additions at the end.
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
    · rw [if_pos (hiff.mpr hb), if_pos hb]; dsimp only [x]
    · rw [if_neg (fun h' => hb (hiff.mp h')), if_neg hb]; simp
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

/-- Accumulate a single integer SOS vector `v` into a length-`N` integer list. -/
def intTermVec {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (v : List (Fin N × ℤ)) : List ℤ :=
  v.foldl (fun acc1 (a, na) =>
    v.foldl (fun acc2 (b, nb) =>
      let prod := na * nb
      (mulTable (adj a) b).foldl (fun acc3 (c, mc) =>
        listAddAt acc3 c.1 (prod * mc)) acc2) acc1) (List.replicate N 0)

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
      rw [hterm, add_assoc]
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
      rw [hsum, hstep, add_assoc]
  obtain ⟨hlen, hsum⟩ := hfold_a (List.replicate N 0) v (List.length_replicate)
  refine ⟨hlen, ?_⟩
  have hzero : ∑ c : Fin N, (((List.replicate N (0 : ℤ)).getD c.1 0 : ℤ) : ℂ) • T c = 0 := by
    apply Finset.sum_eq_zero; intro c _
    simp [List.getD_eq_getElem?_getD, List.getElem?_replicate, c.2]
  rw [hzero, smul_zero, zero_add] at hsum
  exact hsum.symm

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

end SymPower

end Entanglement
