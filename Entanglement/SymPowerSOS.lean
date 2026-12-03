/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerPack4

/-!
# Fast Pure-Nat GMP Gram-Collapsed SOS Positivity & Affine Annihilation Engine

Provides:
1. `haff_of_mul_swap01Perm`: reduces the Section 3 affine annihilation condition
   `∑ b, M (a, i) (b, j) * maxEntVec (d^k) b = 0` directly to the algebraic identity
   `M * symOp k d 1 (swap01Perm k) = 0`.
2. `linComb_posSemidef_of_scaledIntSOS`: pure-`Nat` GMP-accelerated Gram-collapsed SOS
   positivity theorem using adaptive-base (`2^192` / `2^576` / `2^1152`) 4-bucket packed
   GMP `Nat` (`Pack4`) accumulation with factored-scalar `mulTable` row packing (zero `Int`
   arithmetic in kernel reduction, zero `Rat.add`, zero tree-node allocations).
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

/-! ### 2. Pure-Nat GMP-Accelerated 4-Bucket (`Pack4`) SOS Positivity Engine -/

private def gramSOSPack4 {N : ℕ} (rDepth : ℕ) (pow : Pow24) (B Bsub1 : ℕ)
    (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))) : Bool × Pack4 :=
  sumRangePack4 N (fun aIdx =>
    if ha : aIdx < N then
      let a : Fin N := ⟨aIdx, ha⟩
      forcePack4 (gramRowPack4 pow gTerms aIdx) fun row =>
      match Nat.ble row.totP Bsub1 with
      | false => (false, Pack4.zero)
      | true =>
        match Nat.ble row.totN Bsub1 with
        | false => (false, Pack4.zero)
        | true =>
          let step := fun acc2 bIdx gp gn =>
            if hb : bIdx < N then addMulRowPack4 pow adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
            else acc2
          let a0 := foldBucketPack4 N aIdx B step 24 0 row.p0 row.n0 Pack4.zero
          let a1 := foldBucketPack4 N aIdx B step 24 24 row.p1 row.n1 a0
          let a2 := foldBucketPack4 N aIdx B step 24 48 row.p2 row.n2 a1
          let a3 := foldBucketPack4 N aIdx B step 24 72 row.p3 row.n3 a2
          (true, a3)
    else (true, Pack4.zero)) rDepth 0

private lemma gramSOSPack4_spec {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (rDepth : ℕ) (hN : N ≤ 96) (hNr : N ≤ 2 ^ rDepth)
    (B : ℕ) (hB : 0 < B)
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (intScale : ℚ)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (gTerms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hg_bnd : ∀ t ∈ gTerms, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N))
    (hok : (gramSOSPack4 rDepth (mkPow24 B) B (B - 1) adj mulTable gTerms).1 = true) :
    ∃ (fP fN : Fin 96 → ℕ) (P : Matrix ι ι ℂ),
      (gramSOSPack4 rDepth (mkPow24 B) B (B - 1) adj mulTable gTerms).2.Represents B fP fN ∧
      P.PosSemidef ∧
      ((intScale : ℚ) : ℂ) •
        ∑ c : Fin N, ((((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) +
          ((fP ⟨(adj c).1, by omega⟩ : ℤ) - (fN ⟨(adj c).1, by omega⟩ : ℤ))) : ℂ) • T c = (2 : ℂ) • P := by
  let rowMat : ℕ → Matrix ι ι ℂ := fun aIdx =>
    if ha : aIdx < N then
      let a : Fin N := ⟨aIdx, ha⟩
      ∑ b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
          else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
        else 0)
    else 0
  have hrow_a : ∀ aIdx : ℕ, aIdx < N →
      (if ha : aIdx < N then
        let a : Fin N := ⟨aIdx, ha⟩
        forcePack4 (gramRowPack4 (mkPow24 B) gTerms aIdx) fun row =>
        match Nat.ble row.totP (B - 1) with
        | false => (false, Pack4.zero)
        | true =>
          match Nat.ble row.totN (B - 1) with
          | false => (false, Pack4.zero)
          | true =>
            let step := fun acc2 bIdx gp gn =>
              if hb : bIdx < N then addMulRowPack4 (mkPow24 B) adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
              else acc2
            let a0 := foldBucketPack4 N aIdx B step 24 0 row.p0 row.n0 Pack4.zero
            let a1 := foldBucketPack4 N aIdx B step 24 24 row.p1 row.n1 a0
            let a2 := foldBucketPack4 N aIdx B step 24 48 row.p2 row.n2 a1
            let a3 := foldBucketPack4 N aIdx B step 24 72 row.p3 row.n3 a2
            (true, a3)
      else (true, Pack4.zero)).1 = true →
      ∃ fP fN : Fin 96 → ℕ,
        (if ha : aIdx < N then
          let a : Fin N := ⟨aIdx, ha⟩
          forcePack4 (gramRowPack4 (mkPow24 B) gTerms aIdx) fun row =>
          match Nat.ble row.totP (B - 1) with
          | false => (false, Pack4.zero)
          | true =>
            match Nat.ble row.totN (B - 1) with
            | false => (false, Pack4.zero)
            | true =>
              let step := fun acc2 bIdx gp gn =>
                if hb : bIdx < N then addMulRowPack4 (mkPow24 B) adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
                else acc2
              let a0 := foldBucketPack4 N aIdx B step 24 0 row.p0 row.n0 Pack4.zero
              let a1 := foldBucketPack4 N aIdx B step 24 24 row.p1 row.n1 a0
              let a2 := foldBucketPack4 N aIdx B step 24 48 row.p2 row.n2 a1
              let a3 := foldBucketPack4 N aIdx B step 24 72 row.p3 row.n3 a2
              (true, a3)
        else (true, Pack4.zero)).2.Represents B fP fN ∧
        ∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c = rowMat aIdx := by
    intro aIdx ha hok_a
    simp only [dif_pos ha, forcePack4_eq] at hok_a ⊢
    let a : Fin N := ⟨aIdx, ha⟩
    let row := gramRowPack4 (mkPow24 B) gTerms aIdx
    cases htp : Nat.ble row.totP (B - 1) with
    | false => rw [htp] at hok_a; exact absurd hok_a Bool.false_ne_true
    | true =>
      rw [htp] at hok_a
      cases htn : Nat.ble row.totN (B - 1) with
      | false => rw [htn] at hok_a; exact absurd hok_a Bool.false_ne_true
      | true =>
        have htp_lt : row.totP < B := by have := Nat.ble_eq.mp htp; omega
        have htn_lt : row.totN < B := by have := Nat.ble_eq.mp htn; omega
        obtain ⟨rP, rN, hrrep, hrget⟩ := gramRowPack4_spec B N hN gTerms hg_bnd aIdx
        rcases hrrep with ⟨rp0, rp1, rp2, rp3, rn0, rn1, rn2, rn3, hrfp, hrfn⟩
        have hrP_lt : ∀ i : Fin 96, rP i < B := fun i => lt_of_le_of_lt (hrfp i) htp_lt
        have hrN_lt : ∀ i : Fin 96, rN i < B := fun i => lt_of_le_of_lt (hrfn i) htn_lt
        let step : Pack4 → ℕ → ℕ → ℕ → Pack4 := fun acc2 bIdx gp gn =>
          if hb : bIdx < N then addMulRowPack4 (mkPow24 B) adj mulTable a ⟨bIdx, hb⟩ acc2 gp gn
          else acc2
        let G : ℕ → ℕ → ℕ → Matrix ι ι ℂ := fun bIdx gp gn =>
          if hb : bIdx < N then
            if a.1 = bIdx then (((gp : ℤ) - (gn : ℤ) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) ⟨bIdx, hb⟩)
            else ((2 * ((gp : ℤ) - (gn : ℤ)) : ℤ) : ℂ) • intLinComb T (mulTable (adj a) ⟨bIdx, hb⟩)
          else 0
        have hG0 : ∀ bIdx, G bIdx 0 0 = 0 := by intro bIdx; dsimp only [G]; split_ifs <;> simp
        have hstep : ∀ (acc : Pack4) (fP fN : Fin 96 → ℕ) (bIdx gp gn : ℕ),
            bIdx < N → aIdx ≤ bIdx → acc.Represents B fP fN →
            ∃ gP gN : Fin 96 → ℕ,
              (step acc bIdx gp gn).Represents B gP gN ∧
              ∑ c : Fin N, (((gP ⟨c.1, by omega⟩ : ℤ) - (gN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
                (∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c) +
                G bIdx gp gn := by
          intro acc fP fN bIdx gp gn hb _ hacc
          simp only [step, G, dif_pos hb]
          exact addMulRowPack4_spec B hN T adj mulTable a ⟨bIdx, hb⟩ acc fP fN gp gn hacc
        have hfb := foldBucketPack4_spec B hB hN T aIdx step G hG0 hstep
        obtain ⟨p0P, p0N, h0rep, h0sum⟩ := hfb 24 0
          (fun j => rP ⟨j.1, by omega⟩) (fun j => rN ⟨j.1, by omega⟩)
          (fun j => hrP_lt _) (fun j => hrN_lt _)
          Pack4.zero (fun _ => 0) (fun _ => 0) (Pack4.zero_represents B)
        rw [← rp0, ← rn0] at h0rep
        obtain ⟨p1P, p1N, h1rep, h1sum⟩ := hfb 24 24
          (fun j => rP ⟨j.1 + 24, by omega⟩) (fun j => rN ⟨j.1 + 24, by omega⟩)
          (fun j => hrP_lt _) (fun j => hrN_lt _) _ p0P p0N h0rep
        rw [← rp1, ← rn1] at h1rep
        obtain ⟨p2P, p2N, h2rep, h2sum⟩ := hfb 24 48
          (fun j => rP ⟨j.1 + 48, by omega⟩) (fun j => rN ⟨j.1 + 48, by omega⟩)
          (fun j => hrP_lt _) (fun j => hrN_lt _) _ p1P p1N h1rep
        rw [← rp2, ← rn2] at h2rep
        obtain ⟨p3P, p3N, h3rep, h3sum⟩ := hfb 24 72
          (fun j => rP ⟨j.1 + 72, by omega⟩) (fun j => rN ⟨j.1 + 72, by omega⟩)
          (fun j => hrP_lt _) (fun j => hrN_lt _) _ p2P p2N h2rep
        rw [← rp3, ← rn3] at h3rep
        refine ⟨p3P, p3N, h3rep, ?_⟩
        rw [h3sum, h2sum, h1sum, h0sum]
        have hz0 : ∑ c : Fin N, ((((0 : ℕ) : ℤ) : ℂ) - (((0 : ℕ) : ℤ) : ℂ)) • T c = 0 := by simp
        rw [hz0, zero_add]
        -- Combine the 4 buckets of 24 into ∑ k : Fin 96
        let F96 : Fin 96 → Matrix ι ι ℂ := fun k =>
          if k.1 < N ∧ aIdx ≤ k.1 then G k.1 (rP k) (rN k) else 0
        have hcomb :
            ((∑ j : Fin 24, if 0 + j.1 < N ∧ aIdx ≤ 0 + j.1 then G (0 + j.1) (rP ⟨j.1, by omega⟩) (rN ⟨j.1, by omega⟩) else 0) +
             (∑ j : Fin 24, if 24 + j.1 < N ∧ aIdx ≤ 24 + j.1 then G (24 + j.1) (rP ⟨j.1 + 24, by omega⟩) (rN ⟨j.1 + 24, by omega⟩) else 0)) +
            (∑ j : Fin 24, if 48 + j.1 < N ∧ aIdx ≤ 48 + j.1 then G (48 + j.1) (rP ⟨j.1 + 48, by omega⟩) (rN ⟨j.1 + 48, by omega⟩) else 0) +
            (∑ j : Fin 24, if 72 + j.1 < N ∧ aIdx ≤ 72 + j.1 then G (72 + j.1) (rP ⟨j.1 + 72, by omega⟩) (rN ⟨j.1 + 72, by omega⟩) else 0) =
            ∑ k : Fin 96, F96 k := by
          have h96 : ∑ k : Fin 96, F96 k =
              ((∑ j : Fin 24, F96 ⟨j.1, by omega⟩) + (∑ j : Fin 24, F96 ⟨j.1 + 24, by omega⟩)) +
              (∑ j : Fin 24, F96 ⟨j.1 + 48, by omega⟩) + (∑ j : Fin 24, F96 ⟨j.1 + 72, by omega⟩) := by
            have h1 := Fin.sum_univ_add (a := 72) (b := 24) (f := F96)
            have h2 := Fin.sum_univ_add (a := 48) (b := 24) (f := fun k : Fin 72 => F96 ⟨k.1, by omega⟩)
            have h3 := Fin.sum_univ_add (a := 24) (b := 24) (f := fun k : Fin 48 => F96 ⟨k.1, by omega⟩)
            rw [h1]
            refine congrArg₂ (· + ·) ?_ ?_
            · change ∑ i : Fin 72, F96 ⟨i.1, by omega⟩ = _
              rw [h2]
              refine congrArg₂ (· + ·) ?_ ?_
              · change ∑ i : Fin 48, F96 ⟨i.1, by omega⟩ = _
                rw [h3]
                refine congrArg₂ (· + ·) rfl ?_
                refine Finset.sum_congr rfl fun j _ => by congr 1; ext; simp [Fin.natAdd]; omega
              · refine Finset.sum_congr rfl fun j _ => by congr 1; ext; simp [Fin.natAdd]; omega
            · refine Finset.sum_congr rfl fun j _ => by congr 1; ext; simp [Fin.natAdd]; omega
          rw [h96]
          refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
          · refine Finset.sum_congr rfl fun j _ => by simp [F96]
          · refine Finset.sum_congr rfl fun j _ => by simp [F96, Nat.add_comm]
          · refine Finset.sum_congr rfl fun j _ => by simp [F96, Nat.add_comm]
          · refine Finset.sum_congr rfl fun j _ => by simp [F96, Nat.add_comm]
        rw [hcomb]
        simp only [rowMat, dif_pos ha]
        rw [← Finset.sum_filter_of_ne (p := fun k : Fin 96 => k.1 < N)]
        · refine Finset.sum_bij (fun (k : Fin 96) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin N))
            (fun _ _ => Finset.mem_univ _)
            (fun k1 _ k2 _ h => Fin.ext (congr_arg (Fin.val (n := N)) h))
            (fun b _ => ⟨⟨b.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩, Fin.ext rfl⟩)
            (fun k hk => ?_)
          have hkb : k.1 < N := (Finset.mem_filter.mp hk).2
          dsimp only [F96]
          by_cases hab : aIdx ≤ k.1
          · rw [if_pos ⟨hkb, hab⟩, if_pos hab]
            simp only [G, dif_pos hkb]
            have hge := hrget k.1 hkb hab
            have hk_eq : (⟨k.1, by omega⟩ : Fin 96) = k := Fin.ext rfl
            rw [hk_eq] at hge
            rw [hge]
          · rw [if_neg (fun h => hab h.2), if_neg hab]
        · intro k _ hne
          by_contra hnot
          exact hne (by simp [F96, hnot])
  obtain ⟨fP, fN, hrep, hmain0⟩ :=
    sumRangePack4_spec B hN T _ rowMat (fun i hi => by simp [rowMat, dif_neg (by omega : ¬ i < N)]) hrow_a rDepth 0 hok
  let H : Matrix ι ι ℂ := ((intScale : ℚ) : ℂ) •
    ∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c
  have hH_eq : H = ∑ a : Fin N, ∑ b : Fin N,
      (if a.1 ≤ b.1 then
        if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
        else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
      else 0) := by
    have hmain :
        ∑ c : Fin N, (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c =
        ∑ a : Fin N, ∑ b : Fin N,
          (if a.1 ≤ b.1 then
            if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
            else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • intLinComb T (mulTable (adj a) b)
          else 0) := by
      rw [hmain0]
      simp only [zero_add]
      rw [← Finset.sum_filter_of_ne (p := fun k : Fin (2 ^ rDepth) => k.1 < N)]
      · refine Finset.sum_bij (fun (k : Fin (2 ^ rDepth)) hk => (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin N))
          (fun _ _ => Finset.mem_univ _)
          (fun k1 _ k2 _ h => Fin.ext (congr_arg (Fin.val (n := N)) h))
          (fun a _ => ⟨⟨a.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩, Fin.ext rfl⟩)
          (fun k hk => by simp only [rowMat, dif_pos (Finset.mem_filter.mp hk).2])
      · intro k _ hne
        by_contra hnot
        exact hne (by simp only [rowMat, dif_neg hnot])
    dsimp only [H]
    rw [hmain, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a.1 ≤ b.1
    · rw [if_pos hab, if_pos hab]
      by_cases heq : a.1 = b.1
      · rw [if_pos heq, if_pos heq, smul_comm, ← hmul (adj a) b]
      · rw [if_neg heq, if_neg heq, smul_comm, ← hmul (adj a) b]
    · rw [if_neg hab, if_neg hab, smul_zero]
  have hH_conj : Hᴴ = ((intScale : ℚ) : ℂ) •
      ∑ c : Fin N, (((fP ⟨(adj c).1, by omega⟩ : ℤ) - (fN ⟨(adj c).1, by omega⟩ : ℤ)) : ℂ) • T c := by
    dsimp only [H]
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
    have hstarQ : star ((intScale : ℚ) : ℂ) = ((intScale : ℚ) : ℂ) := by simp [Complex.star_def]
    rw [hstarQ]
    congr 1
    have hterm : ∀ c : Fin N,
        ((((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T c)ᴴ =
        (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T (adj c) := by
      intro c
      rw [Matrix.conjTranspose_smul, hadj c]
      have hstarZ : star (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) =
          (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) := by simp [Complex.star_def]
      rw [hstarZ]
    simp_rw [hterm]
    let e : Fin N ≃ Fin N := ⟨adj, adj, hadj_inv, hadj_inv⟩
    exact Fintype.sum_equiv e
      (fun c => (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) : ℂ) • T (adj c))
      (fun c => (((fP ⟨(adj c).1, by omega⟩ : ℤ) - (fN ⟨(adj c).1, by omega⟩ : ℤ)) : ℂ) • T c)
      (fun c => by simp [e, hadj_inv c])
  have hH_add : H + Hᴴ = ((intScale : ℚ) : ℂ) •
      ∑ c : Fin N, ((((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) +
        ((fP ⟨(adj c).1, by omega⟩ : ℤ) - (fN ⟨(adj c).1, by omega⟩ : ℤ))) : ℂ) • T c := by
    rw [hH_conj]
    dsimp only [H]
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← add_smul]
  have hH_add_eq : H + Hᴴ = (2 : ℂ) •
      ∑ a : Fin N, ∑ b : Fin N, ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) := by
    let F : Fin N → Fin N → Matrix ι ι ℂ := fun a b => ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
    have hF_conj : ∀ a b : Fin N, (F a b)ᴴ = F b a := by
      intro a b
      dsimp only [F]
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hadj b, ← hadj a,
        Matrix.conjTranspose_conjTranspose, gramEntryNat_comm gTerms a.1 b.1]
      have hstarZ : star ((gramEntryNat gTerms b.1 a.1 : ℤ) : ℂ) =
          ((gramEntryNat gTerms b.1 a.1 : ℤ) : ℂ) := by simp [Complex.star_def]
      rw [hstarZ]
    have hH_conj2 : Hᴴ = ∑ a : Fin N, ∑ b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then F b a
          else (2 : ℂ) • F b a
        else 0) := by
      rw [hH_eq, Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.conjTranspose_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hab : a.1 ≤ b.1
      · rw [if_pos hab, if_pos hab]
        by_cases heq : a.1 = b.1
        · rw [if_pos heq, if_pos heq]; exact hF_conj a b
        · rw [if_neg heq, if_neg heq]
          have h2 : ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) = (2 : ℂ) • F a b := by
            dsimp only [F]; rw [Int.cast_mul, Int.cast_ofNat, smul_smul]
          rw [h2, Matrix.conjTranspose_smul, hF_conj a b]
          have hstar2 : star (2 : ℂ) = (2 : ℂ) := by simp [Complex.star_def]
          rw [hstar2]
      · rw [if_neg hab, if_neg hab, Matrix.conjTranspose_zero]
    rw [hH_conj2, hH_eq, ← Finset.sum_add_distrib]
    have hsplitL : ∀ a b : Fin N,
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
          else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
        else 0) +
        (if a.1 ≤ b.1 then
          if a.1 = b.1 then F b a
          else (2 : ℂ) • F b a
        else 0) =
        (2 : ℂ) • ((if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) +
          (if a.1 < b.1 then F b a else 0)) := by
      intro a b
      by_cases hab : a.1 ≤ b.1
      · rw [if_pos hab, if_pos hab]
        by_cases heq : a.1 = b.1
        · have hlt : ¬ a.1 < b.1 := by omega
          have hba : b = a := Fin.ext heq.symm
          subst hba
          simp only [heq, ↓reduceIte, hlt, add_zero]
          change F b b + F b b = (2 : ℂ) • F b b
          rw [two_smul]
        · have hlt : a.1 < b.1 := by omega
          rw [if_neg heq, if_neg heq, if_neg heq, if_pos hlt, if_pos hlt, zero_add]
          have h2 : ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) = (2 : ℂ) • F a b := by
            dsimp only [F]; rw [Int.cast_mul, Int.cast_ofNat, smul_smul]
          rw [h2, smul_add]
      · have heq : a.1 ≠ b.1 := by omega
        have hlt : ¬ a.1 < b.1 := by omega
        simp [hab, heq, hlt]
    have hinner_add : ∀ a : Fin N,
        (∑ b : Fin N,
          if a.1 ≤ b.1 then
            if a.1 = b.1 then ((gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
            else ((2 * gramEntryNat gTerms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b)
          else 0) +
        (∑ b : Fin N,
          if a.1 ≤ b.1 then
            if a.1 = b.1 then F b a
            else (2 : ℂ) • F b a
          else 0) =
        (2 : ℂ) • ∑ b : Fin N,
          ((if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) +
            (if a.1 < b.1 then F b a else 0)) := by
      intro a
      rw [← Finset.sum_add_distrib, Finset.smul_sum]
      exact Finset.sum_congr rfl fun b _ => hsplitL a b
    simp_rw [hinner_add]
    rw [← Finset.smul_sum]
    congr 1
    simp_rw [Finset.sum_add_distrib]
    have hsplitR : ∀ a b : Fin N,
        F a b = (if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) + (if b.1 < a.1 then F a b else 0) := by
      intro a b
      rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
      · have hne : a.1 ≠ b.1 := by omega
        have hngt : ¬ b.1 < a.1 := by omega
        simp [hlt, hne, hngt]
      · have hnlt : ¬ a.1 < b.1 := by omega
        have hngt : ¬ b.1 < a.1 := by omega
        simp [heq, hnlt, hngt]
      · have hne : a.1 ≠ b.1 := by omega
        have hnlt : ¬ a.1 < b.1 := by omega
        simp [hgt, hne, hnlt]
    have hR : ∑ a : Fin N, ∑ b : Fin N, F a b =
        ((∑ a : Fin N, ∑ b : Fin N, if a.1 = b.1 then F a b else 0) +
         ∑ a : Fin N, ∑ b : Fin N, if a.1 < b.1 then F a b else 0) +
        (∑ a : Fin N, ∑ b : Fin N, if b.1 < a.1 then F a b else 0) := by
      calc ∑ a : Fin N, ∑ b : Fin N, F a b
          = ∑ a : Fin N, ∑ b : Fin N,
              ((if a.1 = b.1 then F a b else 0) + (if a.1 < b.1 then F a b else 0) +
               (if b.1 < a.1 then F a b else 0)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplitR a b
        _ = _ := by simp_rw [Finset.sum_add_distrib]
    change ((∑ a : Fin N, ∑ b : Fin N, if a.1 = b.1 then F a b else 0) +
         ∑ a : Fin N, ∑ b : Fin N, if a.1 < b.1 then F a b else 0) +
        (∑ a : Fin N, ∑ b : Fin N, if a.1 < b.1 then F b a else 0) = ∑ a : Fin N, ∑ b : Fin N, F a b
    rw [hR]
    congr 1
    rw [Finset.sum_comm]
  have hgram_eq : ∀ terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)),
      ∑ a : Fin N, ∑ b : Fin N, ((gramEntryNat terms a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) =
      terms.foldr (fun (w, vP, vN) acc =>
        let A : Matrix ι ι ℂ := ∑ c : Fin N, ((natPairCoeff vP vN c.1 : ℤ) : ℂ) • T c
        ((w : ℕ) : ℂ) • (Aᴴ * A) + acc) 0 := by
    intro terms
    induction terms with
    | nil => simp [gramEntryNat]
    | cons t rest ih =>
      rcases t with ⟨w, vP, vN⟩
      simp only [List.foldr_cons]
      have hstep : ∀ a b : Fin N,
          ((gramEntryNat ((w, vP, vN) :: rest) a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) =
          (((w : ℕ) : ℂ) * ((natPairCoeff vP vN a.1 : ℤ) : ℂ) * ((natPairCoeff vP vN b.1 : ℤ) : ℂ)) • (T (adj a) * T b) +
          ((gramEntryNat rest a.1 b.1 : ℤ) : ℂ) • (T (adj a) * T b) := by
        intro a b
        rw [gramEntryNat_cons, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_natCast, add_smul]
      simp_rw [hstep, Finset.sum_add_distrib]
      rw [ih]
      congr 1
      let A : Matrix ι ι ℂ := ∑ c : Fin N, ((natPairCoeff vP vN c.1 : ℤ) : ℂ) • T c
      have hA_conj : Aᴴ = ∑ a : Fin N, ((natPairCoeff vP vN a.1 : ℤ) : ℂ) • T (adj a) := by
        dsimp only [A]
        rw [Matrix.conjTranspose_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.conjTranspose_smul, hadj a]
        have hstar : star ((natPairCoeff vP vN a.1 : ℤ) : ℂ) = ((natPairCoeff vP vN a.1 : ℤ) : ℂ) := by
          simp [Complex.star_def]
        rw [hstar]
      rw [hA_conj, Finset.sum_mul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, mul_assoc]
  have hpsd : ∀ terms : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)),
      (terms.foldr (fun (w, vP, vN) acc =>
        let A : Matrix ι ι ℂ := ∑ c : Fin N, ((natPairCoeff vP vN c.1 : ℤ) : ℂ) • T c
        ((w : ℕ) : ℂ) • (Aᴴ * A) + acc) 0).PosSemidef := by
    intro terms
    induction terms with
    | nil => exact Matrix.PosSemidef.zero
    | cons t rest ih =>
      rcases t with ⟨w, vP, vN⟩
      simp only [List.foldr_cons]
      have hwc : (0 : ℂ) ≤ ((w : ℕ) : ℂ) := by
        rw [Complex.le_def]; exact ⟨by exact_mod_cast Nat.zero_le w, by simp⟩
      exact ((Matrix.posSemidef_conjTranspose_mul_self _).smul hwc).add ih
  refine ⟨fP, fN, _, hrep, hpsd gTerms, ?_⟩
  rw [← hH_add, hH_add_eq, hgram_eq gTerms]

/-! ### 4. Pre-Splitting `Fin N × ℤ` Terms & Final Certificate Verification -/

private def splitIntVecAux {N : ℕ} :
    List (Fin N × ℤ) → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ) × List (ℕ × ℕ)
  | [], accP, accN => (accP, accN)
  | (a, na) :: rest, accP, accN =>
    match na with
    | .ofNat 0 => splitIntVecAux rest accP accN
    | .ofNat (m + 1) => forceNat a.1 fun ai => splitIntVecAux rest ((ai, Nat.add m 1) :: accP) accN
    | .negSucc m => forceNat a.1 fun ai => splitIntVecAux rest accP ((ai, Nat.add m 1) :: accN)

private lemma splitIntVecAux_bnd {N : ℕ} (v : List (Fin N × ℤ))
    (accP accN : List (ℕ × ℕ))
    (hP : ∀ p ∈ accP, p.1 < N) (hN : ∀ p ∈ accN, p.1 < N) :
    (∀ p ∈ (splitIntVecAux v accP accN).1, p.1 < N) ∧
    (∀ p ∈ (splitIntVecAux v accP accN).2, p.1 < N) := by
  induction v generalizing accP accN with
  | nil => exact ⟨hP, hN⟩
  | cons x rest ih =>
    rcases x with ⟨a, na⟩
    cases na with
    | ofNat m =>
      cases m with
      | zero => exact ih accP accN hP hN
      | succ m =>
        simp only [splitIntVecAux, forceNat_eq]
        exact ih _ accN (fun p hp => by
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact a.2
          · exact hP p hp') hN
    | negSucc m =>
      simp only [splitIntVecAux, forceNat_eq]
      exact ih accP _ hP (fun p hp => by
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact a.2
        · exact hN p hp')

private def splitAllTermsAux {N : ℕ} :
    List (ℕ × List (Fin N × ℤ)) →
    List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)) →
    List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ))
  | [], acc => acc
  | (w, v) :: rest, acc =>
    match Nat.beq w 0 with
    | true => splitAllTermsAux rest acc
    | false =>
      match splitIntVecAux v [] [] with
      | (vP, vN) => splitAllTermsAux rest ((w, vP, vN) :: acc)

private lemma splitAllTermsAux_bnd {N : ℕ} (terms : List (ℕ × List (Fin N × ℤ)))
    (acc : List (ℕ × List (ℕ × ℕ) × List (ℕ × ℕ)))
    (hacc : ∀ t ∈ acc, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N)) :
    ∀ t ∈ splitAllTermsAux terms acc, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N) := by
  induction terms generalizing acc with
  | nil => exact hacc
  | cons x rest ih =>
    rcases x with ⟨w, v⟩
    simp only [splitAllTermsAux]
    cases Nat.beq w 0 with
    | true => exact ih acc hacc
    | false =>
      have hsp := splitIntVecAux_bnd v [] [] (by simp) (by simp)
      exact ih _ (fun t ht => by
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hsp
        · exact hacc t ht')

/-- Pure-`Nat` leaf equality check for `((p1 - n1) + (p2 - n2)) * q.2 = q.1 * ds2`. -/
private def checkLeafNat (sp sn ds2 : ℕ) (q : ℤ × ℕ) : Bool :=
  match q.1 with
  | .ofNat tPos =>
    Nat.beq (Nat.mul sp q.2) (Nat.add (Nat.mul sn q.2) (Nat.mul tPos ds2))
  | .negSucc k =>
    Nat.beq (Nat.add (Nat.mul sp q.2) (Nat.mul (Nat.add k 1) ds2)) (Nat.mul sn q.2)

private lemma checkLeafNat_eq (p1 n1 p2 n2 ds2 : ℕ) (q : ℤ × ℕ)
    (h : checkLeafNat (Nat.add p1 p2) (Nat.add n1 n2) ds2 q = true) :
    (((p1 : ℤ) - (n1 : ℤ)) + ((p2 : ℤ) - (n2 : ℤ))) * (q.2 : ℤ) = q.1 * (ds2 : ℤ) := by
  unfold checkLeafNat at h
  cases hq : q.1 with
  | ofNat tPos =>
    rw [hq] at h
    have heq := Nat.beq_eq.mp h
    have heqZ : (((Nat.mul (Nat.add p1 p2) q.2 : ℕ) : ℤ)) =
        (((Nat.add (Nat.mul (Nat.add n1 n2) q.2) (Nat.mul tPos ds2) : ℕ) : ℤ)) :=
      congr_arg (fun x : ℕ => (x : ℤ)) heq
    change ((((p1 + p2) * q.2 : ℕ) : ℤ)) = ((((n1 + n2) * q.2 + tPos * ds2 : ℕ) : ℤ)) at heqZ
    push_cast at heqZ
    simp only [Int.ofNat_eq_natCast]
    linarith
  | negSucc k =>
    rw [hq] at h
    have heq := Nat.beq_eq.mp h
    have heqZ : (((Nat.add (Nat.mul (Nat.add p1 p2) q.2) (Nat.mul (Nat.add k 1) ds2) : ℕ) : ℤ)) =
        (((Nat.mul (Nat.add n1 n2) q.2 : ℕ) : ℤ)) :=
      congr_arg (fun x : ℕ => (x : ℤ)) heq
    change ((((p1 + p2) * q.2 + (k + 1) * ds2 : ℕ) : ℤ)) = ((((n1 + n2) * q.2 : ℕ) : ℤ)) at heqZ
    push_cast at heqZ
    rw [Int.negSucc_eq]
    push_cast
    linarith

private def checkSymPack4Aux {N : ℕ} (pow : Pow24) (B : ℕ) (adj : Fin N → Fin N) (ds2 : ℕ)
    (targetND : Fin N → ℤ × ℕ) (pk : Pack4) : ℕ → Bool
  | 0 => true
  | c + 1 =>
    if hc : c < N then
      match pk.getPN pow B c, pk.getPN pow B (adj ⟨c, hc⟩).1 with
      | (p1, n1), (p2, n2) =>
        checkLeafNat (Nat.add p1 p2) (Nat.add n1 n2) ds2 (targetND ⟨c, hc⟩) &&
        checkSymPack4Aux pow B adj ds2 targetND pk c
    else checkSymPack4Aux pow B adj ds2 targetND pk c

private lemma checkSymPack4Aux_eq_true {N : ℕ} (pow : Pow24) (B : ℕ) (adj : Fin N → Fin N)
    (ds2 : ℕ) (targetND : Fin N → ℤ × ℕ) (pk : Pack4) :
    ∀ (k : ℕ), checkSymPack4Aux pow B adj ds2 targetND pk k = true →
      ∀ (c : Fin N), c.1 < k →
        checkLeafNat
          (Nat.add (pk.getPN pow B c.1).1 (pk.getPN pow B (adj c).1).1)
          (Nat.add (pk.getPN pow B c.1).2 (pk.getPN pow B (adj c).1).2)
          ds2 (targetND c) = true := by
  intro k
  induction k with
  | zero => intro _ c hc; omega
  | succ k ih =>
    intro h c hc
    unfold checkSymPack4Aux at h
    by_cases hck : c.1 = k
    · have hkN : k < N := hck ▸ c.2
      rw [dif_pos hkN] at h
      cases hp1 : pk.getPN pow B k with
      | mk p1 n1 =>
        cases hp2 : pk.getPN pow B (adj ⟨k, hkN⟩).1 with
        | mk p2 n2 =>
          rw [hp1, hp2] at h
          have hand := (Bool.and_eq_true _ _).mp h
          have hceq : (⟨k, hkN⟩ : Fin N) = c := Fin.ext hck.symm
          rw [← hceq, hp1, hp2]
          exact hand.1
    · have hlt : c.1 < k := by omega
      by_cases hkN : k < N
      · rw [dif_pos hkN] at h
        cases hp1 : pk.getPN pow B k with
        | mk p1 n1 =>
          cases hp2 : pk.getPN pow B (adj ⟨k, hkN⟩).1 with
          | mk p2 n2 =>
            rw [hp1, hp2] at h
            exact ih ((Bool.and_eq_true _ _).mp h).2 c hlt
      · rw [dif_neg hkN] at h
        exact ih h c hlt

private def packBaseSmall : ℕ := Nat.pow 2 192

private def packBaseMed : ℕ := Nat.pow (Nat.pow 2 192) 3

private def choosePackBase (commonDen : ℕ) : ℕ :=
  match Nat.ble commonDen (Nat.pow 2 128) with
  | true => packBaseSmall
  | false =>
    match Nat.ble commonDen (Nat.pow 2 448) with
    | true => packBaseMed
    | false => packBase

private lemma choosePackBase_pos (d : ℕ) : 0 < choosePackBase d := by
  unfold choosePackBase
  cases Nat.ble d (Nat.pow 2 128) with
  | true => unfold packBaseSmall; exact Nat.pow_pos (by omega)
  | false =>
    cases Nat.ble d (Nat.pow 2 448) with
    | true => unfold packBaseMed; exact Nat.pow_pos (Nat.pow_pos (by omega))
    | false => exact packBase_pos

/-- Single-pass pure-`Nat` adaptive-base (`2^192` / `2^576` / `2^1152`) 4-bucket GMP-packed
SOS certificate checker using Gram-matrix collapse, Hermitian half-sum, factored-scalar
`mulTable` row packing, and strict `Nat` forcing (covers all `N ≤ 96`). -/
def checkScaledIntSOS {N : ℕ} (adj : Fin N → Fin N)
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (commonDen scaleDen : ℕ)
    (scaledTerms : List (ℕ × List (Fin N × ℤ)))
    (targetND : Fin N → ℤ × ℕ) : Bool :=
  match Nat.ble N 96 with
  | false => false
  | true =>
    match Nat.beq commonDen 0 with
    | true => false
    | false =>
      let rDepth := match Nat.ble N 64 with | true => 6 | false => 7
      forceNat (choosePackBase commonDen) fun B =>
      forceNat (Nat.sub B 1) fun Bsub1 =>
      forceNat (Nat.mul 2 (Nat.mul commonDen scaleDen)) fun ds2 =>
      forcePow24 (mkPow24 B) fun pow =>
        match splitAllTermsAux scaledTerms [] with
        | [] =>
          match gramSOSPack4 rDepth pow B Bsub1 adj mulTable [] with
          | (false, _) => false
          | (true, pk) =>
            forcePack4 pk fun pk =>
            match Nat.ble pk.totP Bsub1 with
            | false => false
            | true =>
              match Nat.ble pk.totN Bsub1 with
              | false => false
              | true => checkSymPack4Aux pow B adj ds2 targetND pk N
        | t :: rest =>
          match gramSOSPack4 rDepth pow B Bsub1 adj mulTable (t :: rest) with
          | (false, _) => false
          | (true, pk) =>
            forcePack4 pk fun pk =>
            match Nat.ble pk.totP Bsub1 with
            | false => false
            | true =>
              match Nat.ble pk.totN Bsub1 with
              | false => false
              | true => checkSymPack4Aux pow B adj ds2 targetND pk N

/-- **Pure-Nat GMP 4-Bucket Packed Gram-Collapsed SOS Positivity Theorem**:
Eliminates all `Int` and `ℚ` arithmetic, tree-allocation overhead, and per-entry big-scalar
multiplications from the SOS kernel check while preserving the exact public interface. -/
theorem linComb_posSemidef_of_scaledIntSOS {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Fin N → Matrix ι ι ℂ) (adj : Fin N → Fin N) (hadj_inv : ∀ c : Fin N, adj (adj c) = c)
    (intScale : ℚ)
    (scaleDen : ℕ) (hS : 0 < scaleDen) (hScale : intScale = 1 / (scaleDen : ℚ))
    (mulTable : Fin N → Fin N → List (Fin N × ℤ))
    (hadj : ∀ a : Fin N, (T a)ᴴ = T (adj a))
    (hmul : ∀ a b : Fin N, T a * T b = ((intScale : ℚ) : ℂ) • intLinComb T (mulTable a b))
    (commonDen : ℕ) (hD : 0 < commonDen)
    (scaledTerms : List (ℕ × List (Fin N × ℤ)))
    (targetND : Fin N → ℤ × ℕ)
    (hden_pos : ∀ c : Fin N, 0 < (targetND c).2)
    (target : Fin N → ℚ)
    (htarget : ∀ c : Fin N, target c = ((targetND c).1 : ℚ) / ((targetND c).2 : ℚ))
    (hmatch : checkScaledIntSOS adj mulTable commonDen scaleDen scaledTerms targetND = true) :
    (∑ c : Fin N, ((target c : ℚ) : ℂ) • T c).PosSemidef := by
  cases hN : Nat.ble N 96 with
  | false =>
    unfold checkScaledIntSOS at hmatch
    rw [hN] at hmatch
    exact absurd hmatch Bool.false_ne_true
  | true =>
    have hN_le : N ≤ 96 := Nat.ble_eq.mp hN
    have hD0 : Nat.beq commonDen 0 = false := by
      cases h : Nat.beq commonDen 0 with
      | false => rfl
      | true => have := Nat.beq_eq.mp h; omega
    let rDepth := match Nat.ble N 64 with | true => 6 | false => 7
    have hN_r : N ≤ 2 ^ rDepth := by
      dsimp only [rDepth]
      cases h64 : Nat.ble N 64 with
      | true => dsimp only; have := Nat.ble_eq.mp h64; omega
      | false => dsimp only; omega
    let gTerms := splitAllTermsAux scaledTerms []
    have hg_bnd : ∀ t ∈ gTerms, (∀ p ∈ t.2.1, p.1 < N) ∧ (∀ p ∈ t.2.2, p.1 < N) :=
      splitAllTermsAux_bnd scaledTerms [] (by simp)
    let B := choosePackBase commonDen
    have hB : 0 < B := choosePackBase_pos commonDen
    have hres :
        (gramSOSPack4 rDepth (mkPow24 B) B (B - 1) adj mulTable gTerms).1 = true ∧
        (gramSOSPack4 rDepth (mkPow24 B) B (B - 1) adj mulTable gTerms).2.totP < B ∧
        (gramSOSPack4 rDepth (mkPow24 B) B (B - 1) adj mulTable gTerms).2.totN < B ∧
        checkSymPack4Aux (mkPow24 B) B adj (Nat.mul 2 (Nat.mul commonDen scaleDen)) targetND
          (gramSOSPack4 rDepth (mkPow24 B) B (B - 1) adj mulTable gTerms).2 N = true := by
      unfold checkScaledIntSOS at hmatch
      rw [hN, hD0] at hmatch
      simp only [forceNat_eq, forcePow24_eq, forcePack4_eq, nat_sub_eq] at hmatch
      have hbody :
          (match gramSOSPack4 rDepth (mkPow24 B) B (B - 1) adj mulTable gTerms with
          | (false, _) => false
          | (true, pk) =>
            match Nat.ble pk.totP (B - 1) with
            | false => false
            | true =>
              match Nat.ble pk.totN (B - 1) with
              | false => false
              | true => checkSymPack4Aux (mkPow24 B) B adj (Nat.mul 2 (Nat.mul commonDen scaleDen)) targetND pk N) = true := by
        cases hg : splitAllTermsAux scaledTerms [] with
        | nil => rw [hg] at hmatch; simpa only [gTerms, rDepth, B, hg] using hmatch
        | cons t rest => rw [hg] at hmatch; simpa only [gTerms, rDepth, B, hg] using hmatch
      cases hgram : gramSOSPack4 rDepth (mkPow24 B) B (B - 1) adj mulTable gTerms with
      | mk ok pk =>
        rw [hgram] at hbody
        cases ok with
        | false => exact absurd hbody Bool.false_ne_true
        | true =>
          dsimp only at hbody
          cases htp : Nat.ble pk.totP (B - 1) with
          | false => rw [htp] at hbody; exact absurd hbody Bool.false_ne_true
          | true =>
            rw [htp] at hbody
            dsimp only at hbody
            cases htn : Nat.ble pk.totN (B - 1) with
            | false => rw [htn] at hbody; exact absurd hbody Bool.false_ne_true
            | true =>
              rw [htn] at hbody
              dsimp only at hbody
              exact ⟨rfl, by dsimp only; have := Nat.ble_eq.mp htp; omega, by dsimp only; have := Nat.ble_eq.mp htn; omega, hbody⟩
    rcases hres with ⟨hok, htp_lt, htn_lt, hsym⟩
    obtain ⟨fP, fN, P, hrep, hP, hsum⟩ :=
      gramSOSPack4_spec rDepth hN_le hN_r B hB T adj hadj_inv intScale mulTable hadj hmul gTerms hg_bnd hok
    have hmatch' : ∀ c : Fin N,
        (((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) +
          ((fP ⟨(adj c).1, by omega⟩ : ℤ) - (fN ⟨(adj c).1, by omega⟩ : ℤ))) * ((targetND c).2 : ℤ) =
        (targetND c).1 * ((2 * commonDen * scaleDen : ℕ) : ℤ) := by
      intro c
      have hleaf := checkSymPack4Aux_eq_true (mkPow24 B) B adj
        (Nat.mul 2 (Nat.mul commonDen scaleDen)) targetND _ N hsym c c.2
      rw [Pack4.getPN_eq B hB _ fP fN hrep htp_lt htn_lt c.1 (by omega),
          Pack4.getPN_eq B hB _ fP fN hrep htp_lt htn_lt (adj c).1 (by omega)] at hleaf
      have heq := checkLeafNat_eq _ _ _ _ _ _ hleaf
      have hds : Nat.mul 2 (Nat.mul commonDen scaleDen) = 2 * commonDen * scaleDen := by
        change 2 * (commonDen * scaleDen) = 2 * commonDen * scaleDen; ring
      rw [hds] at heq
      exact heq
    let inv2D : ℂ := (((1 : ℚ) / (2 * (commonDen : ℚ)) : ℚ) : ℂ)
    have hinvD_nn : (0 : ℂ) ≤ (((1 : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) := by
      rw [Complex.le_def]
      refine ⟨?_, by simp⟩
      simp only [Complex.ratCast_re]
      exact_mod_cast div_nonneg (by norm_num : (0 : ℚ) ≤ 1) (Nat.cast_nonneg commonDen)
    have heq : ∑ c : Fin N, ((target c : ℚ) : ℂ) • T c = (((1 : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) • P := by
      have h2eq : inv2D • ((2 : ℂ) • P) = (((1 : ℚ) / (commonDen : ℚ) : ℚ) : ℂ) • P := by
        rw [smul_smul]; congr 1; simp only [inv2D]; push_cast; ring
      rw [← h2eq, ← hsum, smul_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_smul]
      congr 1
      have hq : target c = (1 / ((2 * commonDen * scaleDen : ℕ) : ℚ)) *
          ((((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) +
            ((fP ⟨(adj c).1, by omega⟩ : ℤ) - (fN ⟨(adj c).1, by omega⟩ : ℤ)) : ℤ) : ℚ) := by
        have hden : ((targetND c).2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hden_pos c).ne'
        have hDS : ((2 * commonDen * scaleDen : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) hD.ne') hS.ne')
        have hm : ((((fP ⟨c.1, by omega⟩ : ℤ) - (fN ⟨c.1, by omega⟩ : ℤ)) +
              ((fP ⟨(adj c).1, by omega⟩ : ℤ) - (fN ⟨(adj c).1, by omega⟩ : ℤ)) : ℤ) : ℚ) * ((targetND c).2 : ℚ) =
            ((targetND c).1 : ℚ) * ((2 * commonDen * scaleDen : ℕ) : ℚ) := by
          exact_mod_cast hmatch' c
        rw [htarget c]
        field_simp
        linarith [hm]
      simp only [inv2D, hScale]
      rw [hq]
      push_cast; ring
    rw [heq]
    exact hP.smul hinvD_nn

end SymPower

end Entanglement
