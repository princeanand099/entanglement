/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerBridge

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace SymPower

/-! ### Channel Evaluation `choiApply (bipartiteChoi (symJL k d l1) (symJM k d hk m1)) |Φ⁺⟩⟨Φ⁺|` -/

private lemma symProjSingle_trace_pos (k d : ℕ) (hd : 0 < d) :
    0 < (symProjSingle k d).trace.re ∧ (symProjSingle k d).trace.im = 0 := by
  have hre : (symProjSingle k d).trace.re =
      ∑ x : Fin k → Fin d, (1 / (Nat.factorial k : ℝ)) *
        ((Finset.univ.filter (fun p : Equiv.Perm (Fin k) => ∀ i : Fin k, x i = x (p i))).card : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, symProjSingle, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul, Complex.re_sum, Complex.mul_re]
    refine Finset.sum_congr rfl fun x _ => ?_
    have him : (1 / (Nat.factorial k : ℂ)).im = 0 := by simp
    have hre1 : (1 / (Nat.factorial k : ℂ)).re = 1 / (Nat.factorial k : ℝ) := by simp
    rw [him, hre1, zero_mul, sub_zero]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
  have him : (symProjSingle k d).trace.im = 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, symProjSingle, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul, Complex.im_sum, Complex.mul_im]
    apply Finset.sum_eq_zero; intro x _
    have h1 : (1 / (Nat.factorial k : ℂ)).im = 0 := by simp
    have h2 : ∑ p : Equiv.Perm (Fin k), (if ∀ i : Fin k, x i = x (p i) then (1 : ℂ) else 0).im = 0 := by
      apply Finset.sum_eq_zero; intro p _; split_ifs <;> simp
    rw [h1, h2, mul_zero, zero_mul, add_zero]
  refine ⟨?_, him⟩
  rw [hre]
  let x0 : Fin k → Fin d := fun _ => ⟨0, hd⟩
  have hterm_pos : (0 : ℝ) < (1 / (Nat.factorial k : ℝ)) *
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin k) => ∀ i : Fin k, x0 i = x0 (p i))).card : ℝ) := by
    have hcard : (Finset.univ.filter (fun p : Equiv.Perm (Fin k) => ∀ i : Fin k, x0 i = x0 (p i))).card =
        Nat.factorial k := by
      have : Finset.univ.filter (fun p : Equiv.Perm (Fin k) => ∀ i : Fin k, x0 i = x0 (p i)) = Finset.univ := by
        ext p; simp [x0]
      rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hcard]
    have hne : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [one_div_mul_cancel hne]; norm_num
  exact lt_of_lt_of_le hterm_pos (Finset.single_le_sum
    (f := fun x : Fin k → Fin d => (1 / (Nat.factorial k : ℝ)) *
      ((Finset.univ.filter (fun p : Equiv.Perm (Fin k) => ∀ i : Fin k, x i = x (p i))).card : ℝ))
    (fun x _ => by positivity) (Finset.mem_univ x0))

/-- Same-orbit relation for a permutation `p : Equiv.Perm (Fin k)`. -/
private def sameOrbit {k : ℕ} (p : Equiv.Perm (Fin k)) (u v : Fin k) : Prop :=
  ∃ m : ℕ, (p ^ m) u = v

private lemma sameOrbit_refl {k : ℕ} (p : Equiv.Perm (Fin k)) (u : Fin k) : sameOrbit p u u :=
  ⟨0, rfl⟩

private lemma sameOrbit_trans {k : ℕ} (p : Equiv.Perm (Fin k)) {u v w : Fin k}
    (h1 : sameOrbit p u v) (h2 : sameOrbit p v w) : sameOrbit p u w := by
  rcases h1 with ⟨m1, rfl⟩; rcases h2 with ⟨m2, rfl⟩
  exact ⟨m2 + m1, by rw [pow_add]; rfl⟩

private lemma sameOrbit_symm {k : ℕ} (p : Equiv.Perm (Fin k)) {u v : Fin k}
    (h : sameOrbit p u v) : sameOrbit p v u := by
  rcases h with ⟨m, rfl⟩
  have hord : 0 < orderOf p := orderOf_pos p
  let r := orderOf p - m % orderOf p
  refine ⟨r, ?_⟩
  have hpow : p ^ (r + m % orderOf p) = 1 := by
    have : r + m % orderOf p = orderOf p := Nat.sub_add_cancel (Nat.mod_lt m hord).le
    rw [this, pow_orderOf_eq_one]
  have hmod : p ^ m = p ^ (m % orderOf p) := by
    conv_lhs => rw [← Nat.div_add_mod m (orderOf p)]
    rw [pow_add, pow_mul, pow_orderOf_eq_one, one_pow, one_mul]
  rw [hmod]
  change (p ^ r * p ^ (m % orderOf p)) u = u
  rw [← pow_add, hpow]; rfl

private lemma sameOrbit_swap_iff {k : ℕ} (p : Equiv.Perm (Fin k)) {u v : Fin k} (huv : u ≠ v) :
    sameOrbit (Equiv.swap u v * p) u v ↔ ¬ sameOrbit p u v := by
  have hdir : ∀ (p' : Equiv.Perm (Fin k)), sameOrbit p' u v → ¬ sameOrbit (Equiv.swap u v * p') u v := by
    intro p' h
    classical
    let m := Nat.find h
    have hm : (p' ^ m) u = v := Nat.find_spec h
    have hm_pos : 0 < m := by
      by_contra h0; have : m = 0 := by omega
      rw [this] at hm; exact huv hm
    have hlt_ne : ∀ t, 0 < t → t < m → (p' ^ t) u ≠ u ∧ (p' ^ t) u ≠ v := by
      intro t ht0 htm
      refine ⟨fun hu => ?_, fun hv => Nat.find_min h htm hv⟩
      have hsub : (p' ^ (m - t)) u = v := by
        have : (p' ^ (m - t)) ((p' ^ t) u) = (p' ^ m) u := by
          change (p' ^ (m - t) * p' ^ t) u = (p' ^ m) u
          rw [← pow_add, Nat.sub_add_cancel htm.le]
        rw [hu] at this; exact this.trans hm
      exact Nat.find_min h (by omega : m - t < m) hsub
    have hq_lt : ∀ t, t < m → ((Equiv.swap u v * p') ^ t) u = (p' ^ t) u := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hstep : ((Equiv.swap u v * p') ^ (t + 1)) u =
            Equiv.swap u v (p' (((Equiv.swap u v * p') ^ t) u)) := by
          rw [pow_succ']; rfl
        rw [hstep, ih (by omega)]
        have hp' : p' ((p' ^ t) u) = (p' ^ (t + 1)) u := by rw [pow_succ']; rfl
        rw [hp']
        have hne := hlt_ne (t + 1) (by omega) ht
        exact Equiv.swap_apply_of_ne_of_ne hne.1 hne.2
    have hq_m : ((Equiv.swap u v * p') ^ m) u = u := by
      have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm_pos).symm
      rw [h1, pow_succ']
      change Equiv.swap u v (p' (((Equiv.swap u v * p') ^ (m - 1)) u)) = u
      rw [hq_lt (m - 1) (by omega)]
      have hp' : p' ((p' ^ (m - 1)) u) = (p' ^ m) u := by
        conv_rhs => rw [h1, pow_succ']
        rfl
      rw [hp', hm, Equiv.swap_apply_right]
    have hq_mod : ∀ r : ℕ, ((Equiv.swap u v * p') ^ r) u = ((Equiv.swap u v * p') ^ (r % m)) u := by
      intro r
      have hdiv : ∀ c : ℕ, ((Equiv.swap u v * p') ^ (m * c)) u = u := by
        intro c
        induction c with
        | zero => simp
        | succ c ih =>
          rw [Nat.mul_succ, pow_add]
          change ((Equiv.swap u v * p') ^ (m * c)) (((Equiv.swap u v * p') ^ m) u) = u
          rw [hq_m, ih]
      conv_lhs => rw [← Nat.div_add_mod r m]
      rw [pow_add]
      have hcomm : (Equiv.swap u v * p') ^ (m * (r / m)) * (Equiv.swap u v * p') ^ (r % m) =
          (Equiv.swap u v * p') ^ (r % m) * (Equiv.swap u v * p') ^ (m * (r / m)) := by
        rw [← pow_add, ← pow_add, add_comm]
      change ((Equiv.swap u v * p') ^ (m * (r / m)) * (Equiv.swap u v * p') ^ (r % m)) u = _
      rw [hcomm]
      change ((Equiv.swap u v * p') ^ (r % m)) (((Equiv.swap u v * p') ^ (m * (r / m))) u) = _
      rw [hdiv]
    rintro ⟨r, hr⟩
    rw [hq_mod, hq_lt (r % m) (Nat.mod_lt r hm_pos)] at hr
    exact Nat.find_min h (Nat.mod_lt r hm_pos) hr
  constructor
  · intro hq hp; exact hdir p hp hq
  · intro hnp
    by_contra hnq
    classical
    have hex : ∃ t : ℕ, 0 < t ∧ (p ^ t) u = u := ⟨orderOf p, orderOf_pos p, by rw [pow_orderOf_eq_one]; rfl⟩
    let m := Nat.find hex
    have hm := Nat.find_spec hex
    have hlt_ne : ∀ t, 0 < t → t < m → (p ^ t) u ≠ u ∧ (p ^ t) u ≠ v := by
      intro t ht0 htm
      exact ⟨fun hu => Nat.find_min hex htm ⟨ht0, hu⟩, fun hv => hnp ⟨t, hv⟩⟩
    have hq_lt : ∀ t, t < m → ((Equiv.swap u v * p) ^ t) u = (p ^ t) u := by
      intro t ht
      induction t with
      | zero => rfl
      | succ t ih =>
        have hstep : ((Equiv.swap u v * p) ^ (t + 1)) u =
            Equiv.swap u v (p (((Equiv.swap u v * p) ^ t) u)) := by rw [pow_succ']; rfl
        rw [hstep, ih (by omega)]
        have hp' : p ((p ^ t) u) = (p ^ (t + 1)) u := by rw [pow_succ']; rfl
        rw [hp']
        have hne := hlt_ne (t + 1) (by omega) ht
        exact Equiv.swap_apply_of_ne_of_ne hne.1 hne.2
    have hq_m : ((Equiv.swap u v * p) ^ m) u = v := by
      have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm.1).symm
      rw [h1, pow_succ']
      change Equiv.swap u v (p (((Equiv.swap u v * p) ^ (m - 1)) u)) = v
      rw [hq_lt (m - 1) (by omega)]
      have hp' : p ((p ^ (m - 1)) u) = (p ^ m) u := by
        conv_rhs => rw [h1, pow_succ']
        rfl
      rw [hp', hm.2, Equiv.swap_apply_left]
    exact hnq ⟨m, hq_m⟩

/-- Single-coordinate contraction against `symProjSingle k d`. -/
private lemma symProjSingle_singleCoord_trace (k d : ℕ) (hk : 0 < k) (hd : 0 < d) (i j : Fin d) :
    ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
      symProjSingle k d x y *
        (if x ⟨0, hk⟩ = i ∧ y ⟨0, hk⟩ = j ∧ (∀ r : Fin k, r.1 ≠ 0 → x r = y r) then (1 : ℂ) else 0) =
    (if i = j then 1 else 0) * ((symProjSingle k d).trace / (d : ℂ)) := by
  let upd (x : Fin k → Fin d) (c : Fin d) : Fin k → Fin d := fun r => if r = ⟨0, hk⟩ then c else x r
  have hcol : ∀ x : Fin k → Fin d,
      ∑ y : Fin k → Fin d,
        symProjSingle k d x y *
          (if x ⟨0, hk⟩ = i ∧ y ⟨0, hk⟩ = j ∧ (∀ r : Fin k, r.1 ≠ 0 → x r = y r) then (1 : ℂ) else 0) =
      if x ⟨0, hk⟩ = i then symProjSingle k d x (upd x j) else 0 := by
    intro x
    rw [Finset.sum_eq_single (upd x j)]
    · by_cases hx : x ⟨0, hk⟩ = i
      · have hrest : ∀ r : Fin k, r.1 ≠ 0 → x r = upd x j r := by
          intro r hr; have hne : r ≠ ⟨0, hk⟩ := fun h => hr (congr_arg Fin.val h); simp [upd, hne]
        simp [hx, upd, hrest]
      · simp [hx]
    · intro y _ hne
      have hnot : ¬ (x ⟨0, hk⟩ = i ∧ y ⟨0, hk⟩ = j ∧ ∀ r : Fin k, r.1 ≠ 0 → x r = y r) := by
        rintro ⟨_, hy0, hrest⟩; apply hne; funext r
        by_cases hr : r = ⟨0, hk⟩
        · subst hr; simp [upd, hy0]
        · have hr0 : r.1 ≠ 0 := fun h => hr (Fin.ext h); simp [upd, hr, (hrest r hr0).symm]
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hcol]
  by_cases hij : i = j
  · subst hij
    have hdiag : ∀ c : Fin d,
        ∑ x : Fin k → Fin d, (if x ⟨0, hk⟩ = c then symProjSingle k d x (upd x c) else 0) =
        ∑ x : Fin k → Fin d, (if x ⟨0, hk⟩ = i then symProjSingle k d x (upd x i) else 0) := by
      intro c
      let sw : (Fin k → Fin d) ≃ (Fin k → Fin d) :=
        { toFun := fun x r => Equiv.swap c i (x r)
          invFun := fun x r => Equiv.swap c i (x r)
          left_inv := fun x => funext fun r => Equiv.swap_apply_self _ _ _
          right_inv := fun x => funext fun r => Equiv.swap_apply_self _ _ _ }
      refine Fintype.sum_equiv sw _ _ fun x => ?_
      by_cases hx : x ⟨0, hk⟩ = c
      · have hsw : sw x ⟨0, hk⟩ = i := by simp [sw, hx]
        have hupd1 : upd x c = x := funext fun r => by by_cases h : r = ⟨0, hk⟩ <;> simp [upd, h, hx]
        have hupd2 : upd (sw x) i = sw x := funext fun r => by by_cases h : r = ⟨0, hk⟩ <;> simp [upd, h, hsw]
        rw [if_pos hx, if_pos hsw, hupd1, hupd2]
        simp only [symProjSingle, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
        congr 1; refine Finset.sum_congr rfl fun p _ => ?_
        have hiff : (∀ r : Fin k, x r = x (p r)) ↔ (∀ r : Fin k, sw x r = sw x (p r)) :=
          ⟨fun h r => congr_arg (Equiv.swap c i) (h r), fun h r => (Equiv.swap c i).injective (h r)⟩
        by_cases hp : ∀ r : Fin k, x r = x (p r)
        · rw [if_pos hp, if_pos (hiff.mp hp)]
        · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
      · have hsw : sw x ⟨0, hk⟩ ≠ i := fun h => hx ((Equiv.swap c i).injective (by simpa [sw] using h))
        rw [if_neg hx, if_neg hsw]
    have hsum_all : ∑ c : Fin d, ∑ x : Fin k → Fin d,
        (if x ⟨0, hk⟩ = c then symProjSingle k d x (upd x c) else 0) = (symProjSingle k d).trace := by
      rw [Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (x ⟨0, hk⟩)]
      · have hupd : upd x (x ⟨0, hk⟩) = x := funext fun r => by by_cases h : r = ⟨0, hk⟩ <;> simp [upd, h]
        simp [hupd]
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hdiag] at hsum_all
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_all
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
    simp only [↓reduceIte, one_mul]
    rw [← hsum_all, mul_div_cancel_left₀ _ hd_ne]
  · simp only [hij, ↓reduceIte, zero_mul]
    apply Finset.sum_eq_zero; intro x _
    by_cases hx : x ⟨0, hk⟩ = i
    · rw [if_pos hx]
      simp only [symProjSingle, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      suffices h0 : ∑ p : Equiv.Perm (Fin k),
          (if ∀ r : Fin k, x r = upd x j (p r) then (1 : ℂ) else 0) = 0 by rw [h0, mul_zero]
      apply Finset.sum_eq_zero; intro p _
      suffices hnot : ¬ ∀ r : Fin k, x r = upd x j (p r) by simp [hnot]
      intro hp
      have hstep : ∀ m : ℕ, (∀ s, 0 < s → s ≤ m → (p ^ s) ⟨0, hk⟩ ≠ ⟨0, hk⟩) →
            x ((p ^ m) ⟨0, hk⟩) = i := by
        intro m
        induction m with
        | zero => intro _; simpa using hx
        | succ m ih =>
          intro hne
          have hm1 : x ((p ^ m) ⟨0, hk⟩) = i := ih (fun s hs1 hs2 => hne s hs1 (by omega))
          have hpm := hp ((p ^ m) ⟨0, hk⟩)
          have hne' : p ((p ^ m) ⟨0, hk⟩) ≠ ⟨0, hk⟩ := by
            have := hne (m + 1) (by omega) (le_refl _); rwa [pow_succ'] at this
          rw [show p ((p ^ m) ⟨0, hk⟩) = (p ^ (m + 1)) ⟨0, hk⟩ by rw [pow_succ']; rfl] at hpm hne'
          simp only [upd, hne', ↓reduceIte] at hpm
          exact hpm.symm.trans hm1
      classical
      have hex : ∃ m : ℕ, 0 < m ∧ (p ^ m) ⟨0, hk⟩ = ⟨0, hk⟩ :=
        ⟨orderOf p, orderOf_pos p, by rw [pow_orderOf_eq_one]; rfl⟩
      let m := Nat.find hex
      have hm := Nat.find_spec hex
      have hprev : x ((p ^ (m - 1)) ⟨0, hk⟩) = i :=
        hstep (m - 1) (fun s hs1 hs2 => fun heq => Nat.find_min hex (by omega : s < m) ⟨hs1, heq⟩)
      have hlast := hp ((p ^ (m - 1)) ⟨0, hk⟩)
      have hpm : p ((p ^ (m - 1)) ⟨0, hk⟩) = ⟨0, hk⟩ := by
        have h1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm.1).symm
        have : p ((p ^ (m - 1)) ⟨0, hk⟩) = (p ^ m) ⟨0, hk⟩ := by
          conv_rhs => rw [h1, pow_succ']
          rfl
        exact this.trans hm.2
      rw [hpm] at hlast; simp only [upd, ↓reduceIte] at hlast
      exact hij (hprev.symm.trans hlast)
    · rw [if_neg hx]

/-- Two-coordinate contraction against `symProjSingle k d` for `k ≥ 2`. -/
private lemma symProjSingle_twoCoord_trace (k d : ℕ) (hk : 2 ≤ k) (hd : 0 < d) (i0 i1 j0 j1 : Fin d) :
    ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
      symProjSingle k d x y *
        (if x ⟨0, by omega⟩ = i0 ∧ x ⟨1, by omega⟩ = i1 ∧
            y ⟨0, by omega⟩ = j0 ∧ y ⟨1, by omega⟩ = j1 ∧
            (∀ r : Fin k, r.1 ≠ 0 → r.1 ≠ 1 → x r = y r) then (1 : ℂ) else 0) =
    ((if i0 = j0 ∧ i1 = j1 then (1 : ℂ) else 0) + (if i0 = j1 ∧ i1 = j0 then 1 else 0)) *
      ((symProjSingle k d).trace / ((d : ℂ) * ((d : ℂ) + 1))) := by
  let idx0 : Fin k := ⟨0, by omega⟩
  let idx1 : Fin k := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := fun h => by have := congr_arg Fin.val h; dsimp [idx0, idx1] at this; omega
  let upd2 (x : Fin k → Fin d) (c0 c1 : Fin d) : Fin k → Fin d :=
    fun r => if r = idx0 then c0 else if r = idx1 then c1 else x r
  have hcol : ∀ x : Fin k → Fin d,
      ∑ y : Fin k → Fin d,
        symProjSingle k d x y *
          (if x idx0 = i0 ∧ x idx1 = i1 ∧ y idx0 = j0 ∧ y idx1 = j1 ∧
              (∀ r : Fin k, r.1 ≠ 0 → r.1 ≠ 1 → x r = y r) then (1 : ℂ) else 0) =
      if x idx0 = i0 ∧ x idx1 = i1 then symProjSingle k d x (upd2 x j0 j1) else 0 := by
    intro x
    rw [Finset.sum_eq_single (upd2 x j0 j1)]
    · by_cases hx : x idx0 = i0 ∧ x idx1 = i1
      · have hrest : ∀ r : Fin k, r.1 ≠ 0 → r.1 ≠ 1 → x r = upd2 x j0 j1 r := by
          intro r hr0 hr1
          have h1 : r ≠ idx0 := fun h => hr0 (congr_arg Fin.val h)
          have h2 : r ≠ idx1 := fun h => hr1 (congr_arg Fin.val h)
          simp [upd2, h1, h2]
        have hcond : x idx0 = i0 ∧ x idx1 = i1 ∧ upd2 x j0 j1 idx0 = j0 ∧ upd2 x j0 j1 idx1 = j1 ∧
            ∀ r : Fin k, r.1 ≠ 0 → r.1 ≠ 1 → x r = upd2 x j0 j1 r :=
          ⟨hx.1, hx.2, by simp [upd2], by simp [upd2, h01.symm], hrest⟩
        rw [if_pos hx, if_pos hcond, mul_one]
      · rw [if_neg hx, if_neg (fun h => hx ⟨h.1, h.2.1⟩), mul_zero]
    · intro y _ hne
      have hnot : ¬ (x idx0 = i0 ∧ x idx1 = i1 ∧ y idx0 = j0 ∧ y idx1 = j1 ∧
          ∀ r : Fin k, r.1 ≠ 0 → r.1 ≠ 1 → x r = y r) := by
        rintro ⟨_, _, hy0, hy1, hrest⟩; apply hne; funext r
        by_cases h1 : r = idx0
        · subst h1; simp [upd2, hy0]
        · by_cases h2 : r = idx1
          · subst h2; simp [upd2, h01.symm, hy1]
          · have hr0 : r.1 ≠ 0 := fun h => h1 (Fin.ext h)
            have hr1 : r.1 ≠ 1 := fun h => h2 (Fin.ext h)
            simp [upd2, h1, h2, (hrest r hr0 hr1).symm]
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  change ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
    symProjSingle k d x y *
      (if x idx0 = i0 ∧ x idx1 = i1 ∧ y idx0 = j0 ∧ y idx1 = j1 ∧
          (∀ r : Fin k, r.1 ≠ 0 → r.1 ≠ 1 → x r = y r) then (1 : ℂ) else 0) = _
  simp_rw [hcol]
  let f (a b : Fin d) : ℂ :=
    ∑ x : Fin k → Fin d, if x idx0 = a ∧ x idx1 = b then symProjSingle k d x x else 0
  by_cases hcase : (i0 = j0 ∧ i1 = j1) ∨ (i0 = j1 ∧ i1 = j0)
  · have hcount_eq : ∀ a b : Fin d,
        f a b = (1 / (Nat.factorial k : ℂ)) *
          ((Finset.univ.filter (fun px : Equiv.Perm (Fin k) × (Fin k → Fin d) =>
            px.2 idx0 = a ∧ px.2 idx1 = b ∧ ∀ r : Fin k, px.2 r = px.2 (px.1 r))).card : ℂ) := by
      intro a b
      simp only [f, symProjSingle, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      rw [Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x idx0 = a ∧ x idx1 = b
      · rw [if_pos hx]
        congr 1; refine Finset.sum_congr rfl fun p _ => by simp [hx]
      · rw [if_neg hx]
        symm; rw [mul_eq_zero]; right
        apply Finset.sum_eq_zero; intro p _
        have hnot : ¬ (x idx0 = a ∧ x idx1 = b ∧ ∀ r : Fin k, x r = x (p r)) :=
          fun h => hx ⟨h.1, h.2.1⟩
        simp [hnot]
    have hf_same : ∀ a c : Fin d, f a a = f c c := by
      intro a c
      rw [hcount_eq, hcount_eq]; congr 2; norm_cast
      refine Finset.card_bij (fun px _ => (px.1, fun r => Equiv.swap a c (px.2 r))) ?_ ?_ ?_
      · intro ⟨p, x⟩ hpx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpx ⊢
        exact ⟨by simp [hpx.1], by simp [hpx.2.1], fun r => congr_arg (Equiv.swap a c) (hpx.2.2 r)⟩
      · intro ⟨p1, x1⟩ _ ⟨p2, x2⟩ _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext h.1 (funext fun r => (Equiv.swap a c).injective (congr_fun h.2 r))
      · intro ⟨p, x⟩ hpx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hpx
        refine ⟨(p, fun r => Equiv.swap a c (x r)), ?_, by ext <;> simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simp [hpx.1], by simp [hpx.2.1], fun r => congr_arg (Equiv.swap a c) (hpx.2.2 r)⟩
    have hf_double : ∀ a b : Fin d, a ≠ b → f a a = 2 * f a b := by
      intro a b hab
      classical
      rw [hcount_eq, hcount_eq]
      have hcard :
          (Finset.univ.filter (fun px : Equiv.Perm (Fin k) × (Fin k → Fin d) =>
            px.2 idx0 = a ∧ px.2 idx1 = a ∧ ∀ r : Fin k, px.2 r = px.2 (px.1 r))).card =
          2 * (Finset.univ.filter (fun px : Equiv.Perm (Fin k) × (Fin k → Fin d) =>
            px.2 idx0 = a ∧ px.2 idx1 = b ∧ ∀ r : Fin k, px.2 r = px.2 (px.1 r))).card := by
        let S_same := Finset.univ.filter (fun px : Equiv.Perm (Fin k) × (Fin k → Fin d) =>
          px.2 idx0 = a ∧ px.2 idx1 = a ∧ ∀ r : Fin k, px.2 r = px.2 (px.1 r))
        let S_diff := Finset.univ.filter (fun px : Equiv.Perm (Fin k) × (Fin k → Fin d) =>
          px.2 idx0 = a ∧ px.2 idx1 = b ∧ ∀ r : Fin k, px.2 r = px.2 (px.1 r))
        let S1 := S_same.filter (fun px => sameOrbit px.1 idx0 idx1)
        let S2 := S_same.filter (fun px => ¬ sameOrbit px.1 idx0 idx1)
        have hsplit : S_same.card = S1.card + S2.card := by
          symm
          rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
          trans ∑ _px ∈ S_same, 1
          · refine Finset.sum_congr rfl fun px _ => by by_cases h : sameOrbit px.1 idx0 idx1 <;> simp [h]
          · simp
        have h12 : S1.card = S2.card := by
          refine Finset.card_bij (fun px _ => (Equiv.swap idx0 idx1 * px.1, px.2)) ?_ ?_ ?_
          · intro ⟨p, x⟩ hpx
            simp only [S1, S2, S_same, Finset.mem_filter, Finset.mem_univ, true_and] at hpx ⊢
            refine ⟨⟨hpx.1.1, hpx.1.2.1, fun r => ?_⟩, fun h => ((sameOrbit_swap_iff p h01).mp h) hpx.2⟩
            have hxr := hpx.1.2.2 r
            by_cases h0 : p r = idx0
            · simp [Equiv.Perm.mul_apply, h0, hpx.1.1, hpx.1.2.1] at hxr ⊢; exact hxr
            · by_cases h1 : p r = idx1
              · simp [Equiv.Perm.mul_apply, h1, hpx.1.1, hpx.1.2.1] at hxr ⊢; exact hxr
              · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, hxr]
          · intro ⟨p1, x1⟩ _ ⟨p2, x2⟩ _ h
            simp only [Prod.mk.injEq] at h
            exact Prod.ext (mul_left_cancel h.1) h.2
          · intro ⟨p, x⟩ hpx
            simp only [S1, S2, S_same, Finset.mem_filter, Finset.mem_univ, true_and] at hpx
            refine ⟨(Equiv.swap idx0 idx1 * p, x), ?_, by simp [← mul_assoc]⟩
            simp only [S1, S_same, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨⟨hpx.1.1, hpx.1.2.1, fun r => ?_⟩, (sameOrbit_swap_iff p h01).mpr hpx.2⟩
            have hxr := hpx.1.2.2 r
            by_cases h0 : p r = idx0
            · simp [Equiv.Perm.mul_apply, h0, hpx.1.1, hpx.1.2.1] at hxr ⊢; exact hxr
            · by_cases h1 : p r = idx1
              · simp [Equiv.Perm.mul_apply, h1, hpx.1.1, hpx.1.2.1] at hxr ⊢; exact hxr
              · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h0 h1, hxr]
        have h2d : S2.card = S_diff.card := by
          let flipOrb (p : Equiv.Perm (Fin k)) (x : Fin k → Fin d) : Fin k → Fin d :=
            fun r => if sameOrbit p idx1 r then Equiv.swap a b (x r) else x r
          have hflip_inv : ∀ p x, flipOrb p (flipOrb p x) = x := by
            intro p x; funext r; by_cases h : sameOrbit p idx1 r <;> simp [flipOrb, h]
          have hflip_p : ∀ p x, (∀ r, x r = x (p r)) → ∀ r, flipOrb p x r = flipOrb p x (p r) := by
            intro p x hx r
            have horb : sameOrbit p idx1 r ↔ sameOrbit p idx1 (p r) :=
              ⟨fun h => sameOrbit_trans p h ⟨1, rfl⟩,
               fun h => sameOrbit_trans p h (sameOrbit_symm p ⟨1, rfl⟩)⟩
            by_cases h : sameOrbit p idx1 r
            · simp [flipOrb, h, horb.mp h, hx r]
            · simp [flipOrb, h, show ¬ sameOrbit p idx1 (p r) from fun h' => h (horb.mpr h'), hx r]
          refine Finset.card_bij (fun px _ => (px.1, flipOrb px.1 px.2)) ?_ ?_ ?_
          · intro ⟨p, x⟩ hpx
            simp only [S2, S_same, S_diff, Finset.mem_filter, Finset.mem_univ, true_and] at hpx ⊢
            have hnot10 : ¬ sameOrbit p idx1 idx0 := fun h => hpx.2 (sameOrbit_symm p h)
            refine ⟨by simp [flipOrb, hnot10, hpx.1.1], by simp [flipOrb, sameOrbit_refl, hpx.1.2.1],
              hflip_p p x hpx.1.2.2⟩
          · intro ⟨p1, x1⟩ _ ⟨p2, x2⟩ _ h
            simp only [Prod.mk.injEq] at h
            rcases h with ⟨rfl, hx⟩
            have := congr_arg (flipOrb p1) hx
            rw [hflip_inv, hflip_inv] at this
            exact Prod.ext rfl this
          · intro ⟨p, x⟩ hpx
            simp only [S_diff, Finset.mem_filter, Finset.mem_univ, true_and] at hpx
            have hnot01 : ¬ sameOrbit p idx0 idx1 := by
              rintro ⟨m, hm⟩
              have hconst : ∀ t : ℕ, x ((p ^ t) idx0) = x idx0 := by
                intro t; induction t with
                | zero => rfl
                | succ t ih => rw [pow_succ']; exact (hpx.2.2 _).symm.trans ih
              have := hconst m; rw [hm, hpx.1, hpx.2.1] at this; exact hab this.symm
            have hnot10 : ¬ sameOrbit p idx1 idx0 := fun h => hnot01 (sameOrbit_symm p h)
            refine ⟨(p, flipOrb p x), ?_, Prod.ext rfl (hflip_inv p x)⟩
            simp only [S2, S_same, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨⟨by simp [flipOrb, hnot10, hpx.1], by simp [flipOrb, sameOrbit_refl, hpx.2.1],
              hflip_p p x hpx.2.2⟩, hnot01⟩
        change S_same.card = 2 * S_diff.card
        omega
      rw [hcard]; push_cast; ring
    have hf_val_same : ∀ a : Fin d, f a a = 2 * ((symProjSingle k d).trace / ((d : ℂ) * ((d : ℂ) + 1))) := by
      intro a
      have htot : ∑ c0 : Fin d, ∑ c1 : Fin d, f c0 c1 = (symProjSingle k d).trace := by
        simp only [f, Matrix.trace, Matrix.diag_apply]
        have h1 : ∀ c0 : Fin d, ∑ x : Fin k → Fin d, ∑ c1 : Fin d,
            (if x idx0 = c0 ∧ x idx1 = c1 then symProjSingle k d x x else 0) =
            ∑ x : Fin k → Fin d, if x idx0 = c0 then symProjSingle k d x x else 0 := by
          intro c0; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (x idx1)]
          · simp
          · intro c1 _ hc1; simp [Ne.symm hc1]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ c0 : Fin d, ∑ x : Fin k → Fin d,
            (if x idx0 = c0 then symProjSingle k d x x else 0) =
            ∑ x : Fin k → Fin d, symProjSingle k d x x := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (x idx0)]
          · simp
          · intro c0 _ hc0; simp [Ne.symm hc0]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h3 : ∑ c0 : Fin d, ∑ c1 : Fin d, ∑ x : Fin k → Fin d,
            (if x idx0 = c0 ∧ x idx1 = c1 then symProjSingle k d x x else 0) =
            ∑ c0 : Fin d, ∑ x : Fin k → Fin d, ∑ c1 : Fin d,
            (if x idx0 = c0 ∧ x idx1 = c1 then symProjSingle k d x x else 0) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [h3]; simp_rw [h1]; exact h2
      have hsum_eval : ∑ c0 : Fin d, ∑ c1 : Fin d, f c0 c1 =
          ((d : ℂ) * ((d : ℂ) + 1) / 2) * f a a := by
        have hinner : ∀ c0 : Fin d, ∑ c1 : Fin d, f c0 c1 = (((d : ℂ) + 1) / 2) * f a a := by
          intro c0
          have hterm : ∀ c1 : Fin d, f c0 c1 = if c0 = c1 then f a a else f a a / 2 := by
            intro c1
            by_cases h : c0 = c1
            · rw [if_pos h, ← h, hf_same c0 a]
            · rw [if_neg h, ← hf_same c0 a, hf_double c0 c1 h]; ring
          simp_rw [hterm]
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          have hc1 : (Finset.univ.filter (fun c1 : Fin d => c0 = c1)).card = 1 := by
            rw [show Finset.univ.filter (fun c1 : Fin d => c0 = c1) = {c0} from by ext c1; simp [eq_comm]]; simp
          have hc2 : (Finset.univ.filter (fun c1 : Fin d => ¬ c0 = c1)).card = d - 1 := by
            have hadd : (Finset.univ.filter (fun c1 : Fin d => c0 = c1)).card +
                (Finset.univ.filter (fun c1 : Fin d => ¬ c0 = c1)).card = d := by
              rw [Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
              trans ∑ _c1 : Fin d, 1
              · refine Finset.sum_congr rfl fun c1 _ => by by_cases h : c0 = c1 <;> simp [h]
              · simp
            omega
          rw [hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
          have hd1 : ((d - 1 : ℕ) : ℂ) = (d : ℂ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
          rw [hd1]; push_cast; ring
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      rw [hsum_eval] at htot
      have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have hdp1_ne : ((d : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
      rw [← htot]; field_simp [hd_ne, hdp1_ne]
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hupd : ∀ x : Fin k → Fin d, x idx0 = i0 ∧ x idx1 = i1 → upd2 x i0 i1 = x := by
        rintro x ⟨h0, h1⟩; funext r
        by_cases hr0 : r = idx0
        · subst hr0; simp [upd2, h0]
        · by_cases hr1 : r = idx1
          · subst hr1; simp [upd2, hr0, h1]
          · simp [upd2, hr0, hr1]
      have hlhs : (∑ x : Fin k → Fin d, if x idx0 = i0 ∧ x idx1 = i1 then symProjSingle k d x (upd2 x i0 i1) else 0) =
          f i0 i1 := by
        refine Finset.sum_congr rfl fun x _ => by by_cases hx : x idx0 = i0 ∧ x idx1 = i1 <;> simp [hx, hupd x]
      rw [hlhs]
      by_cases h01' : i0 = i1
      · subst h01'
        simp only [and_self, ↓reduceIte]
        rw [hf_val_same i0]; ring
      · simp only [and_self, ↓reduceIte, h01', false_and, add_zero, one_mul]
        have h2 := hf_double i0 i1 h01'
        rw [hf_val_same i0] at h2
        linear_combination -h2 / 2
    · have hlhs : (∑ x : Fin k → Fin d, if x idx0 = i0 ∧ x idx1 = i1 then symProjSingle k d x (upd2 x i1 i0) else 0) =
          f i0 i1 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : x idx0 = i0 ∧ x idx1 = i1
        · rw [if_pos hx, if_pos hx]
          simp only [symProjSingle, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
          congr 1
          refine Fintype.sum_equiv (Equiv.mulLeft (Equiv.swap idx0 idx1)) _ _ fun p => ?_
          have hiff : (∀ r : Fin k, x r = upd2 x i1 i0 (p r)) ↔
              (∀ r : Fin k, x r = x (((Equiv.mulLeft (Equiv.swap idx0 idx1)) p) r)) := by
            refine forall_congr' fun r => ?_
            simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply]
            by_cases h0 : p r = idx0
            · simp [h0, upd2, hx.2]
            · by_cases h1 : p r = idx1
              · simp [h1, upd2, h01.symm, hx.1]
              · simp [upd2, h0, h1, Equiv.swap_apply_of_ne_of_ne h0 h1]
          by_cases hp : ∀ r : Fin k, x r = upd2 x i1 i0 (p r)
          · rw [if_pos hp, if_pos (hiff.mp hp)]
          · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
        · rw [if_neg hx, if_neg hx]
      rw [hlhs]
      by_cases h01' : i0 = i1
      · subst h01'
        simp only [and_self, ↓reduceIte]
        rw [hf_val_same i0]; ring
      · simp only [and_self, ↓reduceIte, h01', false_and, zero_add, one_mul]
        have h2 := hf_double i0 i1 h01'
        rw [hf_val_same i0] at h2
        linear_combination -h2 / 2
  · push Not at hcase
    have hrhs0 : (if i0 = j0 ∧ i1 = j1 then (1 : ℂ) else 0) + (if i0 = j1 ∧ i1 = j0 then 1 else 0) = 0 := by
      have h1 : ¬ (i0 = j0 ∧ i1 = j1) := fun h => hcase.1 h.1 h.2
      have h2 : ¬ (i0 = j1 ∧ i1 = j0) := fun h => hcase.2 h.1 h.2
      simp [h1, h2]
    rw [hrhs0, zero_mul]
    apply Finset.sum_eq_zero; intro x _
    by_cases hx : x idx0 = i0 ∧ x idx1 = i1
    · rw [if_pos hx]
      simp only [symProjSingle, Matrix.smul_apply, Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
      suffices h0 : ∑ p : Equiv.Perm (Fin k), (if ∀ r : Fin k, x r = upd2 x j0 j1 (p r) then (1 : ℂ) else 0) = 0 by
        rw [h0, mul_zero]
      apply Finset.sum_eq_zero; intro p _
      suffices hnot : ¬ ∀ r : Fin k, x r = upd2 x j0 j1 (p r) by simp [hnot]
      intro hp
      have hcard_eq : ∀ c : Fin d,
          (Finset.univ.filter (fun r : Fin k => x r = c)).card =
          (Finset.univ.filter (fun r : Fin k => upd2 x j0 j1 r = c)).card := by
        intro c
        refine Finset.card_bij (fun r _ => p r) ?_ (fun _ _ _ _ h => p.injective h) ?_
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
          exact (hp r).symm.trans hr
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨p⁻¹ r, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          simpa using (hp (p⁻¹ r)).trans (by simpa using hr)
      have hsplit_c : ∀ c : Fin d,
          (if i0 = c then 1 else 0) + (if i1 = c then 1 else 0) =
          (if j0 = c then 1 else 0) + (if j1 = c then 1 else 0) := by
        intro c
        let S := Finset.univ.filter (fun r : Fin k => r ≠ idx0 ∧ r ≠ idx1)
        have huniv : (Finset.univ : Finset (Fin k)) = insert idx0 (insert idx1 S) := by
          ext r; simp only [S, Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
          tauto
        have hni0 : idx0 ∉ insert idx1 S := by simp [S, h01]
        have hni1 : idx1 ∉ S := by simp [S]
        have hsum_x : (Finset.univ.filter (fun r : Fin k => x r = c)).card =
            (if i0 = c then 1 else 0) + (if i1 = c then 1 else 0) +
            (S.filter (fun r : Fin k => x r = c)).card := by
          rw [Finset.card_filter, huniv, Finset.sum_insert hni0, Finset.sum_insert hni1,
            hx.1, hx.2, Finset.card_filter]; ring
        have hsum_y : (Finset.univ.filter (fun r : Fin k => upd2 x j0 j1 r = c)).card =
            (if j0 = c then 1 else 0) + (if j1 = c then 1 else 0) +
            (S.filter (fun r : Fin k => x r = c)).card := by
          rw [Finset.card_filter, huniv, Finset.sum_insert hni0, Finset.sum_insert hni1]
          have h0 : upd2 x j0 j1 idx0 = j0 := by simp [upd2]
          have h1 : upd2 x j0 j1 idx1 = j1 := by simp [upd2, h01.symm]
          have hS : ∑ r ∈ S, (if upd2 x j0 j1 r = c then 1 else 0) =
              (S.filter (fun r : Fin k => x r = c)).card := by
            rw [Finset.card_filter]; refine Finset.sum_congr rfl fun r hr => ?_
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr
            simp [upd2, hr.1, hr.2]
          rw [h0, h1, hS]; ring
        have hc := hcard_eq c; rw [hsum_x, hsum_y] at hc; omega
      have hc0 := hsplit_c i0
      have hc1 := hsplit_c i1
      by_cases h00 : i0 = j0
      · subst h00
        have hne : i1 ≠ j1 := hcase.1 rfl
        by_cases h10 : i1 = i0
        · subst h10; simp [hne.symm] at hc0
        · simp [Ne.symm h10, Ne.symm hne] at hc1
      · by_cases h01'' : i0 = j1
        · subst h01''
          have hne : i1 ≠ j0 := hcase.2 rfl
          by_cases h10 : i1 = i0
          · subst h10; simp [Ne.symm hne] at hc0
          · simp [Ne.symm h10, Ne.symm hne] at hc1
        · simp [Ne.symm h00, Ne.symm h01''] at hc0
    · rw [if_neg hx]

/-- **Symmetric-Power Channel Evaluation (Proposition 4.1 & Proposition 6.1)**:
For every `k ≥ 2`, `d ≥ 2`, and rational parameters `(l1, m1)` with `wernerDenom d k l1 m1 > 0`
and `wernerParam d k l1 m1 > -d`, applying `bipartiteChoi (symJL k d l1) (symJM k d _ m1)` to
`|Φ⁺_{d^k}⟩⟨Φ⁺_{d^k}|` produces a strictly positive scalar multiple of `wernerState d (wernerParam d k l1 m1)`. -/
lemma choiApply_symJL_symJM_maxEnt (k d : ℕ) (hk : 2 ≤ k) (hd : 2 ≤ d) (l1 m1 : ℚ)
    (hdenom : 0 < wernerDenom (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ))
    (hα_gt : -(d : ℝ) < wernerParam (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ)) :
    ∃ c : ℝ, 0 < c ∧
      choiApply (bipartiteChoi (symJL k d l1) (symJM k d (by omega) m1))
        (ketBra (maxEntVec (d ^ k)) (maxEntVec (d ^ k))) =
      (c : ℂ) • wernerState d (wernerParam (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ)) := by
  have hk0 : 0 < k := by omega
  have hd0 : 0 < d := by omega
  let D_sym : ℝ := (symProjSingle k d).trace.re
  have hD_pos : 0 < D_sym := (symProjSingle_trace_pos k d hd0).1
  have hD_cast : (D_sym : ℂ) = (symProjSingle k d).trace :=
    Complex.ext rfl (by simp [(symProjSingle_trace_pos k d hd0).2])
  let denom_r : ℝ := ((k : ℝ) + 1) * ((d : ℝ) + (k : ℝ) - 1) * (d : ℝ) * ((d : ℝ) + 1)
  have hdenom_r_pos : 0 < denom_r := by
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hdk_pos : (0 : ℝ) < (d : ℝ) + (k : ℝ) - 1 := by linarith
    dsimp only [denom_r]; positivity
  let α : ℝ := wernerParam (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ)
  have hwd_pos : 0 < (d : ℝ) ^ 2 + α * (d : ℝ) := by
    have hd_pos : (0 : ℝ) < d := by positivity
    nlinarith
  let c : ℝ := D_sym * (wernerDenom (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ) / denom_r) * ((d : ℝ) ^ 2 + α * (d : ℝ))
  refine ⟨c, by positivity, ?_⟩
  let P0 := kronMat (symProjSingle k d) (1 : Matrix (Fin d) (Fin d) ℂ)
  let S0 := swap0LastMat k d hk0
  let E0 := eContraCore k d hk0
  let cL0 : ℂ := (((k : ℚ) + l1) / ((k : ℚ) + 1) : ℚ)
  let cL1 : ℂ := ((l1 - 1) / ((k : ℚ) + 1) : ℚ)
  let cM0 : ℂ := (m1 : ℚ)
  let cM1 : ℂ := ((1 - m1) / ((d + k - 1 : ℕ) : ℚ) : ℚ)
  have hcollapse : ∀ (i0 i1 j0 j1 : Fin d),
      choiApply (bipartiteChoi (symJL k d l1) (symJM k d hk0 m1))
        (ketBra (maxEntVec (d ^ k)) (maxEntVec (d ^ k))) (i0, i1) (j0, j1) =
      ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
        (cL0 * P0 (x, i0) (y, j0) + cL1 * (k : ℂ) * (P0 * S0 * P0) (x, i0) (y, j0)) *
        (cM0 * P0 (x, i1) (y, j1) + cM1 * (k : ℂ) * (P0 * E0 * P0) (x, i1) (y, j1)) := by
    intro i0 i1 j0 j1
    simp only [choiApply, bipartiteChoi, ketBra, maxEntVec, Matrix.of_apply, Fintype.sum_prod_type]
    have h1 : ∀ a0 : Fin (d ^ k),
        ∑ a1 : Fin (d ^ k), ∑ b0 : Fin (d ^ k), ∑ b1 : Fin (d ^ k),
          symJL k d l1 (a0, i0) (b0, j0) * symJM k d hk0 m1 (a1, i1) (b1, j1) *
            ((if a0 = a1 then (1 : ℂ) else 0) * star (if b0 = b1 then (1 : ℂ) else 0)) =
        ∑ b0 : Fin (d ^ k), symJL k d l1 (a0, i0) (b0, j0) * symJM k d hk0 m1 (a0, i1) (b0, j1) := by
      intro a0
      rw [Finset.sum_eq_single a0]
      · refine Finset.sum_congr rfl fun b0 _ => ?_
        rw [Finset.sum_eq_single b0]
        · simp
        · intro b1 _ hb1; simp [Ne.symm hb1]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a1 _ ha1; apply Finset.sum_eq_zero; intro b0 _; apply Finset.sum_eq_zero; intro b1 _
        simp [Ne.symm ha1]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [h1]
    rw [Fintype.sum_equiv (finPowEquiv k d) _ (fun x : Fin k → Fin d =>
      ∑ y : Fin k → Fin d,
        (cL0 * P0 (x, i0) (y, j0) + cL1 * (k : ℂ) * (P0 * S0 * P0) (x, i0) (y, j0)) *
        (cM0 * P0 (x, i1) (y, j1) + cM1 * (k : ℂ) * (P0 * E0 * P0) (x, i1) (y, j1))) (fun a0 => by
      refine Fintype.sum_equiv (finPowEquiv k d) _ _ fun b0 => ?_
      have hJL_val : symJL k d l1 (a0, i0) (b0, j0) =
          cL0 * P0 (finPowEquiv k d a0, i0) (finPowEquiv k d b0, j0) +
          cL1 * (k : ℂ) * (P0 * S0 * P0) (finPowEquiv k d a0, i0) (finPowEquiv k d b0, j0) := by
        simp only [symJL, Matrix.submatrix_apply, Prod.map_apply, id_eq, Matrix.add_apply,
          Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        rw [symProjNext_eq_kron_add_swap k d hk0]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hkp1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hc0 : cL0 = ((l1 : ℚ) : ℂ) * (1 / ((k : ℂ) + 1)) + (1 - 1 / ((k : ℂ) + 1)) := by
          simp only [cL0]; push_cast; field_simp [hkp1]; ring
        have hc1 : cL1 * (k : ℂ) = ((l1 : ℚ) : ℂ) * ((k : ℂ) / ((k : ℂ) + 1)) - ((k : ℂ) / ((k : ℂ) + 1)) := by
          simp only [cL1]; push_cast; field_simp [hkp1]
        rw [hc0, hc1]; ring
      have hJM_val : symJM k d hk0 m1 (a0, i1) (b0, j1) =
          cM0 * P0 (finPowEquiv k d a0, i1) (finPowEquiv k d b0, j1) +
          cM1 * (k : ℂ) * (P0 * E0 * P0) (finPowEquiv k d a0, i1) (finPowEquiv k d b0, j1) := by
        simp only [symJM, Matrix.submatrix_apply, Prod.map_apply, id_eq, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, cM0, cM1, P0, E0]; ring
      rw [hJL_val, hJM_val])]
  have hPsym_T : ∀ x y : Fin k → Fin d, symProjSingle k d x y = symProjSingle k d y x := by
    intro x y
    have h := congr_fun (congr_fun (symProjSingle_herm k d) y) x
    simp only [Matrix.conjTranspose_apply, symProjSingle, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.of_apply, smul_eq_mul] at h ⊢
    have hreal : star ((1 / (Nat.factorial k : ℂ)) *
        ∑ p : Equiv.Perm (Fin k), if ∀ i : Fin k, x i = y (p i) then (1 : ℂ) else 0) =
        (1 / (Nat.factorial k : ℂ)) *
        ∑ p : Equiv.Perm (Fin k), if ∀ i : Fin k, x i = y (p i) then (1 : ℂ) else 0 := by
      rw [star_mul']
      congr 1
      · simp
      · rw [star_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    rw [hreal] at h; exact h
  have hI_val : ∀ i0 i1 j0 j1 : Fin d,
      ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d, P0 (x, i0) (y, j0) * P0 (x, i1) (y, j1) =
      (if i0 = j0 ∧ i1 = j1 then 1 else 0) * (symProjSingle k d).trace := by
    intro i0 i1 j0 j1
    by_cases h : i0 = j0 ∧ i1 = j1
    · rcases h with ⟨rfl, rfl⟩
      simp only [P0, kronMat, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one, and_self, one_mul]
      have hsq : ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d, symProjSingle k d x y * symProjSingle k d x y =
          (symProjSingle k d * symProjSingle k d).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hPsym_T x y]
      rw [hsq, symProjSingle_sq]
    · rw [if_neg h, zero_mul]
      apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
      simp only [P0, kronMat, Matrix.of_apply, Matrix.one_apply]
      by_cases h1 : i0 = j0
      · have h2 : i1 ≠ j1 := fun h2 => h ⟨h1, h2⟩; simp [h1, h2]
      · simp [h1]
  have hS_block : ∀ (x y : Fin k → Fin d) (i0 j0 : Fin d),
      (P0 * S0 * P0) (x, i0) (y, j0) =
      ∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
        symProjSingle k d x u *
        (if u ⟨0, hk0⟩ = j0 ∧ i0 = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) *
        symProjSingle k d v y := by
    intro x y i0 j0
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, P0, S0, kronMat, swap0LastMat,
      Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ u : Fin k → Fin d,
        ∑ a : Fin d, (∑ v : Fin k → Fin d, ∑ b : Fin d,
          symProjSingle k d x u * (if i0 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = b ∧ a = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j0 then 1 else 0))) =
        ∑ v : Fin k → Fin d,
          symProjSingle k d x u *
            (if u ⟨0, hk0⟩ = j0 ∧ i0 = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) *
            symProjSingle k d v y := by
      intro u
      rw [Finset.sum_eq_single i0]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single j0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; apply Finset.sum_eq_zero; intro v _; apply Finset.sum_eq_zero; intro b _
        simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ v : Fin k → Fin d, ∑ b : Fin d,
        (∑ u : Fin k → Fin d, ∑ a : Fin d,
          symProjSingle k d x u * (if i0 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = b ∧ a = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0)) *
        (symProjSingle k d v y * (if b = j0 then 1 else 0)) =
        ∑ u : Fin k → Fin d, ∑ a : Fin d, ∑ v : Fin k → Fin d, ∑ b : Fin d,
          symProjSingle k d x u * (if i0 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = b ∧ a = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j0 then 1 else 0)) := by
      simp_rw [Finset.sum_mul]
      trans ∑ v, ∑ u, ∑ b, ∑ a,
          symProjSingle k d x u * (if i0 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = b ∧ a = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j0 then 1 else 0))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      trans ∑ u, ∑ v, ∑ b, ∑ a,
          symProjSingle k d x u * (if i0 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = b ∧ a = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j0 then 1 else 0))
      · exact Finset.sum_comm
      trans ∑ u, ∑ v, ∑ a, ∑ b,
          symProjSingle k d x u * (if i0 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = b ∧ a = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j0 then 1 else 0))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h2]; simp_rw [h1]
  have hE_block : ∀ (x y : Fin k → Fin d) (i1 j1 : Fin d),
      (P0 * E0 * P0) (x, i1) (y, j1) =
      ∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
        symProjSingle k d x u *
        (if u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) *
        symProjSingle k d v y := by
    intro x y i1 j1
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, P0, E0, kronMat, eContraCore_apply,
      Matrix.of_apply, Matrix.one_apply]
    have h1 : ∀ u : Fin k → Fin d,
        ∑ a : Fin d, (∑ v : Fin k → Fin d, ∑ b : Fin d,
          symProjSingle k d x u * (if i1 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = a ∧ v ⟨0, hk0⟩ = b ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j1 then 1 else 0))) =
        ∑ v : Fin k → Fin d,
          symProjSingle k d x u *
            (if u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) *
            symProjSingle k d v y := by
      intro u
      rw [Finset.sum_eq_single i1]
      · refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_eq_single j1]
        · simp
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro a _ ha; apply Finset.sum_eq_zero; intro v _; apply Finset.sum_eq_zero; intro b _
        simp [Ne.symm ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h2 : ∑ v : Fin k → Fin d, ∑ b : Fin d,
        (∑ u : Fin k → Fin d, ∑ a : Fin d,
          symProjSingle k d x u * (if i1 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = a ∧ v ⟨0, hk0⟩ = b ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0)) *
        (symProjSingle k d v y * (if b = j1 then 1 else 0)) =
        ∑ u : Fin k → Fin d, ∑ a : Fin d, ∑ v : Fin k → Fin d, ∑ b : Fin d,
          symProjSingle k d x u * (if i1 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = a ∧ v ⟨0, hk0⟩ = b ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j1 then 1 else 0)) := by
      simp_rw [Finset.sum_mul]
      trans ∑ v, ∑ u, ∑ b, ∑ a,
          symProjSingle k d x u * (if i1 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = a ∧ v ⟨0, hk0⟩ = b ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j1 then 1 else 0))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      trans ∑ u, ∑ v, ∑ b, ∑ a,
          symProjSingle k d x u * (if i1 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = a ∧ v ⟨0, hk0⟩ = b ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j1 then 1 else 0))
      · exact Finset.sum_comm
      trans ∑ u, ∑ v, ∑ a, ∑ b,
          symProjSingle k d x u * (if i1 = a then (1 : ℂ) else 0) *
            (if u ⟨0, hk0⟩ = a ∧ v ⟨0, hk0⟩ = b ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then 1 else 0) *
            (symProjSingle k d v y * (if b = j1 then 1 else 0))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [h2]; simp_rw [h1]
  have hS_val : ∀ i0 i1 j0 j1 : Fin d,
      ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d, (P0 * S0 * P0) (x, i0) (y, j0) * P0 (x, i1) (y, j1) =
      (if i0 = j0 ∧ i1 = j1 then 1 else 0) * ((symProjSingle k d).trace / (d : ℂ)) := by
    intro i0 i1 j0 j1
    by_cases h1 : i1 = j1
    · subst h1
      simp_rw [hS_block]
      simp only [P0, kronMat, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one]
      have hreord :
          ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            (∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
              symProjSingle k d x u *
                (if u ⟨0, hk0⟩ = j0 ∧ i0 = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) *
                symProjSingle k d v y) * symProjSingle k d x y =
          ∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
            symProjSingle k d u v *
              (if u ⟨0, hk0⟩ = j0 ∧ v ⟨0, hk0⟩ = i0 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) := by
        simp_rw [Finset.sum_mul]
        have hswap : ∀ (f : (Fin k → Fin d) → (Fin k → Fin d) → (Fin k → Fin d) → (Fin k → Fin d) → ℂ),
            ∑ x, ∑ y, ∑ u, ∑ v, f x y u v = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := by
          intro f
          calc
            (∑ x, ∑ y, ∑ u, ∑ v, f x y u v)
              = ∑ x, ∑ u, ∑ y, ∑ v, f x y u v := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ u, ∑ x, ∑ y, ∑ v, f x y u v := Finset.sum_comm
            _ = ∑ u, ∑ x, ∑ v, ∑ y, f x y u v := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hP3 : ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            symProjSingle k d x u * symProjSingle k d v y * symProjSingle k d x y =
            symProjSingle k d u v := by
          have h3 : (symProjSingle k d * symProjSingle k d * symProjSingle k d) u v = symProjSingle k d u v := by
            rw [symProjSingle_sq, symProjSingle_sq]
          rw [← h3]
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [hPsym_T x u, hPsym_T v y]; ring
        have hfac : ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            symProjSingle k d x u *
              (if u ⟨0, hk0⟩ = j0 ∧ i0 = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) *
              symProjSingle k d v y * symProjSingle k d x y =
            (∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
              symProjSingle k d x u * symProjSingle k d v y * symProjSingle k d x y) *
            (if u ⟨0, hk0⟩ = j0 ∧ v ⟨0, hk0⟩ = i0 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          have hcond_iff : (u ⟨0, hk0⟩ = j0 ∧ i0 = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r) ↔
              (u ⟨0, hk0⟩ = j0 ∧ v ⟨0, hk0⟩ = i0 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r) :=
            ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3⟩⟩
          by_cases hc : u ⟨0, hk0⟩ = j0 ∧ i0 = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r
          · rw [if_pos hc, if_pos (hcond_iff.mp hc)]; ring
          · rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h))]; ring
        rw [hfac, hP3]
      rw [hreord, symProjSingle_singleCoord_trace k d hk0 hd0 j0 i0]
      simp [eq_comm]
    · simp only [h1, and_false, ↓reduceIte, zero_mul]
      apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
      simp [P0, kronMat, h1]
  have hE_val : ∀ i0 i1 j0 j1 : Fin d,
      ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d, P0 (x, i0) (y, j0) * (P0 * E0 * P0) (x, i1) (y, j1) =
      (if i0 = j0 ∧ i1 = j1 then 1 else 0) * ((symProjSingle k d).trace / (d : ℂ)) := by
    intro i0 i1 j0 j1
    by_cases h0 : i0 = j0
    · subst h0
      simp_rw [hE_block]
      simp only [P0, kronMat, Matrix.of_apply, Matrix.one_apply, ↓reduceIte, mul_one, true_and]
      have hreord :
          ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            symProjSingle k d x y *
            (∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
              symProjSingle k d x u *
                (if u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) *
                symProjSingle k d v y) =
          ∑ u : Fin k → Fin d, ∑ v : Fin k → Fin d,
            symProjSingle k d u v *
              (if u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) := by
        simp_rw [Finset.mul_sum]
        have hswap : ∀ (f : (Fin k → Fin d) → (Fin k → Fin d) → (Fin k → Fin d) → (Fin k → Fin d) → ℂ),
            ∑ x, ∑ y, ∑ u, ∑ v, f x y u v = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := by
          intro f
          calc
            (∑ x, ∑ y, ∑ u, ∑ v, f x y u v)
              = ∑ x, ∑ u, ∑ y, ∑ v, f x y u v := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ u, ∑ x, ∑ y, ∑ v, f x y u v := Finset.sum_comm
            _ = ∑ u, ∑ x, ∑ v, ∑ y, f x y u v := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ u, ∑ v, ∑ x, ∑ y, f x y u v := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hP3 : ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            symProjSingle k d x y * symProjSingle k d x u * symProjSingle k d v y =
            symProjSingle k d u v := by
          have h3 : (symProjSingle k d * symProjSingle k d * symProjSingle k d) u v = symProjSingle k d u v := by
            rw [symProjSingle_sq, symProjSingle_sq]
          rw [← h3]
          simp only [Matrix.mul_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [hPsym_T x u, hPsym_T v y]; ring
        have hfac : ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            symProjSingle k d x y *
            (symProjSingle k d x u *
              (if u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) *
              symProjSingle k d v y) =
            (∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
              symProjSingle k d x y * symProjSingle k d x u * symProjSingle k d v y) *
            (if u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r then (1 : ℂ) else 0) := by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hfac, hP3]
      rw [hreord, symProjSingle_singleCoord_trace k d hk0 hd0 i1 j1]
    · simp only [h0, false_and, ↓reduceIte, zero_mul]
      apply Finset.sum_eq_zero; intro x _; apply Finset.sum_eq_zero; intro y _
      simp [P0, kronMat, h0]
  have hSE_val : ∀ i0 i1 j0 j1 : Fin d,
      ((k : ℂ) ^ 2) * ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
        (P0 * S0 * P0) (x, i0) (y, j0) * (P0 * E0 * P0) (x, i1) (y, j1) =
      ((k : ℂ) * ((k : ℂ) - 1) / ((d : ℂ) * ((d : ℂ) + 1))) * (symProjSingle k d).trace *
        (if i0 = j0 ∧ i1 = j1 then 1 else 0) +
      ((k : ℂ) / (d : ℂ) + (k : ℂ) * ((k : ℂ) - 1) / ((d : ℂ) * ((d : ℂ) + 1))) * (symProjSingle k d).trace *
        (if i0 = j1 ∧ i1 = j0 then 1 else 0) := by
    intro i0 i1 j0 j1
    let Emat (r : Fin k) (a b : Fin d) : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
      Matrix.of fun u v => if u r = a ∧ v r = b ∧ ∀ t : Fin k, t ≠ r → u t = v t then 1 else 0
    have hPsym_comm_E : ∀ (r : Fin k) (a b : Fin d),
        symProjSingle k d * Emat r a b * symProjSingle k d =
        symProjSingle k d * Emat ⟨0, hk0⟩ a b * symProjSingle k d := by
      intro r a b
      let sw : Equiv.Perm (Fin k) := Equiv.swap ⟨0, hk0⟩ r
      let Psw : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ :=
        Matrix.of fun u v => if ∀ t : Fin k, u t = v (sw t) then 1 else 0
      have hP_sw : symProjSingle k d * Psw = symProjSingle k d ∧ Psw * symProjSingle k d = symProjSingle k d := by
        have h1 : symProjSingle k d * Psw = symProjSingle k d := by
          simp only [symProjSingle, Matrix.smul_mul, Finset.sum_mul]
          congr 1
          refine Fintype.sum_equiv (Equiv.mulLeft sw) _ _ fun q => ?_
          change permMat (d := d) q * permMat (d := d) sw = permMat (d := d) (sw * q)
          exact permMat_mul (d := d) q sw
        have h2 : Psw * symProjSingle k d = symProjSingle k d := by
          have hPsw_h : Pswᴴ = Psw := by
            ext u v; simp only [Psw, Matrix.conjTranspose_apply, Matrix.of_apply]
            have hiff : (∀ t, v t = u (sw t)) ↔ (∀ t, u t = v (sw t)) :=
              ⟨fun h t => by simpa [sw] using (h (sw t)).symm, fun h t => by simpa [sw] using (h (sw t)).symm⟩
            by_cases h : ∀ t, v t = u (sw t)
            · rw [if_pos h, if_pos (hiff.mp h)]; simp
            · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; simp
          have := congr_arg Matrix.conjTranspose h1
          simpa [Matrix.conjTranspose_mul, symProjSingle_herm, hPsw_h] using this
        exact ⟨h1, h2⟩
      have hconj : Psw * Emat r a b * Psw = Emat ⟨0, hk0⟩ a b := by
        ext u v
        simp only [Matrix.mul_apply, Psw, Emat, Matrix.of_apply]
        let u' : Fin k → Fin d := fun t => u (sw t)
        let v' : Fin k → Fin d := fun t => v (sw t)
        rw [Finset.sum_eq_single v']
        · rw [Finset.sum_eq_single u']
          · have hu : ∀ t, u t = u' (sw t) := fun t => by simp [u', sw]
            have hv : ∀ t, v' t = v (sw t) := fun t => rfl
            simp only [hu, hv, implies_true, ↓reduceIte, one_mul, mul_one]
            congr 1; apply propext
            simp only [u', sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
            constructor
            · rintro ⟨ha, hb, hrest⟩
              refine ⟨ha, hb, fun t ht => ?_⟩
              have hne : sw t ≠ r := fun h => ht (by simpa [sw] using congr_arg sw h)
              simpa [sw] using hrest (sw t) hne
            · rintro ⟨ha, hb, hrest⟩
              refine ⟨ha, hb, fun t ht => ?_⟩
              have hne : sw t ≠ ⟨0, hk0⟩ := fun h => ht (by simpa [sw] using congr_arg sw h)
              simpa [sw] using hrest (sw t) hne
          · intro w _ hw
            have hnot : ¬ ∀ t, u t = w (sw t) := fun h => hw (funext fun t => by simpa [u', sw] using (h (sw t)).symm)
            simp [hnot]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro w _ hw
          have hnot : ¬ ∀ t, w t = v (sw t) := fun h => hw (funext h)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc
        symProjSingle k d * Emat r a b * symProjSingle k d
            = (symProjSingle k d * Psw) * Emat r a b * (Psw * symProjSingle k d) := by rw [hP_sw.1, hP_sw.2]
        _ = symProjSingle k d * (Psw * Emat r a b * Psw) * symProjSingle k d := by simp only [Matrix.mul_assoc]
        _ = symProjSingle k d * Emat ⟨0, hk0⟩ a b * symProjSingle k d := by rw [hconj]
    have hEsum_comm : ∀ a b : Fin d,
        symProjSingle k d * (∑ r : Fin k, Emat r a b) = (∑ r : Fin k, Emat r a b) * symProjSingle k d := by
      intro a b
      simp only [symProjSingle, Matrix.smul_mul, Matrix.mul_smul]
      congr 1
      rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      refine Fintype.sum_equiv p.symm _ _ fun r => ?_
      ext u v
      simp only [Matrix.mul_apply, Emat, Matrix.of_apply]
      let w1 : Fin k → Fin d := fun t => u (p⁻¹ t)
      rw [Finset.sum_eq_single w1]
      · let w2 : Fin k → Fin d := fun t => v (p t)
        symm
        rw [Finset.sum_eq_single w2]
        · have hw1 : ∀ t, u t = w1 (p t) := fun t => by simp [w1]
          have hw2 : ∀ t, w2 t = v (p t) := fun t => rfl
          simp only [hw1, hw2, implies_true, ↓reduceIte, one_mul, mul_one]
          congr 1; apply propext
          constructor
          · rintro ⟨ha, hb, hrest⟩
            refine ⟨by simpa [w1, Equiv.Perm.inv_def] using ha, by simpa [w2] using hb, fun t ht => ?_⟩
            have hne : p.symm t ≠ p.symm r := fun h => ht (p.symm.injective h)
            simpa [w1, w2, Equiv.Perm.inv_def] using hrest (p.symm t) hne
          · rintro ⟨ha, hb, hrest⟩
            refine ⟨by simpa [w1, Equiv.Perm.inv_def] using ha, by simpa [w2] using hb, fun t ht => ?_⟩
            have hne : p t ≠ r := fun h => ht (by simpa using congr_arg p.symm h)
            simpa [w1, w2, Equiv.Perm.inv_def] using hrest (p t) hne
        · intro w _ hw
          have hnot : ¬ ∀ t, w t = v (p t) := fun h => hw (funext h)
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro w _ hw
        have hnot : ¬ ∀ t, u t = w (p t) := fun h => hw (funext fun t => by simpa [w1] using (h (p⁻¹ t)).symm)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hk_E : ∀ a b : Fin d,
        (k : ℂ) • (symProjSingle k d * Emat ⟨0, hk0⟩ a b * symProjSingle k d) =
        symProjSingle k d * (∑ r : Fin k, Emat r a b) := by
      intro a b
      have h1 : (k : ℂ) • (symProjSingle k d * Emat ⟨0, hk0⟩ a b * symProjSingle k d) =
          ∑ r : Fin k, symProjSingle k d * Emat r a b * symProjSingle k d := by
        simp_rw [hPsym_comm_E, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
      rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, Matrix.mul_assoc, ← hEsum_comm, ← Matrix.mul_assoc, symProjSingle_sq]
    have htr_eq :
        ((k : ℂ) ^ 2) * ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
          (P0 * S0 * P0) (x, i0) (y, j0) * (P0 * E0 * P0) (x, i1) (y, j1) =
        (symProjSingle k d * (∑ r : Fin k, Emat r i0 j0) * (∑ s : Fin k, Emat s i1 j1)).trace := by
      have hS_mat : ∀ x y, (P0 * S0 * P0) (x, i0) (y, j0) =
          (symProjSingle k d * Emat ⟨0, hk0⟩ j0 i0 * symProjSingle k d) x y := by
        intro x y; rw [hS_block]
        simp only [Matrix.mul_apply, Emat, Matrix.of_apply]
        simp_rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hiff : (u ⟨0, hk0⟩ = j0 ∧ i0 = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r) ↔
            (u ⟨0, hk0⟩ = j0 ∧ v ⟨0, hk0⟩ = i0 ∧ ∀ r : Fin k, r ≠ ⟨0, hk0⟩ → u r = v r) := by
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.symm, fun r hr => h3 r (fun h => hr (Fin.ext h))⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2.symm, fun r hr => h3 r (fun h => hr (congr_arg Fin.val h))⟩
        by_cases h : u ⟨0, hk0⟩ = j0 ∧ i0 = v ⟨0, hk0⟩ ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      have hE_mat : ∀ x y, (P0 * E0 * P0) (x, i1) (y, j1) =
          (symProjSingle k d * Emat ⟨0, hk0⟩ i1 j1 * symProjSingle k d) x y := by
        intro x y; rw [hE_block]
        simp only [Matrix.mul_apply, Emat, Matrix.of_apply]
        simp_rw [Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        have hiff : (u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r) ↔
            (u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r ≠ ⟨0, hk0⟩ → u r = v r) := by
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun r hr => h3 r (fun h => hr (Fin.ext h))⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, fun r hr => h3 r (fun h => hr (congr_arg Fin.val h))⟩
        by_cases h : u ⟨0, hk0⟩ = i1 ∧ v ⟨0, hk0⟩ = j1 ∧ ∀ r : Fin k, r.1 ≠ 0 → u r = v r
        · rw [if_pos h, if_pos (hiff.mp h)]
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
      have hT_E : ∀ x y, (symProjSingle k d * Emat ⟨0, hk0⟩ j0 i0 * symProjSingle k d) x y =
          (symProjSingle k d * Emat ⟨0, hk0⟩ i0 j0 * symProjSingle k d) y x := by
        intro x y
        simp only [Matrix.mul_apply, Emat, Matrix.of_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
        rw [hPsym_T x v, hPsym_T u y]
        have hiff : (v ⟨0, hk0⟩ = j0 ∧ u ⟨0, hk0⟩ = i0 ∧ ∀ r : Fin k, r ≠ ⟨0, hk0⟩ → v r = u r) ↔
            (u ⟨0, hk0⟩ = i0 ∧ v ⟨0, hk0⟩ = j0 ∧ ∀ r : Fin k, r ≠ ⟨0, hk0⟩ → u r = v r) := by
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun r hr => (h3 r hr).symm⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun r hr => (h3 r hr).symm⟩
        by_cases h : v ⟨0, hk0⟩ = j0 ∧ u ⟨0, hk0⟩ = i0 ∧ ∀ r : Fin k, r ≠ ⟨0, hk0⟩ → v r = u r
        · rw [if_pos h, if_pos (hiff.mp h)]; ring
        · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]; ring
      have hinner_tr :
          ((k : ℂ) ^ 2) * ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            (P0 * S0 * P0) (x, i0) (y, j0) * (P0 * E0 * P0) (x, i1) (y, j1) =
          (((k : ℂ) • (symProjSingle k d * Emat ⟨0, hk0⟩ i0 j0 * symProjSingle k d)) *
           ((k : ℂ) • (symProjSingle k d * Emat ⟨0, hk0⟩ i1 j1 * symProjSingle k d))).trace := by
        let A := symProjSingle k d * Emat ⟨0, hk0⟩ i0 j0 * symProjSingle k d
        let B := symProjSingle k d * Emat ⟨0, hk0⟩ i1 j1 * symProjSingle k d
        have htrAB : ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            (P0 * S0 * P0) (x, i0) (y, j0) * (P0 * E0 * P0) (x, i1) (y, j1) = (A * B).trace := by
          simp_rw [hS_mat, hE_mat, hT_E]
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, A, B]
          rw [Finset.sum_comm]
        change ((k : ℂ) ^ 2) * _ = (((k : ℂ) • A) * ((k : ℂ) • B)).trace
        rw [htrAB, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, sq]
      rw [hinner_tr, hk_E, hk_E, Matrix.mul_assoc, ← Matrix.mul_assoc (∑ r, Emat r i0 j0),
        ← hEsum_comm, Matrix.mul_assoc, ← Matrix.mul_assoc (symProjSingle k d), symProjSingle_sq]
    rw [htr_eq, Matrix.mul_sum, Matrix.trace_sum]
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
    rw [Finset.sum_comm]
    have hdiag_term : ∀ r : Fin k,
        (symProjSingle k d * Emat r i0 j0 * Emat r i1 j1).trace =
        (if i0 = j1 ∧ i1 = j0 then (1 : ℂ) else 0) * ((symProjSingle k d).trace / (d : ℂ)) := by
      intro r
      have hprod : Emat r i0 j0 * Emat r i1 j1 = (if j0 = i1 then (1 : ℂ) else 0) • Emat r i0 j1 := by
        ext u v
        simp only [Matrix.mul_apply, Emat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        let w0 : Fin k → Fin d := fun t => if t = r then j0 else u t
        rw [Finset.sum_eq_single w0]
        · by_cases hu : u r = i0
          · by_cases hji : j0 = i1
            · by_cases hv : v r = j1 ∧ ∀ t : Fin k, t ≠ r → u t = v t
              · have h0 : w0 r = j0 := by simp [w0]
                have h1 : ∀ t, t ≠ r → u t = w0 t := fun t ht => by simp [w0, ht]
                have h2 : ∀ t, t ≠ r → w0 t = v t := fun t ht => by simp [w0, ht, hv.2 t ht]
                simp only [hu, h0, hji, hv.1, if_pos hv.2, if_pos h1, if_pos h2, true_and, and_self, ↓reduceIte, mul_one, one_mul]
              · have hnot : ¬ (w0 r = i1 ∧ v r = j1 ∧ ∀ t : Fin k, t ≠ r → w0 t = v t) := by
                  rintro ⟨_, hv1, hrest⟩; apply hv; refine ⟨hv1, fun t ht => by simpa [w0, ht] using hrest t ht⟩
                simp [hu, hji, hv, hnot]
            · simp [w0, hji]
          · simp [hu]
        · intro w _ hw
          have hnot : ¬ (u r = i0 ∧ w r = j0 ∧ ∀ t : Fin k, t ≠ r → u t = w t) := by
            rintro ⟨_, hwr, hrest⟩; apply hw; funext t
            by_cases ht : t = r
            · subst ht; simp [w0, hwr]
            · simp [w0, ht, (hrest t ht).symm]
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Matrix.mul_assoc, hprod, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      have htr1 : (symProjSingle k d * Emat r i0 j1).trace =
          (if i0 = j1 then (1 : ℂ) else 0) * ((symProjSingle k d).trace / (d : ℂ)) := by
        have hcyc : (symProjSingle k d * Emat r i0 j1).trace =
            (symProjSingle k d * Emat r i0 j1 * symProjSingle k d).trace := by
          symm; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, symProjSingle_sq]
        rw [hcyc, hPsym_comm_E, Matrix.trace_mul_comm, ← Matrix.mul_assoc, symProjSingle_sq]
        conv_lhs => simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Emat, Matrix.of_apply]
        have heq : ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            symProjSingle k d x y *
              (if y ⟨0, hk0⟩ = i0 ∧ x ⟨0, hk0⟩ = j1 ∧ ∀ t : Fin k, t ≠ ⟨0, hk0⟩ → y t = x t then (1 : ℂ) else 0) =
            ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
              symProjSingle k d x y *
                (if x ⟨0, hk0⟩ = j1 ∧ y ⟨0, hk0⟩ = i0 ∧ ∀ t : Fin k, t.1 ≠ 0 → x t = y t then (1 : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          congr 1; congr 1; apply propext
          constructor
          · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun t ht => (h3 t (fun h => ht (congr_arg Fin.val h))).symm⟩
          · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h1, fun t ht => (h3 t (fun h => ht (Fin.ext h))).symm⟩
        rw [heq, symProjSingle_singleCoord_trace k d hk0 hd0 j1 i0]
        by_cases h : i0 = j1 <;> simp [h, eq_comm]
      rw [htr1]
      by_cases h1 : i0 = j1 <;> by_cases h2 : i1 = j0 <;> simp [h1, h2, eq_comm]
    have hoff_term : ∀ r s : Fin k, r ≠ s →
        (symProjSingle k d * Emat r i0 j0 * Emat s i1 j1).trace =
        ((if i0 = j0 ∧ i1 = j1 then (1 : ℂ) else 0) + (if i0 = j1 ∧ i1 = j0 then 1 else 0)) *
          ((symProjSingle k d).trace / ((d : ℂ) * ((d : ℂ) + 1))) := by
      intro r s hrs
      let π : Equiv.Perm (Fin k) :=
        if h0 : r = ⟨0, hk0⟩ then Equiv.swap ⟨1, by omega⟩ s
        else if h1 : s = ⟨0, hk0⟩ then Equiv.swap ⟨0, hk0⟩ r * Equiv.swap ⟨1, by omega⟩ r
        else Equiv.swap ⟨0, hk0⟩ r * Equiv.swap ⟨1, by omega⟩ s
      have hπ0 : π ⟨0, hk0⟩ = r := by
        by_cases h0 : r = ⟨0, hk0⟩
        · have hs0 : s ≠ ⟨0, hk0⟩ := fun h => hrs (h0.trans h.symm)
          have h01' : (⟨0, hk0⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
          simp [π, h0, Equiv.swap_apply_of_ne_of_ne h01' hs0.symm]
        · by_cases h1 : s = ⟨0, hk0⟩
          · have h01' : (⟨0, hk0⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
            simp [π, h0, h1, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01' (Ne.symm h0)]
          · have h01' : (⟨0, hk0⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
            simp [π, h0, h1, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01' (Ne.symm h1)]
      have hπ1 : π ⟨1, by omega⟩ = s := by
        by_cases h0 : r = ⟨0, hk0⟩
        · simp [π, h0]
        · by_cases h1 : s = ⟨0, hk0⟩
          · simp [π, h0, h1, Equiv.Perm.mul_apply]
          · have hsr : s ≠ r := hrs.symm
            simp [π, h0, h1, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 hsr]
      have htr_reidx : (symProjSingle k d * Emat r i0 j0 * Emat s i1 j1).trace =
          (symProjSingle k d * Emat ⟨0, hk0⟩ i0 j0 * Emat ⟨1, by omega⟩ i1 j1).trace := by
        let Pπ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ := permMat (d := d) π
        let Pπi : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ := permMat (d := d) π⁻¹
        have hP_l : Pπi * symProjSingle k d = symProjSingle k d := by
          simp only [symProjSingle, Matrix.mul_smul, Finset.mul_sum]
          congr 1; refine Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ fun q => ?_
          change permMat (d := d) π⁻¹ * permMat (d := d) q = permMat (d := d) (q * π⁻¹)
          exact permMat_mul (d := d) π⁻¹ q
        have hP_r : symProjSingle k d * Pπ = symProjSingle k d := by
          simp only [symProjSingle, Matrix.smul_mul, Finset.sum_mul]
          congr 1; refine Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun q => ?_
          change permMat (d := d) q * permMat (d := d) π = permMat (d := d) (π * q)
          exact permMat_mul (d := d) q π
        have hP_inv : Pπi * Pπ = 1 := by
          rw [show Pπi * Pπ = permMat (d := d) (π * π⁻¹) from permMat_mul π⁻¹ π, mul_inv_cancel]
          ext u v; by_cases h : u = v
          · subst h; simp [permMat, Matrix.one_apply]
          · have h' : ¬ ∀ i, u i = v i := fun hf => h (funext hf); simp [permMat, Matrix.one_apply, h, h']
        have hconj : ∀ (t : Fin k) (a b : Fin d), Pπ * Emat (π t) a b * Pπi = Emat t a b := by
          intro t a b; ext u v
          simp only [Matrix.mul_apply, Pπi, Pπ, permMat, Emat, Matrix.of_apply]
          let u' : Fin k → Fin d := fun j => u (π⁻¹ j)
          let v' : Fin k → Fin d := fun j => v (π⁻¹ j)
          rw [Finset.sum_eq_single v']
          · rw [Finset.sum_eq_single u']
            · have hu : ∀ j, u j = u' (π j) := fun j => by simp [u']
              have hv : ∀ j, v' j = v (π⁻¹ j) := fun _ => rfl
              simp only [if_pos hu, if_pos hv, one_mul, mul_one]
              congr 1; apply propext
              have h1 : u' (π t) = u t := by simp [u']
              have h2 : v' (π t) = v t := by simp [v']
              rw [h1, h2]
              constructor
              · rintro ⟨ha, hb, hrest⟩; refine ⟨ha, hb, fun j hj => ?_⟩
                simpa [u', v'] using hrest (π j) (fun h => hj (π.injective h))
              · rintro ⟨ha, hb, hrest⟩; refine ⟨ha, hb, fun j hj => ?_⟩
                have hne : π⁻¹ j ≠ t := fun h => hj (by simpa using congr_arg π h)
                exact hrest (π⁻¹ j) hne
            · intro w _ hw
              have hnot : ¬ ∀ j, u j = w (π j) := fun h => hw (funext fun j => by simpa [u'] using (h (π⁻¹ j)).symm)
              simp [hnot]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro w _ hw
            have hnot : ¬ ∀ j, w j = v (π⁻¹ j) := fun h => hw (funext h)
            rw [if_neg hnot, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hmat_eq : symProjSingle k d * Emat (π ⟨0, hk0⟩) i0 j0 * Emat (π ⟨1, by omega⟩) i1 j1 * Pπi =
            symProjSingle k d * (Pπ * Emat (π ⟨0, hk0⟩) i0 j0 * Pπi) * (Pπ * Emat (π ⟨1, by omega⟩) i1 j1 * Pπi) := by
          calc symProjSingle k d * Emat (π ⟨0, hk0⟩) i0 j0 * Emat (π ⟨1, by omega⟩) i1 j1 * Pπi
              = (symProjSingle k d * Pπ) * Emat (π ⟨0, hk0⟩) i0 j0 * (Pπi * Pπ) * Emat (π ⟨1, by omega⟩) i1 j1 * Pπi := by
                  rw [hP_r, hP_inv, Matrix.mul_one]
            _ = symProjSingle k d * (Pπ * Emat (π ⟨0, hk0⟩) i0 j0 * Pπi) * (Pπ * Emat (π ⟨1, by omega⟩) i1 j1 * Pπi) := by
                  simp only [Matrix.mul_assoc]
        calc
          (symProjSingle k d * Emat r i0 j0 * Emat s i1 j1).trace
              = (Pπi * (symProjSingle k d * Emat (π ⟨0, hk0⟩) i0 j0 * Emat (π ⟨1, by omega⟩) i1 j1)).trace := by
                rw [hπ0, hπ1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_l]
          _ = (symProjSingle k d * Emat (π ⟨0, hk0⟩) i0 j0 * Emat (π ⟨1, by omega⟩) i1 j1 * Pπi).trace := by
                rw [Matrix.trace_mul_comm]
          _ = (symProjSingle k d * (Pπ * Emat (π ⟨0, hk0⟩) i0 j0 * Pπi) *
               (Pπ * Emat (π ⟨1, by omega⟩) i1 j1 * Pπi)).trace := by
                rw [hmat_eq]
          _ = (symProjSingle k d * Emat ⟨0, hk0⟩ i0 j0 * Emat ⟨1, by omega⟩ i1 j1).trace := by
                rw [hconj, hconj]
      rw [htr_reidx]
      have hprod01 : Emat ⟨0, hk0⟩ i0 j0 * Emat ⟨1, by omega⟩ i1 j1 =
          Matrix.of fun u v =>
            if u ⟨0, hk0⟩ = i0 ∧ u ⟨1, by omega⟩ = i1 ∧ v ⟨0, hk0⟩ = j0 ∧ v ⟨1, by omega⟩ = j1 ∧
               ∀ t : Fin k, t.1 ≠ 0 → t.1 ≠ 1 → u t = v t then 1 else 0 := by
        ext u v
        simp only [Matrix.mul_apply, Emat, Matrix.of_apply]
        let w0 : Fin k → Fin d := fun t => if t = ⟨0, hk0⟩ then j0 else u t
        have h01' : (⟨0, hk0⟩ : Fin k) ≠ ⟨1, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
        rw [Finset.sum_eq_single w0]
        · by_cases hu0 : u ⟨0, hk0⟩ = i0
          · have h1 : w0 ⟨0, hk0⟩ = j0 := by simp [w0]
            have h2 : w0 ⟨1, by omega⟩ = u ⟨1, by omega⟩ := by simp [w0, h01'.symm]
            have h3 : ∀ t : Fin k, t ≠ ⟨0, hk0⟩ → u t = w0 t := fun t ht => by simp [w0, ht]
            simp only [hu0, h1, h2, if_pos h3, true_and, ↓reduceIte, one_mul]
            congr 1; apply propext
            constructor
            · rintro ⟨hu1, hv1, hrest⟩
              refine ⟨hu1, (hrest ⟨0, hk0⟩ h01').symm.trans h1, hv1, fun t ht0 ht1 => ?_⟩
              have hne0 : t ≠ ⟨0, hk0⟩ := fun h => ht0 (congr_arg Fin.val h)
              have hne1 : t ≠ ⟨1, by omega⟩ := fun h => ht1 (congr_arg Fin.val h)
              simpa [w0, hne0] using hrest t hne1
            · rintro ⟨hu1, hv0, hv1, hrest⟩
              refine ⟨hu1, hv1, fun t ht1 => ?_⟩
              by_cases ht0 : t = ⟨0, hk0⟩
              · subst ht0; exact h1.trans hv0.symm
              · simp [w0, ht0, hrest t (fun h => ht0 (Fin.ext h)) (fun h => ht1 (Fin.ext h))]
          · simp [hu0]
        · intro w _ hw
          have hnot : ¬ (u ⟨0, hk0⟩ = i0 ∧ w ⟨0, hk0⟩ = j0 ∧ ∀ t : Fin k, t ≠ ⟨0, hk0⟩ → u t = w t) := by
            rintro ⟨_, hw0, hrest⟩; apply hw; funext t
            by_cases ht : t = ⟨0, hk0⟩
            · subst ht; simp [w0, hw0]
            · simp [w0, ht, (hrest t ht).symm]
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [Matrix.mul_assoc, hprod01]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      have heq : ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
          symProjSingle k d x y *
            (if y ⟨0, hk0⟩ = i0 ∧ y ⟨1, by omega⟩ = i1 ∧ x ⟨0, hk0⟩ = j0 ∧ x ⟨1, by omega⟩ = j1 ∧
                ∀ t : Fin k, t.1 ≠ 0 → t.1 ≠ 1 → y t = x t then (1 : ℂ) else 0) =
          ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
            symProjSingle k d x y *
              (if x ⟨0, hk0⟩ = j0 ∧ x ⟨1, by omega⟩ = j1 ∧ y ⟨0, hk0⟩ = i0 ∧ y ⟨1, by omega⟩ = i1 ∧
                  ∀ t : Fin k, t.1 ≠ 0 → t.1 ≠ 1 → x t = y t then (1 : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        congr 1; congr 1; apply propext
        constructor
        · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h3, h4, h1, h2, fun t ht0 ht1 => (h5 t ht0 ht1).symm⟩
        · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨h3, h4, h1, h2, fun t ht0 ht1 => (h5 t ht0 ht1).symm⟩
      rw [heq, symProjSingle_twoCoord_trace k d hk hd0 j0 j1 i0 i1]
      congr 1
      by_cases h1 : i0 = j0 ∧ i1 = j1 <;> by_cases h2 : i0 = j1 ∧ i1 = j0 <;>
        simp [h1, h2, eq_comm, and_comm]
    have hsplit_rs : ∀ r : Fin k,
        ∑ s : Fin k, (symProjSingle k d * Emat r i0 j0 * Emat s i1 j1).trace =
        (if i0 = j1 ∧ i1 = j0 then (1 : ℂ) else 0) * ((symProjSingle k d).trace / (d : ℂ)) +
        ((k : ℂ) - 1) *
          (((if i0 = j0 ∧ i1 = j1 then (1 : ℂ) else 0) + (if i0 = j1 ∧ i1 = j0 then 1 else 0)) *
            ((symProjSingle k d).trace / ((d : ℂ) * ((d : ℂ) + 1)))) := by
      intro r
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r), hdiag_term r]
      congr 1
      have herase : ∑ s ∈ Finset.univ.erase r, (symProjSingle k d * Emat r i0 j0 * Emat s i1 j1).trace =
          ∑ _s ∈ Finset.univ.erase r,
            (((if i0 = j0 ∧ i1 = j1 then (1 : ℂ) else 0) + (if i0 = j1 ∧ i1 = j0 then 1 else 0)) *
              ((symProjSingle k d).trace / ((d : ℂ) * ((d : ℂ) + 1)))) :=
        Finset.sum_congr rfl fun s hs => hoff_term r s (Finset.ne_of_mem_erase hs).symm
      rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ r),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hk0, Nat.cast_one]
    simp_rw [hsplit_rs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  ext ⟨i0, i1⟩ ⟨j0, j1⟩
  rw [hcollapse]
  have h4 :
      ∑ x : Fin k → Fin d, ∑ y : Fin k → Fin d,
        (cL0 * P0 (x, i0) (y, j0) + cL1 * (k : ℂ) * (P0 * S0 * P0) (x, i0) (y, j0)) *
        (cM0 * P0 (x, i1) (y, j1) + cM1 * (k : ℂ) * (P0 * E0 * P0) (x, i1) (y, j1)) =
      cL0 * cM0 * (∑ x, ∑ y, P0 (x, i0) (y, j0) * P0 (x, i1) (y, j1)) +
      cL1 * cM0 * (k : ℂ) * (∑ x, ∑ y, (P0 * S0 * P0) (x, i0) (y, j0) * P0 (x, i1) (y, j1)) +
      cL0 * cM1 * (k : ℂ) * (∑ x, ∑ y, P0 (x, i0) (y, j0) * (P0 * E0 * P0) (x, i1) (y, j1)) +
      cL1 * cM1 * (((k : ℂ) ^ 2) * ∑ x, ∑ y, (P0 * S0 * P0) (x, i0) (y, j0) * (P0 * E0 * P0) (x, i1) (y, j1)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [h4, hI_val, hS_val, hE_val, hSE_val, ← hD_cast]
  simp only [wernerState, swapMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, Prod.mk.injEq, smul_eq_mul]
  have hdk1 : ((d + k - 1 : ℕ) : ℂ) = (d : ℂ) + (k : ℂ) - 1 := by
    have h1 : 1 ≤ d + k := by omega
    rw [Nat.cast_sub h1]; push_cast; ring
  have hc_simp : (c : ℂ) * ((((d : ℝ) ^ 2 + α * (d : ℝ))⁻¹ : ℝ) : ℂ) =
      (D_sym : ℂ) * ((wernerDenom (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ) : ℂ) / (denom_r : ℂ)) := by
    have hreal : c * ((d : ℝ) ^ 2 + α * (d : ℝ))⁻¹ =
        D_sym * (wernerDenom (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ) / denom_r) := by
      dsimp only [c]; exact mul_inv_cancel_right₀ hwd_pos.ne' _
    exact_mod_cast hreal
  have hI_coeff :
      cL0 * cM0 * (D_sym : ℂ) +
      cL1 * cM0 * (k : ℂ) * ((D_sym : ℂ) / (d : ℂ)) +
      cL0 * cM1 * (k : ℂ) * ((D_sym : ℂ) / (d : ℂ)) +
      cL1 * cM1 * ((k : ℂ) * ((k : ℂ) - 1) / ((d : ℂ) * ((d : ℂ) + 1)) * (D_sym : ℂ)) =
      (c : ℂ) * ((((d : ℝ) ^ 2 + α * (d : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [hc_simp]
    simp only [cL0, cL1, cM0, cM1, denom_r, wernerDenom]
    push_cast
    rw [hdk1]
    have h1 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
    have h2 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have h3 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h4' : (d : ℂ) + (k : ℂ) - 1 ≠ 0 := by
      have hpos : (0 : ℝ) < (d : ℝ) + (k : ℝ) - 1 := by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      exact_mod_cast hpos.ne'
    field_simp [h1, h2, h3, h4']
    ring
  have hF_coeff :
      cL1 * cM1 * (((k : ℂ) / (d : ℂ) + (k : ℂ) * ((k : ℂ) - 1) / ((d : ℂ) * ((d : ℂ) + 1))) * (D_sym : ℂ)) =
      (c : ℂ) * ((((d : ℝ) ^ 2 + α * (d : ℝ))⁻¹ : ℝ) : ℂ) * (α : ℂ) := by
    rw [hc_simp]
    simp only [α, wernerParam, cL1, cM1, denom_r]
    push_cast
    rw [hdk1]
    have h1 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd0)
    have h2 : (d : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
    have h3 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h4' : (d : ℂ) + (k : ℂ) - 1 ≠ 0 := by
      have hpos : (0 : ℝ) < (d : ℝ) + (k : ℝ) - 1 := by
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
        have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      exact_mod_cast hpos.ne'
    have h5 : (wernerDenom (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hdenom.ne'
    field_simp [h1, h2, h3, h4', h5]
    ring
  have hinv_cast : ((((d : ℝ) ^ 2 + α * (d : ℝ))⁻¹ : ℝ) : ℂ) =
      ((d : ℂ) ^ 2 + (wernerParam (d : ℝ) (k : ℝ) (l1 : ℝ) (m1 : ℝ) : ℂ) * (d : ℂ))⁻¹ := by
    dsimp only [α]; push_cast; rfl
  rw [hinv_cast] at hI_coeff hF_coeff
  dsimp only [α] at hI_coeff hF_coeff
  by_cases h1 : i0 = j0 ∧ i1 = j1 <;> by_cases h2 : i0 = j1 ∧ i1 = j0
  · simp only [if_pos h1, if_pos h2, mul_one, one_mul]
    linear_combination hI_coeff + hF_coeff
  · simp only [if_pos h1, if_neg h2, mul_one, one_mul, mul_zero, zero_mul, add_zero]
    linear_combination hI_coeff
  · simp only [if_neg h1, if_pos h2, mul_one, one_mul, mul_zero, zero_mul, zero_add, add_zero]
    linear_combination hF_coeff
  · simp only [if_neg h1, if_neg h2, mul_zero, zero_mul, add_zero]

end SymPower

end Entanglement
