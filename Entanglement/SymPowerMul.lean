/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.SymPowerSOS

/-!
# Computable Kernel-Verified Double-Coset Multiplication Engine

Wraps `wbOp_mul_of_fast_witness` and `symProj_wbOp_double_coset` into a pure
computable `Bool` checker `verifyDoubleCosetMul` so that `symOp` multiplication tables
for `k = 2` (`N = 58`) and `k = 3` (`N = 92`) are verified in the Lean 4 kernel with
kernel reduction only and zero manual per-pair proofs.
-/

open scoped Matrix BigOperators ComplexOrder

noncomputable section

namespace Entanglement

namespace SymPower

/-! ### 1. Bool Wrapper Around `wbOp_mul_of_fast_witness` -/

/-- Pure `Bool` checker for all 7 hypotheses of `wbOp_mul_of_fast_witness`. -/
def checkWBMul {n L : ℕ} (fuel : ℕ) (dual : Fin n → Bool)
    (π σ τ : Equiv.Perm (Fin n))
    (label : WBVert n → Fin (n + L))
    (loopRep : Fin L → Fin n) : Bool :=
  (List.finRange n).all (fun m => (label (wbAOut dual m)).1 == m.1) &&
  (List.finRange n).all (fun m => (label (wbBOut dual (τ m))).1 == m.1) &&
  (List.finRange L).all (fun ℓ => (label (2, loopRep ℓ)).1 == n + ℓ.1) &&
  (List.finRange n).all (fun m =>
    label (if dual m then (2, m) else (0, m)) ==
    label (if dual (π m) then (0, π m) else (2, π m))) &&
  (List.finRange n).all (fun m =>
    label (if dual m then (1, m) else (2, m)) ==
    label (if dual (σ m) then (2, σ m) else (1, σ m))) &&
  (List.finRange n).all (fun m => wbWalkReaches dual π σ fuel (wbAOut dual m) (wbBOut dual (τ m))) &&
  (List.finRange n).all (fun m => wbWalkReaches dual π σ fuel (2, m) (wbCanonVert dual loopRep (label (2, m))))

lemma wbOp_mul_of_checkWBMul {d n L : ℕ} (fuel : ℕ) (dual : Fin n → Bool)
    (π σ τ : Equiv.Perm (Fin n))
    (label : WBVert n → Fin (n + L))
    (loopRep : Fin L → Fin n)
    (h : checkWBMul fuel dual π σ τ label loopRep = true) :
    wbOp (d := d) dual π * wbOp (d := d) dual σ = (d : ℂ) ^ L • wbOp (d := d) dual τ := by
  simp only [checkWBMul, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact wbOp_mul_of_fast_witness fuel dual π σ τ label loopRep
    (fun m => Fin.ext (h1 m))
    (fun m => Fin.ext (h2 m))
    (fun ℓ => Fin.ext (h3 ℓ))
    h4 h5 h6 h7

/-! ### 2. Computable Witness Constructor for Walled Brauer Multiplication -/

/-- Walk alternating `wbStep1` / `wbStep2` from `u` until reaching an outer vertex (`u.1 ≠ 2`). -/
def wbWalkToOut {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ℕ → Bool → WBVert n → Fin n
  | 0, _, u => u.2
  | fuel + 1, use2, u =>
    if u.1 != 2 then u.2
    else wbWalkToOut dual π σ fuel (!use2) (if use2 then wbStep2 dual σ u else wbStep1 dual π u)

/-- Walk alternating `wbStep1` / `wbStep2` from internal vertex `(2, m)` to classify it as
either reaching an outer vertex `Sum.inl (t, j)` or closing a loop with minimum vertex `Sum.inr minM`. -/
def wbWalkClassifyMid {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ℕ → Bool → WBVert n → Fin n → Sum (WBVert n) (Fin n)
  | 0, _, _, minM => Sum.inr minM
  | fuel + 1, use2, u, minM =>
    if u.1 != 2 then Sum.inl u
    else
      let minM' := if u.2.1 < minM.1 then u.2 else minM
      wbWalkClassifyMid dual π σ fuel (!use2)
        (if use2 then wbStep2 dual σ u else wbStep1 dual π u) minM'

/-- Compute `(fwd, bwd)` candidate permutation from `(dual, π, σ)`. -/
def wbComputeFwd {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) (m : Fin n) : Fin n :=
  if dual m then
    wbWalkToOut dual π σ (2 * n + 2) false (wbStep2 dual σ (1, m))
  else
    wbWalkToOut dual π σ (2 * n + 2) true (wbStep1 dual π (0, m))

def wbComputeBwd {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) (j : Fin n) : Fin n :=
  if dual j then
    wbWalkToOut dual π σ (2 * n + 2) true (wbStep1 dual π (0, j))
  else
    wbWalkToOut dual π σ (2 * n + 2) false (wbStep2 dual σ (1, j))

/-- Compute distinct internal loop representatives (minimum vertex of each closed loop). -/
def wbComputeLoops {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  let raw := (List.finRange n).filterMap fun m =>
    match wbWalkClassifyMid dual π σ (2 * n + 2) false (2, m) m with
    | Sum.inl _ => none
    | Sum.inr minM => some minM
  raw.eraseDups

/-- Find index of `x` in `l : List (Fin n)`, defaulting to `0`. -/
def listFinIdx {n : ℕ} (l : List (Fin n)) (x : Fin n) : ℕ :=
  l.idxOf x

/-- Construct vertex labeling `WBVert n → Fin (n + loops.length)`. -/
def wbComputeLabel {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n))
    (bwd : Fin n → Fin n) (loops : List (Fin n)) (v : WBVert n) : Fin (n + loops.length) :=
  if v.1 == 0 then
    if dual v.2 then ⟨(bwd v.2).1, by omega⟩ else ⟨v.2.1, by omega⟩
  else if v.1 == 1 then
    if dual v.2 then ⟨v.2.1, by omega⟩ else ⟨(bwd v.2).1, by omega⟩
  else
    match wbWalkClassifyMid dual π σ (2 * n + 2) false v v.2 with
    | Sum.inl outV =>
      if outV.1 == 0 then
        if dual outV.2 then ⟨(bwd outV.2).1, by omega⟩ else ⟨outV.2.1, by omega⟩
      else
        if dual outV.2 then ⟨outV.2.1, by omega⟩ else ⟨(bwd outV.2).1, by omega⟩
    | Sum.inr minM =>
      let idx := listFinIdx loops minM
      if h : idx < loops.length then ⟨n + idx, by omega⟩ else ⟨0, by have := minM.2; omega⟩

/-! ### 3. Block-Matching Double-Coset Canonicalizer -/

/-- Block index `0..3` of `m : Fin (2 * k + 2)`. -/
def symBlock (k : ℕ) (m : Fin (2 * k + 2)) : Fin 4 :=
  if m.1 < k then 0
  else if m.1 < 2 * k then 1
  else if m.1 == 2 * k then 2
  else 3

/-- Match two `Fin k` blocks by sorting indices according to target block `symBlock k (f i)`. -/
def matchBlockPerm (k : ℕ) (f1 f2 : Fin k → Fin 4) : (Fin k → Fin k) × (Fin k → Fin k) :=
  let ord (f : Fin k → Fin 4) : List (Fin k) :=
    (List.finRange 4).flatMap fun s => (List.finRange k).filter fun i => f i == s
  let l1 := ord f1
  let l2 := ord f2
  let fwd (i : Fin k) : Fin k := l2.getD (l1.idxOf i) i
  let bwd (j : Fin k) : Fin k := l1.getD (l2.idxOf j) j
  (fwd, bwd)

/-- Compute candidate `(p0, p1, q0, q1)` in `S_k^4` such that `embedH k p0 p1 * πc * embedH k q0 q1 = τ`. -/
def computeDoubleCosetH (k : ℕ) (πc τ : Equiv.Perm (Fin (2 * k + 2))) :
    ((Fin k → Fin k) × (Fin k → Fin k)) ×
    ((Fin k → Fin k) × (Fin k → Fin k)) ×
    ((Fin k → Fin k) × (Fin k → Fin k)) ×
    ((Fin k → Fin k) × (Fin k → Fin k)) :=
  -- Right permutations `q0, q1` align `symBlock k (τ i)` with `symBlock k (πc (q i))`
  let q0 := matchBlockPerm k (fun i => symBlock k (τ ⟨i.1, by omega⟩))
                             (fun i => symBlock k (πc ⟨i.1, by omega⟩))
  let q1 := matchBlockPerm k (fun i => symBlock k (τ ⟨k + i.1, by omega⟩))
                             (fun i => symBlock k (πc ⟨k + i.1, by omega⟩))
  let qH (m : Fin (2 * k + 2)) : Fin (2 * k + 2) :=
    if h0 : m.1 < k then ⟨(q0.1 ⟨m.1, h0⟩).1, by omega⟩
    else if h1 : m.1 < 2 * k then ⟨k + (q1.1 ⟨m.1 - k, by omega⟩).1, by omega⟩
    else m
  -- Now `σ := πc ∘ qH` has the same target block as `τ` on every `m`; align within target blocks 0 and 1!
  let findImg (base : ℕ) (hbase : base + k ≤ 2 * k + 2) (targetFn : Fin (2 * k + 2) → Fin (2 * k + 2))
      (srcFn : Fin (2 * k + 2) → Fin (2 * k + 2)) (i : Fin k) : Fin k :=
    match (List.finRange (2 * k + 2)).find? (fun m => (srcFn m).1 == base + i.1) with
    | some m =>
      let y := targetFn m
      if h : y.1 - base < k then ⟨y.1 - base, h⟩ else i
    | none => i
  let p0_fwd := findImg 0 (by omega) (fun m => τ m) (fun m => πc (qH m))
  let p0_bwd := findImg 0 (by omega) (fun m => πc (qH m)) (fun m => τ m)
  let p1_fwd := findImg k (by omega) (fun m => τ m) (fun m => πc (qH m))
  let p1_bwd := findImg k (by omega) (fun m => πc (qH m)) (fun m => τ m)
  ((p0_fwd, p0_bwd), (p1_fwd, p1_bwd), q0, q1)

/-- Check that `(f, g)` are mutual inverses on `Fin m`. -/
def isPermPair {m : ℕ} (f g : Fin m → Fin m) : Bool :=
  (List.finRange m).all (fun i => g (f i) == i) &&
  (List.finRange m).all (fun i => f (g i) == i)

/-- Build `Equiv.Perm (Fin m)` from a verified `isPermPair`. -/
def permOfPair {m : ℕ} (f g : Fin m → Fin m) (h : isPermPair f g = true) : Equiv.Perm (Fin m) where
  toFun := f
  invFun := g
  left_inv i := by
    simp only [isPermPair, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq] at h
    exact h.1 i
  right_inv i := by
    simp only [isPermPair, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
      beq_iff_eq] at h
    exact h.2 i

/-- Verify a single `(πa, embedH k h0 h1, πb) → (c, L)` composition step in `Bool`. -/
def verifySingleHStep {k N : ℕ} (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (a b c : Fin N) (h0 h1 : Equiv.Perm (Fin k)) (L : ℕ) : Bool :=
  let dual := symDual k
  let π1 := π a
  let π2 := embedH k 1 h1 * π b * embedH k h0 1
  let fwd := wbComputeFwd dual π1 π2
  let bwd := wbComputeBwd dual π1 π2
  if hperm : isPermPair fwd bwd = true then
    let τ := permOfPair fwd bwd hperm
    let loops := wbComputeLoops dual π1 π2
    if hL : loops.length = L then
      let loopRep : Fin L → Fin (2 * k + 2) := fun ℓ => loops[ℓ.1]'(by omega)
      let label : WBVert (2 * k + 2) → Fin (2 * k + 2 + L) := fun v =>
        let r := wbComputeLabel dual π1 π2 bwd loops v
        ⟨r.1, by have := r.2; omega⟩
      if checkWBMul (2 * (2 * k + 2) + 2) dual π1 π2 τ label loopRep then
        let ((p0, p1, q0, q1)) := computeDoubleCosetH k (π c) τ
        if hp0 : isPermPair p0.1 p0.2 = true then
          if hp1 : isPermPair p1.1 p1.2 = true then
            if hq0 : isPermPair q0.1 q0.2 = true then
              if hq1 : isPermPair q1.1 q1.2 = true then
                let P := embedH k (permOfPair p0.1 p0.2 hp0) (permOfPair p1.1 p1.2 hp1)
                let Q := embedH k (permOfPair q0.1 q0.2 hq0) (permOfPair q1.1 q1.2 hq1)
                (List.finRange (2 * k + 2)).all fun m => (P * π c * Q) m == τ m
              else false
            else false
          else false
        else false
      else false
    else false
  else false

/-- Soundness of `verifySingleHStep`: proves the exact `symProj` double-coset product! -/
lemma symProj_wbOp_mul_of_verifySingleHStep {k d N : ℕ}
    (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (a b c : Fin N) (h0 h1 : Equiv.Perm (Fin k)) (L : ℕ)
    (h : verifySingleHStep π a b c h0 h1 L = true) :
    symProj k d * (wbOp (d := d) (symDual k) (π a) *
      (wbOp (d := d) (symDual k) (embedH k h0 h1) * wbOp (d := d) (symDual k) (π b))) * symProj k d =
    (d : ℂ) ^ L • (symProj k d * wbOp (d := d) (symDual k) (π c) * symProj k d) := by
  rw [wbOp_embedH_mul_any k d h0 h1 (π b)]
  unfold verifySingleHStep at h
  dsimp only at h
  split_ifs at h with hperm hL hchk hp0 hp1 hq0 hq1
  have hmul := wbOp_mul_of_checkWBMul (d := d) _ _ _ _ _ _ _ hchk
  rw [hmul, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  have hτ_eq : embedH k (permOfPair _ _ hp0) (permOfPair _ _ hp1) * π c *
      embedH k (permOfPair _ _ hq0) (permOfPair _ _ hq1) = permOfPair _ _ hperm :=
    Equiv.ext h
  rw [← hτ_eq]
  exact symProj_wbOp_double_coset k d _ _ _ _ (π c)

/-- Verify a full `(a, b)` product in the `symOp` basis using an explicit `List` of `H`-elements
covering `Finset.univ : Finset (Perm (Fin k) × Perm (Fin k))`. -/
lemma symOp_mul_of_hList {k d N : ℕ}
    (scale : Fin N → ℚ) (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (hscale_ne : ∀ c : Fin N, scale c ≠ 0)
    (a b : Fin N)
    (hOut : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → Fin N × ℕ)
    (hstep : ∀ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      verifySingleHStep π a b (hOut h).1 h.1 h.2 (hOut h).2 = true)
    (intScale : ℚ) (entries : List (Fin N × ℤ))
    (hcoeff : ∀ c : Fin N,
      (scale a * scale b / ((Nat.factorial k : ℚ) * (Nat.factorial k : ℚ))) *
        (∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          if (hOut h).1 = c then ((d : ℚ) ^ (hOut h).2) / scale c else 0) =
      intScale * (entries.foldr (fun (p : Fin N × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0)) :
    symOp k d (scale a) (π a) * symOp k d (scale b) (π b) =
    ((intScale : ℚ) : ℂ) • intLinComb (fun c => symOp k d (scale c) (π c)) entries := by
  rw [symOp_mul_eq_sum_H]
  have hsum : ∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      symProj k d * (wbOp (d := d) (symDual k) (π a) *
        (wbOp (d := d) (symDual k) (embedH k h.1 h.2) * wbOp (d := d) (symDual k) (π b))) * symProj k d =
      ∑ c : Fin N,
        ((∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          if (hOut h).1 = c then (((d : ℚ) ^ (hOut h).2 / scale c : ℚ) : ℂ) else 0)) •
        symOp k d (scale c) (π c) := by
    have hterm : ∀ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        symProj k d * (wbOp (d := d) (symDual k) (π a) *
          (wbOp (d := d) (symDual k) (embedH k h.1 h.2) * wbOp (d := d) (symDual k) (π b))) * symProj k d =
        ∑ c : Fin N,
          (if (hOut h).1 = c then (((d : ℚ) ^ (hOut h).2 / scale c : ℚ) : ℂ) else 0) •
            symOp k d (scale c) (π c) := by
      intro h
      rw [symProj_wbOp_mul_of_verifySingleHStep π a b (hOut h).1 h.1 h.2 (hOut h).2 (hstep h)]
      rw [Finset.sum_eq_single (hOut h).1]
      · simp only [↓reduceIte, symOp, smul_smul]
        congr 1
        have hne : ((scale (hOut h).1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hscale_ne (hOut h).1
        push_cast; field_simp [hne]
      · intro c _ hc; simp [Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
  rw [hsum, Finset.smul_sum]
  have hrhs : ((intScale : ℚ) : ℂ) • intLinComb (fun c => symOp k d (scale c) (π c)) entries =
      ∑ c : Fin N,
        (((intScale * (entries.foldr (fun (p : Fin N × ℤ) (acc : ℚ) =>
            if p.1 = c then (p.2 : ℚ) + acc else acc) 0) : ℚ) : ℂ)) •
          symOp k d (scale c) (π c) := by
    have hlin : ∀ (l : List (Fin N × ℤ)), intLinComb (fun c => symOp k d (scale c) (π c)) l =
        ∑ c : Fin N,
          ((l.foldr (fun (p : Fin N × ℤ) (acc : ℚ) =>
              if p.1 = c then (p.2 : ℚ) + acc else acc) 0 : ℚ) : ℂ) •
            symOp k d (scale c) (π c) := by
      intro l
      induction l with
      | nil => simp [intLinComb]
      | cons p rest ih =>
        rcases p with ⟨c0, m0⟩
        simp only [intLinComb, List.foldr_cons] at ih ⊢
        rw [ih]
        have hsingle : ((m0 : ℤ) : ℂ) • symOp k d (scale c0) (π c0) =
            ∑ c : Fin N, (if c0 = c then ((m0 : ℤ) : ℂ) else 0) • symOp k d (scale c) (π c) := by
          rw [Finset.sum_eq_single c0]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : c0 = c
        · subst h; simp only [↓reduceIte, ← add_smul]; congr 1; push_cast; ring
        · simp [h]
    rw [hlin entries, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [smul_smul]; congr 1; push_cast; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul]
  congr 1
  have hc := congr_arg (fun q : ℚ => (q : ℂ)) (hcoeff c)
  simpa only [Rat.cast_mul, Rat.cast_sum, apply_ite (fun q : ℚ => (q : ℂ)), Rat.cast_zero] using hc

/-! ### 4. Stabilizer Double-Coset Reduction (`RStab(a) \ H / LStab(b)`) -/

/-- Check that `(r0, r1)` lies in the right stabilizer of `πa` modulo left `H` (witnessed by `u0, u1`). -/
def isRStab {k : ℕ} (πa : Equiv.Perm (Fin (2 * k + 2)))
    (r0 r1 u0 u1 : Equiv.Perm (Fin k)) : Bool :=
  (List.finRange (2 * k + 2)).all fun m =>
    (embedH k r0 1 * πa * embedH k 1 r1) m == (embedH k 1 u1 * πa * embedH k u0 1) m

/-- Check that `(l0, l1)` lies in the left stabilizer of `πb` modulo right `H` (witnessed by `v0, v1`). -/
def isLStab {k : ℕ} (πb : Equiv.Perm (Fin (2 * k + 2)))
    (l0 l1 v0 v1 : Equiv.Perm (Fin k)) : Bool :=
  (List.finRange (2 * k + 2)).all fun m =>
    (embedH k 1 l1 * πb * embedH k l0 1) m == (embedH k v0 1 * πb * embedH k 1 v1) m

lemma symProj_wbOp_mul_embedH_of_isRStab {k d : ℕ} (πa : Equiv.Perm (Fin (2 * k + 2)))
    (r0 r1 u0 u1 : Equiv.Perm (Fin k)) (h : isRStab πa r0 r1 u0 u1 = true) :
    symProj k d * wbOp (d := d) (symDual k) πa * wbOp (d := d) (symDual k) (embedH k r0 r1) =
    symProj k d * wbOp (d := d) (symDual k) πa := by
  simp only [isRStab, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  have hEq : embedH k r0 1 * πa * embedH k 1 r1 = embedH k 1 u1 * πa * embedH k u0 1 := Equiv.ext h
  rw [Matrix.mul_assoc, wbOp_mul_embedH_any, hEq, ← wbOp_embedH_mul_any, ← Matrix.mul_assoc,
    symProj_mul_embedH]

lemma embedH_mul_wbOp_symProj_of_isLStab {k d : ℕ} (πb : Equiv.Perm (Fin (2 * k + 2)))
    (l0 l1 v0 v1 : Equiv.Perm (Fin k)) (h : isLStab πb l0 l1 v0 v1 = true) :
    wbOp (d := d) (symDual k) (embedH k l0 l1) * wbOp (d := d) (symDual k) πb * symProj k d =
    wbOp (d := d) (symDual k) πb * symProj k d := by
  simp only [isLStab, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at h
  have hEq : embedH k 1 l1 * πb * embedH k l0 1 = embedH k v0 1 * πb * embedH k 1 v1 := Equiv.ext h
  rw [wbOp_embedH_mul_any, hEq, ← wbOp_mul_embedH_any, Matrix.mul_assoc, embedH_mul_symProj]

lemma symProj_wbOp_mul_orbit_eq {k d : ℕ} (πa πb : Equiv.Perm (Fin (2 * k + 2)))
    (h0 h1 r0 r1 u0 u1 l0 l1 v0 v1 : Equiv.Perm (Fin k))
    (hr : isRStab πa r0 r1 u0 u1 = true)
    (hl : isLStab πb l0 l1 v0 v1 = true) :
    symProj k d * (wbOp (d := d) (symDual k) πa *
      (wbOp (d := d) (symDual k) (embedH k (l0 * h0 * r0) (r1 * h1 * l1)) *
       wbOp (d := d) (symDual k) πb)) * symProj k d =
    symProj k d * (wbOp (d := d) (symDual k) πa *
      (wbOp (d := d) (symDual k) (embedH k h0 h1) *
       wbOp (d := d) (symDual k) πb)) * symProj k d := by
  have hfact : wbOp (d := d) (symDual k) (embedH k (l0 * h0 * r0) (r1 * h1 * l1)) =
      wbOp (d := d) (symDual k) (embedH k r0 r1) *
      wbOp (d := d) (symDual k) (embedH k h0 h1) *
      wbOp (d := d) (symDual k) (embedH k l0 l1) := by
    rw [wbOp_embedH_mul, wbOp_embedH_mul]; simp only [mul_assoc]
  rw [hfact]
  calc
    symProj k d * (wbOp (d := d) (symDual k) πa *
        (wbOp (d := d) (symDual k) (embedH k r0 r1) *
         wbOp (d := d) (symDual k) (embedH k h0 h1) *
         wbOp (d := d) (symDual k) (embedH k l0 l1) *
         wbOp (d := d) (symDual k) πb)) * symProj k d
        = (symProj k d * wbOp (d := d) (symDual k) πa * wbOp (d := d) (symDual k) (embedH k r0 r1)) *
          wbOp (d := d) (symDual k) (embedH k h0 h1) *
          (wbOp (d := d) (symDual k) (embedH k l0 l1) * wbOp (d := d) (symDual k) πb * symProj k d) := by
          simp only [Matrix.mul_assoc]
    _ = (symProj k d * wbOp (d := d) (symDual k) πa) *
          wbOp (d := d) (symDual k) (embedH k h0 h1) *
          (wbOp (d := d) (symDual k) πb * symProj k d) := by
          rw [symProj_wbOp_mul_embedH_of_isRStab πa r0 r1 u0 u1 hr,
              embedH_mul_wbOp_symProj_of_isLStab πb l0 l1 v0 v1 hl]
    _ = symProj k d * (wbOp (d := d) (symDual k) πa *
        (wbOp (d := d) (symDual k) (embedH k h0 h1) * wbOp (d := d) (symDual k) πb)) * symProj k d := by
          simp only [Matrix.mul_assoc]

/-! ### 5. Fast O(1)-Target Double-Coset Multiplication Engine -/

/-- Fast alternating walk reachability with early exit on non-internal outer vertices. -/
def wbWalkReachesFastAux {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ℕ → Bool → WBVert n → WBVert n → Bool
  | 0, _, u, target => u == target
  | fuel + 1, use2, u, target =>
      if u == target then true
      else if u.1 != 2 then false
      else wbWalkReachesFastAux dual π σ fuel (!use2)
        (if use2 then wbStep2 dual σ u else wbStep1 dual π u) target

/-- Single-step-then-walk reachability from an arbitrary (possibly outer) vertex `u`. -/
def wbWalkFromFast {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n))
    (fuel : ℕ) (use2 : Bool) (u target : WBVert n) : Bool :=
  if u == target then true
  else wbWalkReachesFastAux dual π σ fuel (!use2)
    (if use2 then wbStep2 dual σ u else wbStep1 dual π u) target

lemma wbWalkReachesFastAux_imp_aux {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) :
    ∀ (fuel : ℕ) (use2 : Bool) (u target : WBVert n),
      wbWalkReachesFastAux dual π σ fuel use2 u target = true →
      wbWalkReachesAux dual π σ fuel use2 u target = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro use2 u target h
    exact h
  | succ fuel ih =>
    intro use2 u target h
    simp only [wbWalkReachesFastAux] at h
    simp only [wbWalkReachesAux, Bool.or_eq_true]
    by_cases heq : (u == target) = true
    · exact Or.inl heq
    · rw [if_neg heq] at h
      by_cases hout : (u.1 != 2) = true
      · rw [if_pos hout] at h; exact absurd h (by decide)
      · rw [if_neg hout] at h
        exact Or.inr (ih (!use2) _ target h)

lemma wbWalkFromFast_imp_reaches {n : ℕ} (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n))
    (fuel : ℕ) (use2 : Bool) (u target : WBVert n)
    (h : wbWalkFromFast dual π σ fuel use2 u target = true) :
    wbWalkReaches dual π σ (fuel + 1) u target = true := by
  have haux : wbWalkReachesAux dual π σ (fuel + 1) use2 u target = true := by
    unfold wbWalkFromFast at h
    simp only [wbWalkReachesAux, Bool.or_eq_true]
    by_cases heq : (u == target) = true
    · exact Or.inl heq
    · rw [if_neg heq] at h
      exact Or.inr (wbWalkReachesFastAux_imp_aux dual π σ fuel (!use2) _ target h)
  unfold wbWalkReaches
  cases use2 <;> simp [haux]

def checkWBMulFast {n L : ℕ} (fuel : ℕ) (dual : Fin n → Bool)
    (π σ τ : Equiv.Perm (Fin n))
    (label : WBVert n → Fin (n + L))
    (loopRep : Fin L → Fin n) : Bool :=
  (List.finRange n).all (fun m => (label (wbAOut dual m)).1 == m.1) &&
  (List.finRange n).all (fun m => (label (wbBOut dual (τ m))).1 == m.1) &&
  (List.finRange L).all (fun ℓ => (label (2, loopRep ℓ)).1 == n + ℓ.1) &&
  (List.finRange n).all (fun m =>
    label (if dual m then (2, m) else (0, m)) ==
    label (if dual (π m) then (0, π m) else (2, π m))) &&
  (List.finRange n).all (fun m =>
    label (if dual m then (1, m) else (2, m)) ==
    label (if dual (σ m) then (2, σ m) else (1, σ m))) &&
  (List.finRange n).all (fun m =>
    wbWalkFromFast dual π σ fuel (dual m) (wbAOut dual m) (wbBOut dual (τ m))) &&
  (List.finRange n).all (fun m =>
    let target := wbCanonVert dual loopRep (label (2, m))
    wbWalkFromFast dual π σ fuel false (2, m) target ||
    wbWalkFromFast dual π σ fuel true (2, m) target)

lemma wbOp_mul_of_checkWBMulFast {d n L : ℕ} (fuel : ℕ) (dual : Fin n → Bool)
    (π σ τ : Equiv.Perm (Fin n))
    (label : WBVert n → Fin (n + L))
    (loopRep : Fin L → Fin n)
    (h : checkWBMulFast fuel dual π σ τ label loopRep = true) :
    wbOp (d := d) dual π * wbOp (d := d) dual σ = (d : ℂ) ^ L • wbOp (d := d) dual τ := by
  simp only [checkWBMulFast, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  refine wbOp_mul_of_fast_witness (fuel + 1) dual π σ τ label loopRep
    (fun m => Fin.ext (h1 m))
    (fun m => Fin.ext (h2 m))
    (fun ℓ => Fin.ext (h3 ℓ))
    h4 h5
    (fun m => wbWalkFromFast_imp_reaches dual π σ fuel (dual m) _ _ (h6 m))
    (fun m => ?_)
  rcases h7 m with hf | ht
  · exact wbWalkFromFast_imp_reaches dual π σ fuel false _ _ hf
  · exact wbWalkFromFast_imp_reaches dual π σ fuel true _ _ ht

def wbComputeFwdFast {n : ℕ} (fuel : ℕ) (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) (m : Fin n) : Fin n :=
  if dual m then
    wbWalkToOut dual π σ fuel false (wbStep2 dual σ (1, m))
  else
    wbWalkToOut dual π σ fuel true (wbStep1 dual π (0, m))

def wbComputeLoopsFast {n : ℕ} (fuel : ℕ) (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  let raw := (List.finRange n).filterMap fun m =>
    match wbWalkClassifyMid dual π σ fuel false (2, m) m with
    | Sum.inl _ => none
    | Sum.inr minM => some minM
  raw.eraseDups

def wbComputeLoopsFastL {n : ℕ} (fuel L : ℕ) (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n)) : List (Fin n) :=
  if L == 0 then [] else wbComputeLoopsFast fuel dual π σ

def wbComputeLabelFast {n : ℕ} (fuel : ℕ) (dual : Fin n → Bool) (π σ : Equiv.Perm (Fin n))
    (bwd : Fin n → Fin n) (loops : List (Fin n)) (v : WBVert n) : Fin (n + loops.length) :=
  if v.1 == 0 then
    if dual v.2 then ⟨(bwd v.2).1, by omega⟩ else ⟨v.2.1, by omega⟩
  else if v.1 == 1 then
    if dual v.2 then ⟨v.2.1, by omega⟩ else ⟨(bwd v.2).1, by omega⟩
  else
    match wbWalkClassifyMid dual π σ fuel false v v.2 with
    | Sum.inl outV =>
      if outV.1 == 0 then
        if dual outV.2 then ⟨(bwd outV.2).1, by omega⟩ else ⟨outV.2.1, by omega⟩
      else
        if dual outV.2 then ⟨outV.2.1, by omega⟩ else ⟨(bwd outV.2).1, by omega⟩
    | Sum.inr minM =>
      let idx := listFinIdx loops minM
      if h : idx < loops.length then ⟨n + idx, by omega⟩ else ⟨0, by have := minM.2; omega⟩

/-- Fast kernel verifier for a single `(π a, embedH k h0 h1, π b) → (c, L)` step using an
explicit `sPerm : Fin M → Equiv.Perm (Fin k)` table so `τ' = embedH * π c * embedH` is O(1). -/
def verifySingleHStepFast {k M N : ℕ} (sPerm : Fin M → Equiv.Perm (Fin k))
    (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (a b c : Fin N) (h0 h1 : Equiv.Perm (Fin k)) (L : ℕ) : Bool :=
  let dual := symDual k
  let fuel := 2 * k + 3
  let π1 := π a
  let π2 := embedH k 1 h1 * π b * embedH k h0 1
  let πc := π c
  let τval : Fin (2 * k + 2) → Fin (2 * k + 2) := wbComputeFwdFast fuel dual π1 π2
  match (List.finRange M).find? (fun i =>
      (List.finRange k).all fun m =>
        symBlock k (πc ⟨(sPerm i m).1, by have := (sPerm i m).isLt; omega⟩) ==
        symBlock k (τval ⟨m.1, by omega⟩)) with
  | none => false
  | some q0 =>
    match (List.finRange M).find? (fun i =>
        (List.finRange k).all fun m =>
          symBlock k (πc ⟨k + (sPerm i m).1, by have := (sPerm i m).isLt; omega⟩) ==
          symBlock k (τval ⟨k + m.1, by omega⟩)) with
    | none => false
    | some q1 =>
      let pcq := πc * embedH k (sPerm q0) (sPerm q1)
      match (List.finRange M).find? (fun i =>
          (List.finRange (2 * k + 2)).all fun m =>
            let y := pcq m
            if h : y.1 < k then (sPerm i ⟨y.1, h⟩).1 == (τval m).1 else true) with
      | none => false
      | some p0 =>
        match (List.finRange M).find? (fun i =>
            (List.finRange (2 * k + 2)).all fun m =>
              let y := pcq m
              if h : k ≤ y.1 ∧ y.1 < 2 * k then
                k + (sPerm i ⟨y.1 - k, by omega⟩).1 == (τval m).1
              else true) with
        | none => false
        | some p1 =>
          let τ' := embedH k (sPerm p0) (sPerm p1) * πc * embedH k (sPerm q0) (sPerm q1)
          let loops : List (Fin (2 * k + 2)) := wbComputeLoopsFastL fuel L dual π1 π2
          if hL : loops.length = L then
            let loopRep : Fin L → Fin (2 * k + 2) := fun ℓ => loops[ℓ.1]'(by omega)
            let label : WBVert (2 * k + 2) → Fin (2 * k + 2 + L) := fun v =>
              let r := wbComputeLabelFast fuel dual π1 π2 τ'.symm loops v
              ⟨r.1, by have := r.2; omega⟩
            checkWBMulFast fuel dual π1 π2 τ' label loopRep
          else false

lemma symProj_wbOp_mul_of_verifySingleHStepFast {k d M N : ℕ}
    (sPerm : Fin M → Equiv.Perm (Fin k))
    (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (a b c : Fin N) (h0 h1 : Equiv.Perm (Fin k)) (L : ℕ)
    (h : verifySingleHStepFast sPerm π a b c h0 h1 L = true) :
    symProj k d * (wbOp (d := d) (symDual k) (π a) *
      (wbOp (d := d) (symDual k) (embedH k h0 h1) * wbOp (d := d) (symDual k) (π b))) * symProj k d =
    (d : ℂ) ^ L • (symProj k d * wbOp (d := d) (symDual k) (π c) * symProj k d) := by
  rw [wbOp_embedH_mul_any k d h0 h1 (π b)]
  unfold verifySingleHStepFast at h
  dsimp only at h
  split at h
  · exact absurd h (by decide)
  · split at h
    · exact absurd h (by decide)
    · split at h
      · exact absurd h (by decide)
      · split at h
        · exact absurd h (by decide)
        · split at h
          · have hmul := wbOp_mul_of_checkWBMulFast (d := d) _ _ _ _ _ _ _ h
            rw [hmul, Matrix.mul_smul, Matrix.smul_mul]
            congr 1
            exact symProj_wbOp_double_coset k d _ _ _ _ (π c)
          · exact absurd h (by decide)

lemma symOp_mul_of_hListFast {k d M N : ℕ}
    (sPerm : Fin M → Equiv.Perm (Fin k))
    (scale : Fin N → ℚ) (π : Fin N → Equiv.Perm (Fin (2 * k + 2)))
    (hscale_ne : ∀ c : Fin N, scale c ≠ 0)
    (a b : Fin N)
    (hOut : Equiv.Perm (Fin k) × Equiv.Perm (Fin k) → Fin N × ℕ)
    (hstep : ∀ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      verifySingleHStepFast sPerm π a b (hOut h).1 h.1 h.2 (hOut h).2 = true)
    (intScale : ℚ) (entries : List (Fin N × ℤ))
    (hcoeff : ∀ c : Fin N,
      (scale a * scale b / ((Nat.factorial k : ℚ) * (Nat.factorial k : ℚ))) *
        (∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          if (hOut h).1 = c then ((d : ℚ) ^ (hOut h).2) / scale c else 0) =
      intScale * (entries.foldr (fun (p : Fin N × ℤ) (acc : ℚ) => if p.1 = c then (p.2 : ℚ) + acc else acc) 0)) :
    symOp k d (scale a) (π a) * symOp k d (scale b) (π b) =
    ((intScale : ℚ) : ℂ) • intLinComb (fun c => symOp k d (scale c) (π c)) entries := by
  rw [symOp_mul_eq_sum_H]
  have hsum : ∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
      symProj k d * (wbOp (d := d) (symDual k) (π a) *
        (wbOp (d := d) (symDual k) (embedH k h.1 h.2) * wbOp (d := d) (symDual k) (π b))) * symProj k d =
      ∑ c : Fin N,
        ((∑ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
          if (hOut h).1 = c then (((d : ℚ) ^ (hOut h).2 / scale c : ℚ) : ℂ) else 0)) •
        symOp k d (scale c) (π c) := by
    have hterm : ∀ h : Equiv.Perm (Fin k) × Equiv.Perm (Fin k),
        symProj k d * (wbOp (d := d) (symDual k) (π a) *
          (wbOp (d := d) (symDual k) (embedH k h.1 h.2) * wbOp (d := d) (symDual k) (π b))) * symProj k d =
        ∑ c : Fin N,
          (if (hOut h).1 = c then (((d : ℚ) ^ (hOut h).2 / scale c : ℚ) : ℂ) else 0) •
            symOp k d (scale c) (π c) := by
      intro h
      rw [symProj_wbOp_mul_of_verifySingleHStepFast sPerm π a b (hOut h).1 h.1 h.2 (hOut h).2 (hstep h)]
      rw [Finset.sum_eq_single (hOut h).1]
      · simp only [↓reduceIte, symOp, smul_smul]
        congr 1
        have hne : ((scale (hOut h).1 : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hscale_ne (hOut h).1
        push_cast; field_simp [hne]
      · intro c _ hc; simp [Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
  rw [hsum, Finset.smul_sum]
  have hrhs : ((intScale : ℚ) : ℂ) • intLinComb (fun c => symOp k d (scale c) (π c)) entries =
      ∑ c : Fin N,
        (((intScale * (entries.foldr (fun (p : Fin N × ℤ) (acc : ℚ) =>
            if p.1 = c then (p.2 : ℚ) + acc else acc) 0) : ℚ) : ℂ)) •
          symOp k d (scale c) (π c) := by
    have hlin : ∀ (l : List (Fin N × ℤ)), intLinComb (fun c => symOp k d (scale c) (π c)) l =
        ∑ c : Fin N,
          ((l.foldr (fun (p : Fin N × ℤ) (acc : ℚ) =>
              if p.1 = c then (p.2 : ℚ) + acc else acc) 0 : ℚ) : ℂ) •
            symOp k d (scale c) (π c) := by
      intro l
      induction l with
      | nil => simp [intLinComb]
      | cons p rest ih =>
        rcases p with ⟨c0, m0⟩
        simp only [intLinComb, List.foldr_cons] at ih ⊢
        rw [ih]
        have hsingle : ((m0 : ℤ) : ℂ) • symOp k d (scale c0) (π c0) =
            ∑ c : Fin N, (if c0 = c then ((m0 : ℤ) : ℂ) else 0) • symOp k d (scale c) (π c) := by
          rw [Finset.sum_eq_single c0]
          · simp
          · intro c _ hc; simp [Ne.symm hc]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hsingle, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        by_cases h : c0 = c
        · subst h; simp only [↓reduceIte, ← add_smul]; congr 1; push_cast; ring
        · simp [h]
    rw [hlin entries, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => by rw [smul_smul]; congr 1; push_cast; rfl
  rw [hrhs]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [smul_smul]
  congr 1
  have hc := congr_arg (fun q : ℚ => (q : ℂ)) (hcoeff c)
  simpa only [Rat.cast_mul, Rat.cast_sum, apply_ite (fun q : ℚ => (q : ℂ)), Rat.cast_zero] using hc

end SymPower

end Entanglement
