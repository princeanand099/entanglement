/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Soundness of Base-`B` Limb Packing (`Acc8` / `Vec8`) for `d = 4, k = 8`

Proves the base-`B` positional limb extraction and injectivity theorems used to lift
the pure-Core `Acc8` (`B = 2^416`) and `Vec8` (`B = 2^40`) `decide +kernel` certificates
to exact integer and natural-number coefficient identities over all `262` basis elements:

1. `evalLimb_add`: `evalLimb B (f + g) = evalLimb B f + evalLimb B g`.
2. `evalLimb_single`: `evalLimb B (fun s => if s = r then v else 0) = v * B ^ r.1`.
3. `limb_extract_eq`: If `∀ s : Fin m, c s < B`, then for every `r : Fin m`,
   `(evalLimb B c / B ^ r.1) % B = c r`.
4. `evalLimb_injective`: If `∀ s, c₁ s < B` and `∀ s, c₂ s < B` and
   `evalLimb B c₁ = evalLimb B c₂`, then `c₁ = c₂`.
5. `signed_limb_extract_eq`: If `∀ s, p s < B` and `∀ s, n s < B`, then
   `Int.ofNat ((evalLimb B p / B ^ r.1) % B) - Int.ofNat ((evalLimb B n / B ^ r.1) % B) = (p r : ℤ) - (n r : ℤ)`.
-/

open scoped BigOperators

namespace Entanglement.LowDimK8

/-- Positional base-`B` encoding of `m` slots `c : Fin m → ℕ`. -/
def evalLimb {m : ℕ} (B : ℕ) (c : Fin m → ℕ) : ℕ :=
  ∑ r : Fin m, c r * B ^ r.1

lemma evalLimb_zero {m : ℕ} (B : ℕ) : evalLimb (m := m) B (fun _ => 0) = 0 := by
  simp [evalLimb]

lemma evalLimb_add {m : ℕ} (B : ℕ) (c₁ c₂ : Fin m → ℕ) :
    evalLimb B (fun r => c₁ r + c₂ r) = evalLimb B c₁ + evalLimb B c₂ := by
  simp only [evalLimb, add_mul, Finset.sum_add_distrib]

lemma evalLimb_single {m : ℕ} (B : ℕ) (r : Fin m) (v : ℕ) :
    evalLimb B (fun s => if s = r then v else 0) = v * B ^ r.1 := by
  simp only [evalLimb]
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr; simp [hsr]
  · intro hm; exact absurd (Finset.mem_univ r) hm

/-- Low-order prefix bound: `∑_{i < k} c i * B ^ i < B ^ k` when every `c i < B` and `0 < B`. -/
lemma sum_lt_pow_of_lt {k : ℕ} (B : ℕ) (c : ℕ → ℕ) (hc : ∀ i < k, c i < B) :
    ∑ i ∈ Finset.range k, c i * B ^ i < B ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hlt : ∑ i ∈ Finset.range k, c i * B ^ i < B ^ k :=
      ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
    have hck : c k + 1 ≤ B := hc k (Nat.lt_succ_self k)
    calc ∑ i ∈ Finset.range k, c i * B ^ i + c k * B ^ k
        < B ^ k + c k * B ^ k := Nat.add_lt_add_right hlt _
      _ = (c k + 1) * B ^ k := by ring
      _ ≤ B * B ^ k := Nat.mul_le_mul_right _ hck
      _ = B ^ (k + 1) := by rw [pow_succ']

/-- **Positional Base-`B` Limb Extraction Theorem**:
If every slot satisfies `c s < B`, then `(evalLimb B c / B ^ r.1) % B = c r`. -/
theorem limb_extract_eq {m : ℕ} (B : ℕ) (c : Fin m → ℕ) (hc : ∀ s : Fin m, c s < B) (r : Fin m) :
    (evalLimb B c / B ^ r.1) % B = c r := by
  have hBpos : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (hc r)
  have hpow_pos : 0 < B ^ r.1 := Nat.pow_pos hBpos
  let low : ℕ := ∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r.1), c s * B ^ s.1
  let high : ℕ := ∑ s ∈ Finset.univ.filter (fun s : Fin m => r.1 < s.1), c s * B ^ (s.1 - r.1 - 1)
  have hsplit : evalLimb B c = low + (c r + high * B) * B ^ r.1 := by
    have h1 : evalLimb B c =
        (∑ s ∈ Finset.univ.filter (fun s : Fin m => s.1 < r.1), c s * B ^ s.1) +
        (∑ s ∈ Finset.univ.filter (fun s : Fin m => ¬ s.1 < r.1), c s * B ^ s.1) := by
      unfold evalLimb
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun s : Fin m => s.1 < r.1) _).symm
    have h2 :
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => ¬ s.1 < r.1), c s * B ^ s.1 =
        c r * B ^ r.1 + ∑ s ∈ Finset.univ.filter (fun s : Fin m => r.1 < s.1), c s * B ^ s.1 := by
      have hge : Finset.univ.filter (fun s : Fin m => ¬ s.1 < r.1) =
          insert r (Finset.univ.filter (fun s : Fin m => r.1 < s.1)) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hge, Finset.sum_insert (by simp)]
    have h3 :
        ∑ s ∈ Finset.univ.filter (fun s : Fin m => r.1 < s.1), c s * B ^ s.1 =
        high * B * B ^ r.1 := by
      simp only [high, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      have hexp : s.1 - r.1 - 1 + 1 + r.1 = s.1 := by omega
      calc c s * B ^ s.1 = c s * B ^ (s.1 - r.1 - 1 + 1 + r.1) := by rw [hexp]
        _ = c s * (B ^ (s.1 - r.1 - 1) * B * B ^ r.1) := by rw [pow_add, pow_add, pow_one]
        _ = c s * B ^ (s.1 - r.1 - 1) * B * B ^ r.1 := by ring
    rw [h1, h2, h3]
    dsimp only [low]
    ring
  have hlow_lt : low < B ^ r.1 := by
    let c' : ℕ → ℕ := fun i => if hi : i < m then c ⟨i, hi⟩ else 0
    have hlow_eq : low = ∑ i ∈ Finset.range r.1, c' i * B ^ i := by
      dsimp only [low]
      refine Finset.sum_bij (fun s _ => s.1) ?_ ?_ ?_ ?_
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        exact Finset.mem_range.mpr hs
      · intro s₁ _ s₂ _ hEq; exact Fin.ext hEq
      · intro i hi
        have hir : i < r.1 := Finset.mem_range.mp hi
        have him : i < m := Nat.lt_trans hir r.2
        exact ⟨⟨i, him⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hir⟩, rfl⟩
      · intro s _
        simp [c', s.2]
    rw [hlow_eq]
    exact sum_lt_pow_of_lt B c' (fun i hi => by
      have him : i < m := Nat.lt_trans hi r.2
      simp [c', him, hc ⟨i, him⟩])
  rw [hsplit, Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hlow_lt, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc r)]

/-- **Positional Base-`B` Limb Injectivity**:
Two slot vectors bounded by `B` with equal `evalLimb` values are identical. -/
theorem evalLimb_injective {m : ℕ} (B : ℕ) (c₁ c₂ : Fin m → ℕ)
    (h₁ : ∀ s : Fin m, c₁ s < B) (h₂ : ∀ s : Fin m, c₂ s < B)
    (hEq : evalLimb B c₁ = evalLimb B c₂) : c₁ = c₂ := by
  funext r
  have := congr_arg (fun x => (x / B ^ r.1) % B) hEq
  rwa [limb_extract_eq B c₁ h₁ r, limb_extract_eq B c₂ h₂ r] at this

/-- **Signed Limb Extraction Theorem**:
Extracting positive and negative limbs recovers the exact signed integer difference `(p r : ℤ) - (n r : ℤ)`. -/
theorem signed_limb_extract_eq {m : ℕ} (B : ℕ) (p n : Fin m → ℕ)
    (hp : ∀ s : Fin m, p s < B) (hn : ∀ s : Fin m, n s < B) (r : Fin m) :
    Int.ofNat ((evalLimb B p / B ^ r.1) % B) - Int.ofNat ((evalLimb B n / B ^ r.1) % B) =
    (p r : ℤ) - (n r : ℤ) := by
  rw [limb_extract_eq B p hp r, limb_extract_eq B n hn r]
  rfl

end Entanglement.LowDimK8
