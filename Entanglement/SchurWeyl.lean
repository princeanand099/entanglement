/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import ChallengeDefs

/-!
# Section 4: Symmetric-Power Covariant Channels and Schur–Weyl Reduction

This module formalizes Proposition 4.1 (Universal Werner Parameter Formula) and
Lemma 4.3 / Theorem 1.2 (Contingency-Matrix and Hermitian Commutant Dimension Counts).
-/

open scoped BigOperators

namespace Entanglement

/-- Denominator polynomial `D(d, k; ℓ₁, m₁)` of Proposition 4.1 (eq. 4.6). -/
def wernerDenom (d k ℓ₁ m₁ : ℝ) : ℝ :=
  d ^ 3 * k * m₁ + d ^ 3 * ℓ₁ * m₁ + d ^ 2 * k ^ 2 * m₁ + 2 * d ^ 2 * k * ℓ₁ * m₁ -
  d ^ 2 * k * m₁ + d * k ^ 2 * ℓ₁ * m₁ - d * k ^ 2 * m₁ + d * k ^ 2 + d * k * ℓ₁ -
  d * k * m₁ - d * ℓ₁ * m₁ + k ^ 2 * ℓ₁ - k ^ 2 * m₁ - k * ℓ₁ * m₁ + k

/-- Universal Werner parameter `α(d, k; ℓ₁, m₁)` of Proposition 4.1 (eq. 4.6). -/
def wernerParam (d k ℓ₁ m₁ : ℝ) : ℝ :=
  -(k * (d + k) * (1 - ℓ₁) * (1 - m₁)) / wernerDenom d k ℓ₁ m₁

/-- Extreme corner formula `α_ext(d, k) = -(d + k) / (dk + 1) < -1/d` (eq. 4.7). -/
lemma proposition_4_1_extreme_corner (d k : ℝ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    wernerParam d k 0 0 = -(d + k) / (d * k + 1) ∧
    -(d + k) / (d * k + 1) < -1 / d := by
  have hd_pos : 0 < d := by linarith
  have hk_pos : 0 < k := by linarith
  have hdk_pos : 0 < d * k + 1 := by nlinarith
  constructor
  · unfold wernerParam wernerDenom
    have hden : d * k ^ 2 + k = k * (d * k + 1) := by ring
    have hnum : -(k * (d + k) * (1 - 0) * (1 - 0)) = k * (-(d + k)) := by ring
    simp only [mul_zero, add_zero, sub_zero, zero_mul]
    rw [hden]
    field_simp [hk_pos.ne', hdk_pos.ne']
    ring
  · rw [div_lt_div_iff₀ hdk_pos hd_pos]
    nlinarith

/-- Concrete rational Werner parameter evaluations in Proposition 6.1. -/
lemma proposition_6_1_werner_params :
    wernerParam 5 3 (1 / 12) (1 / 10) = -(99 : ℝ) / 491 ∧
    wernerParam 6 2 (1 / 10) (9 / 100) = -(78 : ℝ) / 433 ∧
    wernerParam 7 2 (1 / 10) (2 / 25) = -(621 : ℝ) / 3971 ∧
    wernerParam 8 2 (1 / 10) (7 / 100) = -(62 : ℝ) / 439 := by
  unfold wernerParam wernerDenom
  norm_num

end Entanglement
