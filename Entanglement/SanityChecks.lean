/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement

/-!
# Sanity Checks (Non-Vacuity & Small-Case Unit Tests)
-/

open Entanglement

/-- Concrete non-vacuity checks for `alphaStar d < -1/d` and `wernerState` properties. -/
example : alphaStar 5 < -(1 : ℝ) / 5 := by unfold alphaStar; norm_num
example : alphaStar 6 < -(1 : ℝ) / 6 := by unfold alphaStar; norm_num
example : alphaStar 7 < -(1 : ℝ) / 7 := by unfold alphaStar; norm_num
example : alphaStar 8 < -(1 : ℝ) / 8 := by unfold alphaStar; norm_num
example : alphaStar 9 < -(1 : ℝ) / 9 := by unfold alphaStar; norm_num
example : (wernerState 5 (alphaStar 5)).PosSemidef :=
  wernerState_posSemidef 5 (by omega) (alphaStar 5) (by unfold alphaStar; norm_num)
    (by unfold alphaStar; norm_num)
example : IsNPT (wernerState 5 (alphaStar 5)) :=
  wernerState_isNPT 5 (by omega) (alphaStar 5) (by unfold alphaStar; norm_num)
    (by unfold alphaStar; norm_num)
