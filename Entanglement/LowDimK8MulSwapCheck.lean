/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Comb
import Entanglement.LowDimK8Haff
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

def B_swap01 : Mat4 := ⟨0, 8, 0, 0, 8, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1⟩

def checkSwapCol (pow : Pow33) : List Mat4 → List Nat → Bool
  | A :: as, p :: ps => (mulClosedFormVec pow A B_swap01 4 == unpackToVec8 pow 130 p Vec8.zero) && checkSwapCol pow as ps
  | [], [] => true
  | _, _ => false

theorem swap01_col_p0_ok : checkSwapCol (mkPow33 B40) (mats8.take 66) (mulSwap01Col.take 66) = true := by decide +kernel
theorem swap01_col_p1_ok : checkSwapCol (mkPow33 B40) ((mats8.drop 66).take 66) ((mulSwap01Col.drop 66).take 66) = true := by decide +kernel
theorem swap01_col_p2_ok : checkSwapCol (mkPow33 B40) ((mats8.drop 132).take 66) ((mulSwap01Col.drop 132).take 66) = true := by decide +kernel
theorem swap01_col_p3_ok : checkSwapCol (mkPow33 B40) ((mats8.drop 198).take 64) ((mulSwap01Col.drop 198).take 64) = true := by decide +kernel

end Entanglement.LowDimK8
