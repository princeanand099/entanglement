/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8BoundsBase
import Entanglement.LowDimK8Bounds0
import Entanglement.LowDimK8Bounds1
import Entanglement.LowDimK8Bounds2
import Entanglement.LowDimK8Bounds3
import Entanglement.LowDimK8ZBounds
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

def totalPackAcc : Acc8 :=
  exp_pack_0 |>.add exp_pack_1 |>.add exp_pack_2 |>.add exp_pack_3

theorem totalPackAcc_lt_B44 :
    checkPackBound (mkPow33 B64) totalPackAcc B44 262 = true := by
  decide +kernel

end Entanglement.LowDimK8
