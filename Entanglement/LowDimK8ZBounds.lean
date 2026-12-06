/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK8Types
import Entanglement.LowDimK8QPTData
import Entanglement.LowDimK8JPData
import Entanglement.LowDimK8JMData
set_option maxRecDepth 32000
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace Entanglement.LowDimK8

/-- Bound `M183 = 2^183` for all `ZCol` entries across `QPT`, `JP`, `JM`. -/
def M183 : Nat := Nat.pow 2 183

def zcolBoundB (M : Nat) (z : ZCol) : Bool :=
  (z.z0.natAbs ≤ M) && (z.z1.natAbs ≤ M) && (z.z2.natAbs ≤ M) && (z.z3.natAbs ≤ M) &&
  (z.z4.natAbs ≤ M) && (z.z5.natAbs ≤ M) && (z.z6.natAbs ≤ M) && (z.z7.natAbs ≤ M) &&
  (z.z8.natAbs ≤ M) && (z.z9.natAbs ≤ M) && (z.z10.natAbs ≤ M) && (z.z11.natAbs ≤ M) &&
  (z.z12.natAbs ≤ M) && (z.z13.natAbs ≤ M) && (z.z14.natAbs ≤ M) && (z.z15.natAbs ≤ M)

theorem zcols_QPT_bound_ok : Zcols_QPT.all (zcolBoundB M183) = true := by decide +kernel
theorem zcols_JP_bound_ok : Zcols_JP.all (zcolBoundB M183) = true := by decide +kernel
theorem zcols_JM_bound_ok : Zcols_JM.all (zcolBoundB M183) = true := by decide +kernel

end Entanglement.LowDimK8
