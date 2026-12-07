/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p0_6 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 6, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p0_7 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 7, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p0_8 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 8, by omega⟩ = true := by decide

end LowDimK3

end Entanglement
