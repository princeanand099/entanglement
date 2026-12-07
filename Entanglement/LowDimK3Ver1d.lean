/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_12 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 24, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_13 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 25, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_14 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 26, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_15 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 27, by omega⟩ = true := by decide

end LowDimK3

end Entanglement
