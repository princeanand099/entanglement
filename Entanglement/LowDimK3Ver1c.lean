/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_8 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 20, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_9 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 21, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_10 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 22, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_11 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 23, by omega⟩ = true := by decide

end LowDimK3

end Entanglement
