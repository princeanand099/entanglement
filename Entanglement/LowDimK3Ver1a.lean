/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_0 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 12, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_1 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 13, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_2 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 14, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p1_3 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 15, by omega⟩ = true := by decide

end LowDimK3

end Entanglement
