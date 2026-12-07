/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_0 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 43, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_1 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 46, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_2 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 49, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_3 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 52, by omega⟩ = true := by decide

end LowDimK3

end Entanglement
