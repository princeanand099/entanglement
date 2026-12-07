/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_4 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 55, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_5 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 58, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_6 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 61, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_7 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 64, by omega⟩ = true := by decide

end LowDimK3

end Entanglement
