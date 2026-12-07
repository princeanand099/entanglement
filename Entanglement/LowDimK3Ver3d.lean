/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK3Core

namespace Entanglement

namespace LowDimK3

set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_12 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 79, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_13 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 82, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_14 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 85, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_15 : ∀ a : Fin 3, verifyCanonRow3 ⟨a.1 + 88, by omega⟩ = true := by decide
set_option maxHeartbeats 4000000 in
lemma verifyCanonRow3_p3_16 : ∀ a : Fin 1, verifyCanonRow3 ⟨a.1 + 91, by omega⟩ = true := by decide

end LowDimK3

end Entanglement
