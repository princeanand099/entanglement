/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.LowDimK2Core

namespace Entanglement

namespace LowDimK2

set_option maxHeartbeats 2000000 in
lemma verifyRow2_6 : ∀ a : Fin 6, verifyRow2 ⟨a.1 + 36, by omega⟩ = true := by decide
set_option maxHeartbeats 2000000 in
lemma verifyRow2_7 : ∀ a : Fin 6, verifyRow2 ⟨a.1 + 42, by omega⟩ = true := by decide

end LowDimK2

end Entanglement
