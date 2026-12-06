/-
Copyright (c) 2026 Prince Anand. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Prince Anand
-/
import Entanglement.MainTheorems
import Entanglement.SanityChecks
import Entanglement.LowDimK8

/-!
# Axiom Audit

Prints the exact kernel axioms of every headline theorem and supporting proposition.
Every declaration MUST depend exclusively on a subset of
`[propext, Classical.choice, Quot.sound]`.
-/

#print axioms Entanglement.theorem_1_1_npt_bound_entanglement_proof
#print axioms Entanglement.theorem_1_2_contingency_counts_proof
#print axioms Entanglement.corollary_1_3_universal_npt_bound_entanglement
#print axioms Entanglement.proposition_3_4_choi_sandwich
#print axioms Entanglement.proposition_5_2_walled_brauer_d_ge_8
#print axioms Entanglement.LowDimK8.proposition_6_1_d4
#print axioms Entanglement.LowDimK3.proposition_6_1_d5
#print axioms Entanglement.LowDimK2.proposition_6_1_d6
#print axioms Entanglement.LowDimK2.proposition_6_1_d7
#print axioms Entanglement.LowDimK2.proposition_6_1_d8
