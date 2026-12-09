# Module Inventory

134 library modules under `Entanglement/`, together with root `Entanglement.lean` and 3 standalone comparator modules under `comparator/` (138 `.lean` files, 35,948 lines total).

| Module / Family | Files | Contents |
| :--- | :---: | :--- |
| `Entanglement.Basic`, `Entanglement.MatrixInequalities` | 2 | Werner states, partial transpose, depolarizing monotonicity (`lemma_2_4_depolarizing_monotonicity`), block trace-norm (`lemma_2_5_block_traceNorm`), tensor-power sandwich (`lemma_2_6_tensorPower_sandwich`) |
| `Entanglement.ChoiOps`, `Entanglement.Splitting`, `Entanglement.Amplification`, `Entanglement.ChoiSandwich` | 4 | Bipartite Choi operations, splitting (`lemma_3_2_splitting`), amplification (`lemma_3_3_amplification`), Choi-sandwich criterion (`proposition_3_4_choi_sandwich`) |
| `Entanglement.SchurWeyl` | 1 | Contingency-matrix and Hermitian commutant counts (`theorem_1_2_contingency_counts_proof`), extreme-corner reduction (`proposition_4_1_extreme_corner`), Werner parameter formulas (`proposition_6_1_werner_params`) |
| `Entanglement.SymPowerAlgebra`, `SymPowerNat`, `SymPowerAff`, `SymPowerMul`, `SymPowerPack4`, `SymPowerSOS`, `SymPowerBridge`, `SymPowerChannel` | 8 | General $\mathrm{Sym}^k(\mathbb{C}^d) \otimes \mathbb{C}^d$ commutant multiplication, SOS lifting, and Choi channel bridge |
| `Entanglement.WalledBrauer`, `WalledBrauer31`, `WalledBrauer31Bridge`, `WalledBrauerCert` | 4 | $(3,1)$-walled Brauer algebra structure and certificate for all $d \ge 8$ (`proposition_5_2_walled_brauer_d_ge_8`) |
| `Entanglement.LowDimK2*` | 10 | $k = 2$ symmetric-power certificates for $d = 6$ (`proposition_6_1_d6`), $d = 7$ (`proposition_6_1_d7`), and $d = 8$ (`proposition_6_1_d8`) |
| `Entanglement.LowDimK3*` | 35 | $k = 3$ symmetric-power certificate for $d = 5$ (`proposition_6_1_d5` at $\alpha_*(5) = -99/491$) |
| `Entanglement.SymPowerCombMul`, `Entanglement.LowDimK8*` | 67 | $k = 8$ symmetric-power certificate for $d = 4$ over 262 double-coset orbits (`LowDimK8.proposition_6_1_d4` at $\alpha_*(4) = -14504/57661$) |
| `Entanglement.MainTheorems`, `Entanglement.SanityChecks`, `Entanglement.AuditAxioms` | 3 | Final $d \ge 4$ assembly (`theorem_1_1_npt_bound_entanglement_proof`, `corollary_1_3_universal_npt_bound_entanglement`), sanity checks, and `#print axioms` audit across 10 declarations |
| `comparator/ChallengeDefs.lean`, `comparator/Challenge.lean`, `comparator/Solution.lean` | 3 | Standalone statement definitions, locked zero-hypothesis theorems (`theorem_1_1_npt_bound_entanglement`, `theorem_1_2_contingency_counts`), and `lake comparator` entry point |
