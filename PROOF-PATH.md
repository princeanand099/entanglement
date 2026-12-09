# Proof Architecture

1. **Werner States, Separable Operations, and Matrix Inequalities (Section 2)**
   - `Basic` establishes the density-matrix properties (`wernerState_posSemidef`, `wernerState_trace`), strict NPT witness (`wernerState_isNPT`), $U(d)$-depolarizing closure (`wernerState_depolarize_eq`), and monotonicity of maximal Bell fidelity in $\alpha$ (`lemma_2_4_depolarizing_monotonicity`).
   - `MatrixInequalities` proves the block trace-norm estimate (`lemma_2_5_block_traceNorm`) and tensor-power operator sandwich bound (`lemma_2_6_tensorPower_sandwich`).

2. **Choi-Sandwich Undistillability Criterion (Section 3)**
   - `ChoiOps` constructs Choi operators, adjoint maps, and bipartite Choi tensor-power equivalences (`choiApply`, `choiAdjoint`, `choiTensorPower`, `bipartiteChoi`, `bipartiteChoi_posSemidef`).
   - `Splitting` (`lemma_3_2_splitting`), `Amplification` (`lemma_3_3_amplification`), and `ChoiSandwich` (`proposition_3_4_choi_sandwich`) reduce $n$-copy separable undistillability at a target Werner parameter $\alpha$ to finding a single-copy positive-map Choi sandwich pair $(J_L, J_M)$ satisfying exact PSD, partial-transpose, and contraction inequalities.

3. **Schur–Weyl Commutant and Symmetric-Power Algebra (Section 4)**
   - `SchurWeyl` proves the contingency-matrix and Hermitian commutant dimension formulas (`theorem_1_2_contingency_counts_proof`: $N(k) = 34k - 10$, $S(k) = 10k$, $K(k) = 22k - 5$ for $k \ge 2$), the extreme-corner reduction (`proposition_4_1_extreme_corner`), and the Werner parameter relations (`proposition_6_1_werner_params`).
   - `SymPowerAlgebra`, `SymPowerNat`, `SymPowerAff`, `SymPowerMul`, `SymPowerPack4`, `SymPowerSOS`, `SymPowerBridge`, and `SymPowerChannel` formalize the $\mathrm{Sym}^k(\mathbb{C}^d) \otimes \mathbb{C}^d$ commutant multiplication, SOS lifting, and bipartite Choi channel identities (`bipartiteChoi_symJL_symJM_eq`, `choiApply_symJL_symJM_maxEnt`).

4. **Asymptotic and Low-Dimensional Certificates (Sections 5–6)**
   - **All $d \ge 8$ (Section 5)**: `WalledBrauer`, `WalledBrauer31`, `WalledBrauer31Bridge`, and `WalledBrauerCert` verify the $(3,1)$-walled Brauer algebra SOS certificate, proving `proposition_5_2_walled_brauer_d_ge_8` at $\alpha = -6/(5d+7)$.
   - **$d \in \{6, 7, 8\}$ at $k = 2$**: `LowDimK2Base`, `LowDimK2Core`, `LowDimK2Ver0`–`LowDimK2Ver3`, and `LowDimK2D6`–`LowDimK2D8` (re-exported by `LowDimK2`) verify `proposition_6_1_d6` ($\alpha_*(6) = -78/433$), `proposition_6_1_d7` ($\alpha_*(7) = -621/3971$), and `proposition_6_1_d8` ($\alpha_*(8) = -62/439$).
   - **$d = 5$ at $k = 3$**: `LowDimK3Base`, `LowDimK3Core`, `LowDimK3Mul*`, `LowDimK3Reps*`, `LowDimK3Wit*`, `LowDimK3Plus`, `LowDimK3Minus`, `LowDimK3PT`, `LowDimK3Ver*`, and `LowDimK3` verify `proposition_6_1_d5` ($\alpha_*(5) = -99/491$).
   - **$d = 4$ at $k = 8$**: `SymPowerCombMul` together with the `LowDimK8*` family (262 double-coset orbits, combinatorial contraction and multiplication soundness, rational $J_+/J_-/Q^{\Gamma}$ data, affine/SOS certificate lifting, and $l_1 = 1/50$, $m_1 = 3/40$ bounds) proves `LowDimK8.proposition_6_1_d4` at $\alpha_*(4) = -14504/57661 < -1/4$.

5. **Main Theorems and Verification**
   - `MainTheorems` combines all five regimes ($d = 4$, $d = 5$, $d \in \{6, 7, 8\}$, and $d \ge 9$) with depolarizing monotonicity to prove `theorem_1_1_npt_bound_entanglement_proof` and `corollary_1_3_universal_npt_bound_entanglement` for every $d \ge 4$.
   - `SanityChecks` verifies non-vacuity and concrete evaluations of the locked definitions.
   - `AuditAxioms` prints axiom dependencies for 10 headline declarations.
   - `comparator/` provides standalone statement definitions (`ChallengeDefs.lean`), the locked zero-hypothesis statements (`Challenge.lean`), and the re-export entry point (`Solution.lean`) checked by `lake comparator`.
