# NPT Bound Entanglement via Symmetric-Power Choi Sandwiches

Prince Anand · December 2026

We prove in Lean 4 that Werner states $\rho(d, \alpha)$ in every local dimension $d \ge 4$ exhibit negative partial transpose (NPT) bound entanglement on the explicit nonempty interval $\alpha \in [\alpha_*(d), -1/d)$, where
$$\alpha_*(4) = -\frac{14504}{57661}, \quad \alpha_*(5) = -\frac{99}{491}, \quad \alpha_*(6) = -\frac{78}{433}, \quad \alpha_*(7) = -\frac{621}{3971}, \quad \alpha_*(8) = -\frac{62}{439},$$
and $\alpha_*(d) = -\frac{6}{5d + 7}$ for all $d \ge 9$.

For every $d \ge 4$ and $\alpha \in [\alpha_*(d), -1/d)$, the state $\rho(d, \alpha)$ is a valid density matrix, is strictly NPT, and is unconditionally undistillable under arbitrary separable operations: for every copy count $n \ge 1$, every separable operation $\mathcal{E}$ with $\operatorname{Tr}(\mathcal{E}(\rho(d,\alpha)^{\otimes n})) > 0$, and every maximally entangled two-qubit state $|\psi\rangle$, the normalized output $\tau = \mathcal{E}(\rho(d,\alpha)^{\otimes n}) / \operatorname{Tr}(\mathcal{E}(\rho(d,\alpha)^{\otimes n}))$ satisfies
$$\langle \psi | \tau | \psi \rangle \le \frac{1 + \sqrt{2}}{4} < \frac{1}{2}.$$

The proof combines a tensor-power Choi-sandwich amplification theorem for separable operations with explicit $U(d)$-equivariant sum-of-squares (SOS) certificates in the $(3,1)$-walled Brauer algebra ($d \ge 8$) and in the $\mathrm{Sym}^k(\mathbb{C}^d) \otimes \mathbb{C}^d$ commutant ($k = 2$ for $d \in \{6, 7, 8\}$, $k = 3$ for $d = 5$, and $k = 8$ for $d = 4$), together with the exact contingency-matrix and Hermitian commutant dimension counts $N(k) = 34k - 10$, $S(k) = 10k$, and $K(k) = 22k - 5$ for all $k \ge 2$.

## Lean formalization

The Lean 4 development (pinned to `v4.35.0` in `lean-toolchain`, with Mathlib4 and `leanprover/comparator` pinned in `lakefile.toml`) formalizes Theorem 1.1 (extended to all $d \ge 4$), Theorem 1.2, and Corollary 1.3 of the accompanying manuscript ([PDF](SymmetricPowerNPTBoundEntanglement.pdf), [LaTeX](symmetricpowernptboundentanglement.tex)) with no hypotheses and no external axioms across 138 Lean files (35,948 lines).

*Note on the manuscript:* Because the Lean 4 formalization was completed and extended to $d = 4$ after the manuscript was originally drafted, the accompanying PDF/LaTeX write-up may still contain minor repairable errors or discrepancies relative to the formal proof (in particular, the manuscript text currently covers $d \ge 5$, whereas the Lean formalization establishes all $d \ge 4$). The manuscript has been synced to the Lean formalization as closely as possible, and community pull requests to further align the exposition with the formal proof are welcome.

| Manuscript Result | Lean Declaration | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (NPT bound entanglement for all $d \ge 4$) | `Entanglement.theorem_1_1_npt_bound_entanglement_proof`, `theorem_1_1_npt_bound_entanglement` | `Entanglement/MainTheorems.lean`, `comparator/Challenge.lean` |
| Theorem 1.2 / Lemma 4.3 (Contingency & Hermitian commutant counts) | `Entanglement.theorem_1_2_contingency_counts_proof`, `theorem_1_2_contingency_counts` | `Entanglement/SchurWeyl.lean`, `comparator/Challenge.lean` |
| Corollary 1.3 (Existence of NPT bound entanglement for all $d \ge 4$) | `Entanglement.corollary_1_3_universal_npt_bound_entanglement` | `Entanglement/MainTheorems.lean` |
| Section 2 (Werner states, depolarizing monotonicity, matrix inequalities) | `wernerState_posSemidef`, `wernerState_isNPT`, `lemma_2_4_depolarizing_monotonicity`, `lemma_2_5_block_traceNorm`, `lemma_2_6_tensorPower_sandwich` | `Entanglement/Basic.lean`, `Entanglement/MatrixInequalities.lean` |
| Section 3 (Splitting, amplification, Choi-sandwich criterion: Prop. 3.4) | `lemma_3_2_splitting`, `lemma_3_3_amplification`, `proposition_3_4_choi_sandwich` | `Entanglement/Splitting.lean`, `Entanglement/Amplification.lean`, `Entanglement/ChoiOps.lean`, `Entanglement/ChoiSandwich.lean` |
| Section 4 (Schur–Weyl commutant & symmetric-power algebra) | `proposition_4_1_extreme_corner`, `lemma_4_2_dimension_arithmetic`, `bipartiteChoi_symJL_symJM_eq`, `choiApply_symJL_symJM_maxEnt` | `Entanglement/SchurWeyl.lean`, `Entanglement/SymPower*.lean` |
| Section 5 (Walled Brauer $(3,1)$ certificate for $d \ge 8$: Prop. 5.2) | `proposition_5_2_walled_brauer_d_ge_8` | `Entanglement/WalledBrauer*.lean` |
| Section 6 (Low-dimensional certificates: $d \in \{6, 7, 8\}$ at $k = 2$, $d = 5$ at $k = 3$, and $d = 4$ at $k = 8$) | `LowDimK2.proposition_6_1_d6`, `LowDimK2.proposition_6_1_d7`, `LowDimK2.proposition_6_1_d8`, `LowDimK3.proposition_6_1_d5`, `LowDimK8.proposition_6_1_d4` | `Entanglement/LowDimK2*.lean`, `Entanglement/LowDimK3*.lean`, `Entanglement/LowDimK8*.lean` |

## Setup

Install `elan` if `lake` is not already available, then clone and build:

```bash
git clone https://github.com/princeanand099/entanglement.git
cd entanglement
lake exe cache get
lake build Entanglement Solution
```

## Verification

```bash
sha256sum -c statement_lock.sha256
lake env lean Entanglement/AuditAxioms.lean
lake comparator
```

`Entanglement/AuditAxioms.lean` checks axiom dependencies across 10 headline declarations (`propext`, `Classical.choice`, `Quot.sound`); `lake comparator` checks the standalone challenge statements `theorem_1_1_npt_bound_entanglement` and `theorem_1_2_contingency_counts` in `comparator/Challenge.lean` against `comparator/Solution.lean`.

## Repository Documentation

- [`PROOF-PATH.md`](PROOF-PATH.md): Module dependency structure and proof architecture.
- [`PROGRESS.md`](PROGRESS.md): Module inventory (134 library modules across `Entanglement/`).
- [`EXTERNAL-AXIOMS.md`](EXTERNAL-AXIOMS.md): Axiom dependency record.
- [`ATTRIBUTION.md`](ATTRIBUTION.md) and [`CITATION.cff`](CITATION.cff): References and citation metadata.

## Citation

```bibtex
@misc{Anand2026NPTBoundEntanglement,
  author       = {Prince Anand},
  title        = {{NPT Bound Entanglement via Symmetric-Power Choi Sandwiches}},
  howpublished = {\url{https://github.com/princeanand099/entanglement}},
  month        = {December},
  year         = {2026}
}
```
