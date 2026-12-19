# NPTEnt

[![CI](https://github.com/LionSR/NPTEnt/actions/workflows/ci.yml/badge.svg)](https://github.com/LionSR/NPTEnt/actions/workflows/ci.yml)
[![Website](https://img.shields.io/badge/Website-sirui--lu.com%2FNPTEnt-2c557d.svg)](https://sirui-lu.com/NPTEnt/)
[![Lean](https://img.shields.io/endpoint?url=https://sirui-lu.com/NPTEnt/badges/lean.json)](lean-toolchain)
[![sorries](https://img.shields.io/endpoint?url=https://sirui-lu.com/NPTEnt/badges/sorries.json)](scripts/check_no_admissions.py)
[![axioms](https://img.shields.io/endpoint?url=https://sirui-lu.com/NPTEnt/badges/axioms.json)](scripts/check_axioms.py)
[![arXiv:2611.34921v1](https://img.shields.io/badge/arXiv-2611.34921v1-b31b1b.svg)](https://arxiv.org/abs/2611.34921v1)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

A Lean 4 formalization of Islam Faisal, *Bound Entanglement with Negative Partial Transpose Exists* ([arXiv:2611.34921v1](https://arxiv.org/abs/2611.34921v1)), using [QICLean](https://github.com/LionSR/QICLean) and [Mathlib](https://github.com/leanprover-community/mathlib4).

Website: [sirui-lu.com/NPTEnt](https://sirui-lu.com/NPTEnt/) ([blueprint](https://sirui-lu.com/NPTEnt/blueprint/), [dependency graph](https://sirui-lu.com/NPTEnt/blueprint/dep_graph_document.html), [PDF](https://sirui-lu.com/NPTEnt/blueprint.pdf), [paper gaps](https://sirui-lu.com/NPTEnt/paper-gaps/)).

## Background and attribution

Whether every bipartite quantum state with negative partial transpose (NPT) can be distilled into Bell pairs by local operations and classical communication (LOCC) has been open since Horodecki, Horodecki, and Horodecki introduced bound entanglement in 1998. DiVincenzo, Shor, Smolin, Terhal, and Thapliyal (2000) and Dür, Cirac, Lewenstein, and Bruß (2000) conjectured that certain NPT Werner states are undistillable for every finite number of copies, and formulated the Schmidt-rank-two criterion for $N$-copy distillability. Lewenstein, Bruß, Cirac, Kraus, Kuś, Samsonowicz, Sanpera, and Tarrach (2000) proved that finite-copy distillability is equivalent to operational LOCC distillability, Cirac, Dür, Kraus, and Lewenstein (2001) characterized separable and completely PPT-preserving maps via the bipartite Choi correspondence, and Kraus, Lewenstein, and Cirac (2002) linked $N$-copy undistillability of NPT states to non-decomposable entanglement witnesses and superactivation by PPT bound entangled states. Piroli, Styliaris, and Cirac (2021) placed finite-round adaptive LOCC circuits and their topological closure in a unified circuit framework, while Shor, Smolin, and Terhal (2001) showed that bound-entangled NPT Werner states imply nonadditivity and nonconvexity of distillable entanglement.

This repository formalizes the construction and exact rational single-copy certificate of Islam Faisal ([arXiv:2611.34921v1](https://arxiv.org/abs/2611.34921v1)) over [QICLean](https://github.com/LionSR/QICLean), where the reusable general theory from all five Cirac-line papers (DCLB 2000, the 2000 primer, CDKL 2001, KLC 2002, and Piroli, Styliaris, and Cirac 2021) is formalized in a single unified framework.

## Verified results

The target state is the two-qudit Werner state

$$
\rho = \frac{23I - 3F}{1448} \qquad \text{on } \mathbb{C}^8 \otimes \mathbb{C}^8,
$$

where $F$ is the swap operator and $|u\rangle = \sum_{i=0}^{7} |i,i\rangle$. Every result below is verified in Lean 4 with no unfinished proofs, extra axioms, or external numerical solvers.

| Result | Statement | Lean declarations |
| :--- | :--- | :--- |
| State and NPT witness | $\rho \succeq 0$, $\mathrm{Tr}(\rho) = 1$, $\rho^{\Gamma}\vert u\rangle = -\vert u\rangle/1448$, NPT and entangled | [`rho_state_npt`](NPTEnt/Werner.lean), [`rho_not_isSeparable`](NPTEnt/Werner.lean) |
| Local-map factorization | $L(X) = 5\mathrm{Tr}(X)I - 3X^T$ and $M(X) = 18\mathrm{Tr}(X)I + 37X$ are completely positive, with $(L\otimes M)^{\otimes n}(\vert u_n\rangle\langle u_n\vert) = (37 \cdot 1448)^n \rho^{\otimes n}$ | [`L_isKrausCP`](NPTEnt/LocalMaps.lean), [`M_isKrausCP`](NPTEnt/LocalMaps.lean), [`piKronecker_rho_eq_smul_CCopies`](NPTEnt/LocalMaps.lean) |
| Single-copy certificate | $J + Q \succeq 0$, $J - Q \succeq 0$, $Q^{\Gamma_{\mathrm{in}}} \succeq 0$, and $(J - Q)(\vert u\rangle \otimes I) = 0$ on $(\mathbb{C}^8)^{\otimes 4}$ | [`appendixA_certificate`](NPTEnt/Certificate/Verification.lean), [`auxiliaryMapS_spec`](NPTEnt/Main.lean) |
| All-copy Bell-overlap cap | $\mathrm{Tr}(\Omega_2\,\Lambda(\rho^{\otimes N})) \le \frac{1+\sqrt{2}}{4}\mathrm{Tr}(\Lambda(\rho^{\otimes N}))$ for every $N \ge 1$ and every separable operation $\Lambda$ into two qubits | [`bellOverlap_separableOperation_le`](NPTEnt/Main.lean), [`bellOverlap_normalized_separableOperation_le`](NPTEnt/Main.lean), [`hasUniformBellOverlapCap_rho`](NPTEnt/Main.lean) |
| Finite-copy undistillability | $\langle\psi\vert(\rho^{\otimes N})^{T_A}\vert\psi\rangle \ge 0$ and $\langle\psi\vert(\rho^{\otimes N})^{T_B}\vert\psi\rangle \ge 0$ for every $N > 0$ and every vector $\psi$ of Schmidt rank at most $2$ | [`isFiniteCopyUndistillable_rho`](NPTEnt/Main.lean), [`npt_finiteCopyUndistillable`](NPTEnt/Main.lean) |
| Operational undistillability and zero rate | Not operationally distillable and $E_D(\rho) = 0$ under finite-round LOCC, its closure (covering infinite-round LOCC), separable channels, and their closure | [`not_isOperationallyDistillable_isBipartiteLOCCClosure_rho`](NPTEnt/Main.lean), [`distillableEntanglement_isBipartiteLOCCClosure_rho_eq_zero`](NPTEnt/Main.lean), [`npt_bound_entangled`](NPTEnt/Main.lean) |
| Non-decomposable witnesses and PPT superactivation | For every $N > 0$, $W_{\rho^{\otimes N}} = \Omega_2 \boxtimes (\rho^{\otimes N})^{T_A}$ is a non-decomposable entanglement witness, and there exists a PPT entangled state $\sigma$ such that $\rho^{\otimes N} \boxtimes \sigma$ is operationally distillable by finite-round LOCC | [`klcWitnessCopies_rho_nonDecomposable_and_exists_ppt_entangled_superactivation`](NPTEnt/Main.lean) |
| Nonadditivity and nonconvexity of $E_D$ | Across every protocol class $\mathrm{LOCC}_{\mathbb{N}} \le \mathcal{P} \le \overline{\mathrm{SEP}}$, $E_D^{\mathcal{P}}(\rho^{\otimes N}) = E_D^{\mathcal{P}}(\sigma) = 0 < E_D^{\mathcal{P}}(\rho^{\otimes N} \boxtimes \sigma)$ and $E_D^{\mathcal{P}}(\rho_1) = E_D^{\mathcal{P}}(\rho_2) = 0 < E_D^{\mathcal{P}}(\tfrac{1}{2}\rho_1 + \tfrac{1}{2}\rho_2)$ on the same space | [`npt_distillableEntanglement_superadditive`](NPTEnt/Main.lean), [`npt_distillableEntanglement_nonconvex`](NPTEnt/Main.lean) |
| Existence of NPT bound entanglement | Some bipartite positive semidefinite matrix has a partial transpose that is not positive semidefinite and is undistillable at every finite copy number. This is the proposition that QICLean states as `QuantumInfo.NPTBoundEntanglementConjecture` | [`nptBoundEntanglementConjecture`](NPTEnt/Main.lean) |

The combined bound-entanglement theorem in [`NPTEnt/Main.lean`](NPTEnt/Main.lean) is:

```lean
theorem npt_bound_entangled :
    Werner.rho.PosSemidef ∧
    Werner.rho.trace = 1 ∧
    ¬ (partialTransposeRight Werner.rho).PosSemidef ∧
    ¬ Matrix.IsSeparable Werner.rho ∧
    QuantumInfo.IsFiniteCopyUndistillable Werner.rho ∧
    ¬ QuantumCircuit.IsOperationallyDistillable
        QuantumCircuit.IsBipartiteLOCCClosure Werner.rho ∧
    ¬ QuantumCircuit.IsOperationallyDistillable
        QuantumCircuit.IsSeparableTPChannelClosure Werner.rho ∧
    QuantumCircuit.distillableEntanglement
      QuantumCircuit.IsBipartiteLOCCClosure Werner.rho = 0 ∧
    QuantumCircuit.distillableEntanglement
      QuantumCircuit.IsSeparableTPChannelClosure Werner.rho = 0
```

All general theorems on finite-copy distillability, two-qubit recurrence purification, finite-round LOCC circuits, topological closure of LOCC and separable channels, bipartite Choi characterizations, non-decomposable witnesses, PPT superactivation, one-way Bell hashing (Bennett, DiVincenzo, Smolin, and Wootters 1996), positive-rate equivalence, and the Shor–Smolin–Terhal (2001) nonadditivity and nonconvexity theorems are proved upstream in [QICLean](https://github.com/LionSR/QICLean).

The [arbitrary-PSD-filter coherence bound](NPTEnt/TraceNormCoherence.lean) formalizes Lemma 5 of the preprint for the normalized Werner state. No rank-one or invertibility assumption is imposed on the local filters.

## Additional candidates

Beyond the baseline state $\rho$, [`scripts/check_additional_certificates.py`](scripts/check_additional_certificates.py) checks exact rational single-copy certificates for three further NPT states: $\rho(8, -75/569)$, $\rho(9, -125/1004)$, and a non-Werner perturbation at $d = 8$. Related depolarization, filtering, higher-dimensional, and interpolation families are discussed in [additional candidates](docs/additional-candidates.md) and [example families](docs/example-families.md). These are exact computational checks and mathematical notes, not Lean proofs.

The four-dimensional Werner state $(399I-100F)/5984$ has negative partial transpose and is undistillable at every finite copy number. Lean proves these statements for the explicit seventh symmetric-power preparation. Embedding this state gives a Lean-verified example for every local dimension at least four. In dimension five the symmetric square gives the rational certificate for $(1547I-311F)/37120$. [Four-dimensional theorem](NPTEnt/FourChoi.lean) · [Higher-dimensional embedding](NPTEnt/FourChoi/Dimensions.lean) · [Symmetric-power certificates](docs/symmetric-power-certificates.md)

In dimension three, every Werner state with swap expectation $-1/1850\le f<0$ is NPT, entangled, finite-copy undistillable, operationally undistillable, and satisfies $E_D^{\mathcal{P}}(\rho_3(f)) = 0$ across $\mathrm{LOCC}_{\mathbb{N}} \le \mathcal{P} \le \overline{\mathrm{SEP}}$ ([`qutrit_npt_bound_entangled`](NPTEnt/NPTDimensions.lean)). At the left endpoint the state is $(5551I-1853F)/44400$, and its partial transpose has eigenvalue $-1/5550$. Two equivalent copies of $\operatorname{Sym}^{54}(\mathbb C^3)$ supply the auxiliary representation. Lean checks three forms on 163 highest weights, identifies their sums on the full physical space, and proves the kernel equation for the same seed that prepares the state. A separable local replacement gives the rest of the negative interval. The states with $0\le f\le1$ are PPT and also undistillable. Combining the qutrit result with the higher-dimensional embeddings and one-copy distillability in dimension two shows that NPT bound entangled states exist on $\mathbb{C}^d \otimes \mathbb{C}^d$ if and only if $d\ge3$ ([`exists_npt_undistillable_iff_three_le`](NPTEnt/NPTDimensions.lean), [`exists_npt_bound_entangled_iff_three_le`](NPTEnt/NPTDimensions.lean)). [Dimension theorem](NPTEnt/NPTDimensions.lean) · [Qutrit interval theorem](NPTEnt/QutritChoi.lean) · [Construction and certificates](docs/qutrit-flag-certificate.md) · [Multiplicity obstruction](docs/qutrit-multiplicities.md) · [Compression bound](docs/dimension-compression.md)

Separately, for the endpoint witness $(2I-F)^{\otimes 2s}$ at $d=3$, Lean proves all-copy positivity on every Alice Schmidt plane containing a product of qutrit singlets ([`singletPlane_posSemidef`](NPTEnt/QutritWerner.lean)) as well as the three- and four-site spin-one AKLT boundary inequalities ([`QutritAKLT`](NPTEnt/Certificate/QutritAKLT.lean)). [Qutrit endpoint notes](docs/qutrit-werner-endpoint.md)

## Build and verify

Install [`elan`](https://github.com/leanprover/elan) and Python 3.10 or newer, then fetch the Mathlib cache and build:

```sh
lake exe cache get
lake build
python3 scripts/check_no_admissions.py
python3 scripts/check_axioms.py
```

The verification scripts confirm that the Lean proofs contain no unfinished steps or extra axioms. Dependencies are pinned for Lean and Mathlib `v4.36.0-rc1`.

## References

- R. F. Werner, *Quantum states with Einstein-Podolsky-Rosen correlations admitting a hidden-variable model*, Phys. Rev. A 40, 4277 (1989). [doi:10.1103/PhysRevA.40.4277](https://doi.org/10.1103/PhysRevA.40.4277)
- A. Peres, *Separability criterion for density matrices*, Phys. Rev. Lett. 77, 1413 (1996). [doi:10.1103/PhysRevLett.77.1413](https://doi.org/10.1103/PhysRevLett.77.1413)
- C. H. Bennett, D. P. DiVincenzo, J. A. Smolin, and W. K. Wootters, *Mixed-state entanglement and quantum error correction*, Phys. Rev. A 54, 3824 (1996). [doi:10.1103/PhysRevA.54.3824](https://doi.org/10.1103/PhysRevA.54.3824)
- M. Horodecki, P. Horodecki, and R. Horodecki, *Inseparable two spin-1/2 density matrices can be distilled to a singlet form*, Phys. Rev. Lett. 78, 574 (1997). [doi:10.1103/PhysRevLett.78.574](https://doi.org/10.1103/PhysRevLett.78.574)
- M. Horodecki, P. Horodecki, and R. Horodecki, *Mixed-state entanglement and distillation: Is there a "bound" entanglement in nature?*, Phys. Rev. Lett. 80, 5239 (1998). [doi:10.1103/PhysRevLett.80.5239](https://doi.org/10.1103/PhysRevLett.80.5239)
- D. P. DiVincenzo, P. W. Shor, J. A. Smolin, B. M. Terhal, and A. V. Thapliyal, *Evidence for bound entangled states with negative partial transpose*, Phys. Rev. A 61, 062312 (2000). [doi:10.1103/PhysRevA.61.062312](https://doi.org/10.1103/PhysRevA.61.062312)
- W. Dür, J. I. Cirac, M. Lewenstein, and D. Bruß, *Distillability and partial transposition in bipartite systems*, Phys. Rev. A 61, 062313 (2000). [doi:10.1103/PhysRevA.61.062313](https://doi.org/10.1103/PhysRevA.61.062313)
- M. Lewenstein, D. Bruß, J. I. Cirac, B. Kraus, M. Kuś, J. Samsonowicz, A. Sanpera, and R. Tarrach, *Separability and distillability in composite quantum systems: a primer*, J. Mod. Opt. 47, 2481 (2000). [doi:10.1080/09500340008232176](https://doi.org/10.1080/09500340008232176)
- J. I. Cirac, W. Dür, B. Kraus, and M. Lewenstein, *Entangling operations and their implementation using a small amount of entanglement*, Phys. Rev. Lett. 86, 544 (2001). [doi:10.1103/PhysRevLett.86.544](https://doi.org/10.1103/PhysRevLett.86.544)
- P. W. Shor, J. A. Smolin, and B. M. Terhal, *Nonadditivity of bipartite distillable entanglement follows from a conjecture on bound entangled Werner states*, Phys. Rev. Lett. 86, 2681 (2001). [doi:10.1103/PhysRevLett.86.2681](https://doi.org/10.1103/PhysRevLett.86.2681)
- B. Kraus, M. Lewenstein, and J. I. Cirac, *Characterization of distillable and activable states using entanglement witnesses*, Phys. Rev. A 65, 042327 (2002). [doi:10.1103/PhysRevA.65.042327](https://doi.org/10.1103/PhysRevA.65.042327)
- L. Piroli, G. Styliaris, and J. I. Cirac, *Quantum circuits assisted by local operations and classical communication: transformations and phases of matter*, Phys. Rev. Lett. 127, 220503 (2021). [doi:10.1103/PhysRevLett.127.220503](https://doi.org/10.1103/PhysRevLett.127.220503)
- P. Horodecki, Ł. Rudnicki, and K. Życzkowski, *Five open problems in quantum information theory*, PRX Quantum 3, 010101 (2022). [doi:10.1103/PRXQuantum.3.010101](https://doi.org/10.1103/PRXQuantum.3.010101)
- Islam Faisal, *Bound Entanglement with Negative Partial Transpose Exists*, [arXiv:2611.34921v1](https://arxiv.org/abs/2611.34921v1) (2026).

## Citations & Downstream Use

If you use NPTEnt in your research or formalization, use GitHub's **Cite this repository** button (backed by [`CITATION.cff`](CITATION.cff)).

- **Parallel literature & reception:** acknowledged alongside parallel extensions following Islam Faisal's `d = 8` NPT bound-entanglement breakthrough ([arXiv:2611.34921](https://arxiv.org/abs/2611.34921)), highlighted in [Jens Eisert's overview thread](https://x.com/jenseisert/status/2128124612210725167), and inspected as prior art for two-qutrit coordinate-code equivalences in [`cole-dexter/research`](https://github.com/cole-dexter/research/blob/main/notes/werner-followup/priority-review.md).

See the full impact and source catalog at [sirui-lu.com/projects/nptent/impact/](https://sirui-lu.com/projects/nptent/impact/).

## License

Repository code is released under the [Apache License 2.0](LICENSE). Started from [oh-my-formalization](https://github.com/LionSR/oh-my-formalization).
