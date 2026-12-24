# NPT Bound Entanglement in Every Local Dimension d >= 3

**Sirui Lu** — Max-Planck-Institut für Quantenoptik and Munich Center for Quantum Science and Technology

[![CI](https://github.com/LionSR/NPTEnt/actions/workflows/ci.yml/badge.svg)](https://github.com/LionSR/NPTEnt/actions/workflows/ci.yml)
[![Website](https://img.shields.io/badge/Website-sirui--lu.com%2FNPTEnt-2c557d.svg)](https://sirui-lu.com/NPTEnt/)
[![Lean](https://img.shields.io/endpoint?url=https://sirui-lu.com/NPTEnt/badges/lean.json)](lean-toolchain)
[![sorries](https://img.shields.io/endpoint?url=https://sirui-lu.com/NPTEnt/badges/sorries.json)](code/scripts/check_no_admissions.py)
[![axioms](https://img.shields.io/endpoint?url=https://sirui-lu.com/NPTEnt/badges/axioms.json)](code/scripts/check_axioms.py)
[![APP 1.1.0](https://img.shields.io/badge/APP-1.1.0-2c557d.svg)](https://agenticpapers.app/)
[![License: Apache 2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

This publication establishes explicit bound-entangled Werner states with negative partial transpose (NPT) in every admissible local dimension $d \ge 3$, together with a self-contained Lean 4 formalization over [QICLean](https://github.com/LionSR/QICLean) and [Mathlib](https://github.com/leanprover-community/mathlib4) of Islam Faisal's $d = 8$ breakthrough ([arXiv:2611.34921v1](https://arxiv.org/abs/2611.34921v1)), Shor–Smolin–Terhal nonadditivity and nonconvexity of distillable entanglement, and the sharp minimal-dimension theorem $d \ge 3$.

- **Canonical manuscript:** [`paper/npt_minimal_dimension_note.pdf`](paper/npt_minimal_dimension_note.pdf) · [LaTeX source](paper/npt_minimal_dimension_note.tex) · [`paper/README.md`](paper/README.md)
- **Interactive site & Lean blueprint:** [sirui-lu.com/NPTEnt](https://sirui-lu.com/NPTEnt/) ([blueprint](https://sirui-lu.com/NPTEnt/blueprint/), [dependency graph](https://sirui-lu.com/NPTEnt/blueprint/dep_graph_document.html), [PDF](https://sirui-lu.com/NPTEnt/blueprint.pdf), [paper gaps](https://sirui-lu.com/NPTEnt/paper-gaps/))

## Talk to this paper

This repository is published under the [Agentic Publication Protocol (APP 1.1.0)](https://github.com/LionSR/AgenticPublicationProtocol) ([agenticpapers.app](https://agenticpapers.app/)). Clone the repository and open it in any AI coding agent that reads [`AGENTS.md`](AGENTS.md) to ask technical questions, inspect Lean theorems, audit exact certificates, or run verification scripts.

- **Claude Code:** clone and open — `CLAUDE.md` imports `AGENTS.md` automatically, or run `/load-paper https://github.com/LionSR/NPTEnt`.
- **Codex or other agents:** clone and open — any agent supporting `AGENTS.md` loads the publication context directly.

## Background and attribution

Whether every bipartite quantum state with negative partial transpose (NPT) can be distilled into Bell pairs by local operations and classical communication (LOCC) has been open since Horodecki, Horodecki, and Horodecki introduced bound entanglement in 1998. DiVincenzo, Shor, Smolin, Terhal, and Thapliyal (2000) and Dür, Cirac, Lewenstein, and Bruß (2000) conjectured that certain NPT Werner states are undistillable for every finite number of copies, and formulated the Schmidt-rank-two criterion for $N$-copy distillability. Lewenstein, Bruß, Cirac, Kraus, Kuś, Samsonowicz, Sanpera, and Tarrach (2000) proved that finite-copy distillability is equivalent to operational LOCC distillability; Cirac, Dür, Kraus, and Lewenstein (2001) characterized separable and completely PPT-preserving maps via the bipartite Choi correspondence; Kraus, Lewenstein, and Cirac (2002) linked $N$-copy undistillability of NPT states to non-decomposable entanglement witnesses and superactivation by PPT bound-entangled states; Piroli, Styliaris, and Cirac (2021) placed finite-round adaptive LOCC circuits and their closure in a unified circuit framework; and Shor, Smolin, and Terhal (2001) showed that bound-entangled NPT Werner states imply nonadditivity and nonconvexity of distillable entanglement.

This repository formalizes the construction and exact rational single-copy certificate of Islam Faisal ([arXiv:2611.34921v1](https://arxiv.org/abs/2611.34921v1)) over [QICLean](https://github.com/LionSR/QICLean), where the reusable general theory from the Cirac-line operational papers is unified, and extends the auxiliary-space Choi witness framework down to every admissible local dimension $d \ge 3$.

## Verified results

Every theorem in the table below is verified in Lean 4 (`code/lean/NPTEnt/`) with zero unfinished proofs (`sorry`/`admit`), standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), and no external numerical solvers.

| Result | Statement | Lean declarations |
| :--- | :--- | :--- |
| Minimal local dimension $d \ge 3$ | $\mathbb{C}^d \otimes \mathbb{C}^d$ admits an NPT bound-entangled state (finite-copy undistillable, operationally undistillable, $E_D^{\mathcal{P}}(\rho) = 0$ across $\mathrm{LOCC}_{\mathbb{N}} \le \mathcal{P} \le \overline{\mathrm{SEP}}$) iff $d \ge 3$ | [`exists_npt_undistillable_iff_three_le`](code/lean/NPTEnt/NPTDimensions.lean), [`exists_npt_bound_entangled_iff_three_le`](code/lean/NPTEnt/NPTDimensions.lean) |
| Two-qutrit ($d = 3$) Werner interval | Every two-qutrit Werner state with $-1/1850 \le \operatorname{Tr}(\Pi_3 \rho) < 0$ (endpoint $\rho_3 = (5551I - 1853F)/44400$, $\beta = 8/5551$, PT eigenvalue $-1/5550$; $\operatorname{Sym}^{54}(\mathbb{C}^3) \otimes \mathbb{C}^2$, 163 highest weights) is NPT bound entangled across $\mathrm{LOCC}_{\mathbb{N}} \le \mathcal{P} \le \overline{\mathrm{SEP}}$ | [`qutrit_npt_bound_entangled`](code/lean/NPTEnt/NPTDimensions.lean), [`qutrit_npt_undistillable`](code/lean/NPTEnt/QutritChoi.lean) |
| Four-dimensional ($d = 4$) & all $d \ge 4$ | $\rho_4 = (399I - 100F)/5984$ ($\operatorname{Sym}^7(\mathbb{C}^4)$) is NPT undistillable, with bare coordinate embeddings giving explicit NPT bound-entangled states in every $d \ge 4$ | [`four_npt_undistillable`](code/lean/NPTEnt/FourChoi.lean), [`embeddedFour_npt_undistillable`](code/lean/NPTEnt/FourChoi/Dimensions.lean) |
| Faisal $d = 8$ baseline & Appendix A certificate | For $\rho = (23I - 3F)/1448$ on $\mathbb{C}^8 \otimes \mathbb{C}^8$: NPT, entangled, $J \pm Q \succeq 0$, $Q^{\Gamma_{\mathrm{in}}} \succeq 0$, $(J - Q)(\vert u\rangle \otimes I) = 0$, all-copy Bell-overlap cap $(1 + \sqrt{2})/4$, and $E_D^{\mathcal{P}}(\rho) = 0$ across $\mathrm{LOCC}_{\mathbb{N}} \le \mathcal{P} \le \overline{\mathrm{SEP}}$ | [`appendixA_certificate`](code/lean/NPTEnt/Certificate/Verification.lean), [`hasUniformBellOverlapCap_rho`](code/lean/NPTEnt/Main.lean), [`npt_bound_entangled`](code/lean/NPTEnt/Main.lean) |
| Arbitrary-PSD-filter coherence bound | Faisal's Lemma 5 for arbitrary PSD local filters (no rank-one or invertibility restriction) | [`traceNorm_coherence_le`](code/lean/NPTEnt/TraceNormCoherence.lean) |
| KLC witnesses, PPT superactivation, SST Corollary 1 | All-$N$ non-decomposable KLC witnesses with finite-round LOCC PPT superactivation; unconditional superadditivity and same-space nonconvexity of $E_D^{\mathcal{P}}$ across $\mathrm{LOCC}_{\mathbb{N}} \le \mathcal{P} \le \overline{\mathrm{SEP}}$ | [`klcWitnessCopies_rho_nonDecomposable_and_exists_ppt_entangled_superactivation`](code/lean/NPTEnt/Main.lean), [`npt_distillableEntanglement_superadditive`](code/lean/NPTEnt/Main.lean), [`npt_distillableEntanglement_nonconvex`](code/lean/NPTEnt/Main.lean) |

Additional exact rational/integer certificates in [`data/certificates/`](data/certificates/) (verified by standalone exact arithmetic scripts in [`code/scripts/`](code/scripts/), with Lean bridge theorems where noted) cover $d = 5$ ($\operatorname{Sym}^2(\mathbb{C}^5)$, $\rho_5 = (1547I - 311F)/37120$), $d = 6$ ($\bigwedge^3(\mathbb{C}^6)$ with identical local channels, $\rho_6 = (29I - 5F)/1014$), $d = 3$ obstructions for single-branch $\operatorname{Sym}^p(\mathbb{C}^3)$ ($1 \le p \le 32$) and reducible $\mathbb{C}^3 \otimes \mathbb{C}^3$, additional $d = 8, 9$ states, and supplementary endpoint studies for $(2I - F)^{\otimes N}$.

## Figures, tables, and reproduction

- **Authoritative figure/table reproduction map & quick claim checks:** [`code/figure-reproduction/README.md`](code/figure-reproduction/README.md)
- **Environment setup, runner prefixes, and RAM/runtime notes:** [`environment/README.md`](environment/README.md)
- **Certificate dataset provenance and external reference fetchers:** [`data/README.md`](data/README.md)
- **Code overview:** [`code/README.md`](code/README.md)
- **Secondary research notes & APP validation artifacts:** [`supplementary/README.md`](supplementary/README.md) ([validation report](supplementary/validation-report.md), [paper-agent smoke test](supplementary/paper-agent-test.md))

### Quickstart

From the repository root:

```sh
# 1. Fast read-only audit of all Table I states from data/certificates/ (~0.1 s, stdlib only)
python3 -B code/figure-reproduction/quick_audit.py

# 2. Fast exact-arithmetic checks (stdlib only; ~15 s total)
python3 -B code/scripts/check_symmetric_power.py data/certificates/symmetric_four.json
python3 -B code/scripts/check_symmetric_power.py data/certificates/symmetric_five.json
python3 -B code/scripts/check_exterior_six.py
python3 code/scripts/export_certificate_witnesses.py --check
python3 code/scripts/check_no_admissions.py

# 3. Full Lean 4 verification (see environment/README.md for RAM/runtime warnings)
lake exe cache get
lake build
python3 code/scripts/check_axioms.py
```

See [`environment/README.md`](environment/README.md) for setting up `.venv` (`numpy`, `python-flint`) to run the qutrit flag, Pieri, multiplicity, and symmetric-weight verifiers, and [`code/figure-reproduction/README.md`](code/figure-reproduction/README.md) for the complete table-by-table command map.

## Citation

Use GitHub's **Cite this repository** button (backed by [`CITATION.cff`](CITATION.cff)) or cite:

```bibtex
@misc{Lu2026NPTEnt,
  title        = {NPT Bound Entanglement in Every Local Dimension $d \ge 3$},
  author       = {Lu, Sirui},
  year         = {2026},
  howpublished = {GitHub repository and Agentic Publication Protocol release v1.1.0},
  url          = {https://github.com/LionSR/NPTEnt/releases/tag/v1.1.0}
}
```

- **Parallel literature & reception:** acknowledged alongside parallel extensions following Islam Faisal's $d = 8$ NPT bound-entanglement breakthrough ([arXiv:2611.34921](https://arxiv.org/abs/2611.34921)), highlighted in [Jens Eisert's overview thread](https://x.com/jenseisert/status/2128124612210725167), and inspected as prior art for two-qutrit coordinate-code equivalences in [`cole-dexter/research`](https://github.com/cole-dexter/research/blob/main/notes/werner-followup/priority-review.md). See the full impact and source catalog at [sirui-lu.com/projects/nptent/impact/](https://sirui-lu.com/projects/nptent/impact/).

## License

All repository materials (manuscript in `paper/`, Lean 4 code and scripts in `code/`, exact certificates in `data/certificates/`, blueprint, and supplementary notes) are released under the [Apache License 2.0](LICENSE). Downloaded third-party arXiv archives fetched locally into `data/references/` are not redistributed and remain subject to their original licenses. Started from [oh-my-formalization](https://github.com/LionSR/oh-my-formalization).
