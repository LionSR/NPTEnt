# Paper

Canonical manuscript for this Agentic Publication Protocol (APP 1.1.0) publication:

- **Title:** *NPT Bound Entanglement in Every Local Dimension $d \ge 3$*
- **Author:** Sirui Lu (Max-Planck-Institut für Quantenoptik and Munich Center for Quantum Science and Technology)
- **Canonical LaTeX source:** [`npt_minimal_dimension_note.tex`](npt_minimal_dimension_note.tex)
- **Compiled PDF:** [`npt_minimal_dimension_note.pdf`](npt_minimal_dimension_note.pdf)
- **TikZ diagram macros:** [`npt_diagrams.tex`](npt_diagrams.tex)
- **Bibliography:** [`npt_refs.bib`](npt_refs.bib)

## Contents

- **Main text:** Problem statement, $U\otimes U$-invariant Werner parameterization (Eq. (1), Fig. 1), Faisal's $d=8$ threshold, the general auxiliary-space single-copy undistillability criterion (Eqs. (4)–(5)), higher-dimensional Werner intervals (Eq. (6)), explicit certified NPT bound-entangled Werner states across $d = 3, 4, 5, 6, 8$ (Table I, Eqs. (7)–(8)), bosonic symmetric-power and fermionic exterior-power constructions ($d \ge 4$), the $d = 3$ single-branch obstruction ($1 \le p \le 32$, $\mathbb{C}^3 \otimes \mathbb{C}^3$), and the auxiliary qubit-flag construction on $\operatorname{Sym}^{54}(\mathbb{C}^3)\otimes\mathbb{C}^2$ yielding $\rho_3 = (5551\openone - 1853\Pi_3)/44400$ ($f = -1/1850$, $\beta = 8/5551$).
- **Appendix A:** Self-contained proof of the heterogeneous all-copy Bell-overlap cap $(1+\sqrt{2})/4$, higher-dimensional Werner intervals, and open balls of non-Werner NPT bound-entangled states.
- **Appendix B:** Symmetric-power swap matrix, Bargmann–Fock harmonic reduction for $d=4$ ($p=7$), fermionic $d=6$ preparation, one-sided $U(3)$ reduction, $3\to 3$ analytic obstruction, $SU(3)$ Casimir splitting for $d=3$, and the reproducibility map (Table II).

## Build from source

Requires TeX Live with REVTeX 4.2, TikZ, and `latexmk` (see [`environment/README.md`](../environment/README.md)):

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error npt_minimal_dimension_note.tex)
```

To remove auxiliary TeX files after building while keeping the PDF:

```sh
(cd paper && latexmk -c npt_minimal_dimension_note.tex && rm -f npt_minimal_dimension_note.bbl npt_minimal_dimension_note.blg npt_minimal_dimension_noteNotes.bib)
```

## Relationship to the Lean 4 blueprint

The Lean 4 proof blueprint in [`blueprint/`](../blueprint/) (published at [sirui-lu.com/NPTEnt/blueprint/](https://sirui-lu.com/NPTEnt/blueprint/)) provides a formalization-oriented exposition linking every theorem in [`code/lean/NPTEnt/`](../code/lean/NPTEnt/) and upstream [QICLean](https://github.com/LionSR/QICLean) to its Lean declarations, including the end-to-end $d = 8$ formalization of Islam Faisal ([arXiv:2611.34921v1](https://arxiv.org/abs/2611.34921v1)), Shor–Smolin–Terhal nonadditivity and nonconvexity (Corollary 1), and the minimal-dimension theorem $d \ge 3$. Under APP, `paper/` together with `code/` and `data/` are the ground truth; `blueprint/` and `supplementary/` are secondary context.
