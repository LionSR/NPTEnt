# Environment Setup

This document is the canonical environment specification for `LionSR/NPTEnt` under the Agentic Publication Protocol (APP 1.1.0). Run all commands below from the repository root.

## Tested platforms

- **Local verification (release `v1.1.0`):** macOS (Apple Silicon, 20 cores, 64 GiB RAM), Lean `v4.36.0-rc1`, Python `3.15.3`, `numpy 2.5.5`, `python-flint 0.9.0`, TeX Live 2026 (`pdflatex` + REVTeX 4.2 + `latexmk 4.87`), `texra-blueprint` / `leanblueprint`.
- **CI verification:** GitHub Actions `ubuntu-latest` (`.github/workflows/ci.yml` and `.github/workflows/pages.yml`), Lean `v4.37.0-rc2`, Python 3.12+ with `environment/requirements.txt`, `texra-blueprint@v0.3.8`.

## Canonical dependency specifications

| Layer | Canonical file(s) | Purpose |
|---|---|---|
| Python exact verifiers | [`environment/requirements.txt`](requirements.txt) | `numpy>=1.26`, `python-flint>=0.6` for qutrit flag/Pieri/multiplicity and symmetric-weight verifiers. Baseline verifiers (`check_certificate.py`, `export_certificate_witnesses.py`, `generate_lean_certificate.py`, `check_additional_certificates.py`, `check_four_choi_source.py`, `check_symmetric_power.py`, `check_exterior_six.py`, `check_qutrit_symmetric_*.py`, `check_no_admissions.py`, `check_axioms.py`) need only Python 3.10+ stdlib. |
| Lean 4 formalization | [`lean-toolchain`](../lean-toolchain), [`lakefile.toml`](../lakefile.toml), [`lake-manifest.json`](../lake-manifest.json) | Pinned Lean `v4.37.0-rc2`, Mathlib `v4.37.0-rc2`, and [QICLean](https://github.com/LionSR/QICLean) commit `061ecaa4827f9bb1a5056ba9e5614ff8f6926d5d`. |
| Paper PDF build | TeX Live (REVTeX 4.2, TikZ, `booktabs`, `mathtools`, `hyperref`, `latexmk`) | Compiles [`paper/npt_minimal_dimension_note.tex`](../paper/npt_minimal_dimension_note.tex) to PDF. |
| Lean blueprint (optional) | [`texra-blueprint.toml`](../texra-blueprint.toml), [`.github/actions/blueprint-env/action.yml`](../.github/actions/blueprint-env/action.yml) | Builds HTML/PDF blueprint and runs `leanblueprint checkdecls` + `texra-blueprint paper-gaps check`. |

## Setup commands

### 1. Python virtual environment (fast, ~15 s)

```sh
python3 -m venv .venv
.venv/bin/pip install --upgrade pip
.venv/bin/pip install -r environment/requirements.txt
```

- **Runner prefix (stdlib verifiers):** `python3 -B`
- **Runner prefix (`numpy` / `python-flint` verifiers):** `.venv/bin/python -B`

### 2. Lean 4 toolchain and Mathlib cache

Install [`elan`](https://github.com/leanprover/elan), then fetch the prebuilt Mathlib cache before building (**never compile Mathlib from source**):

```sh
lake exe cache get
```

- **Runner prefix:** `lake` (and sequential low-memory scripts `sh code/scripts/build_four_choi.sh`, `sh code/scripts/build_qutrit_choi.sh`).
- **Recommended full build order (matches CI and bounds peak memory):**
  ```sh
  lake build NPTEnt.Werner NPTEnt.LocalMaps NPTEnt.Certificate.Operators NPTEnt.Certificate.Symmetry
  lake build NPTEnt.Main
  sh code/scripts/build_four_choi.sh
  sh code/scripts/build_qutrit_choi.sh
  lake build
  python3 code/scripts/check_no_admissions.py
  python3 code/scripts/check_axioms.py
  ```

### 3. External arXiv source (optional, required only for `check_certificate.py`)

```sh
python3 code/scripts/fetch_source.py
```

Downloads and SHA-256-verifies `arXiv:2611.34921v1` into the gitignored directory `data/references/2611.34921/`. All Lean 4 proofs and all $d = 3, 4, 5, 6$ exact verifiers run offline without this download.

### 4. Manuscript PDF build

```sh
(cd paper && latexmk -pdf -interaction=nonstopmode -halt-on-error npt_minimal_dimension_note.tex)
```

## Computational requirements and warnings

- **Memory for Lean 4 ($d = 8$ blocks):** Each of the three 42×42 kernel-checked blocks in `code/lean/NPTEnt/Certificate/Blocks/` requires **~11 GiB RAM**; building `NPTEnt.Main` sequentially (as configured by the import chain) keeps peak RSS within a 16 GiB runner.
- **Memory for Lean 4 ($d = 4$ and $d = 3$):** Using `sh code/scripts/build_four_choi.sh` (`LEAN_NUM_THREADS=1`) peaks at ~1.48 GiB physical memory (~3.84 GiB RSS); `sh code/scripts/build_qutrit_choi.sh` peaks at ~1.16 GiB physical memory (~3.38 GiB RSS).
- **Runtime warnings:** Full `lake build` + `check_axioms.py` takes ~9–15 minutes with cached Mathlib (and hours without `lake exe cache get`). `check_qutrit_flags.py` takes ~1.8 min per $p=54$ certificate; `check_qutrit_pieri.py` and full `check_qutrit_symmetric_duals.py` ($6 \le p \le 32$) take several minutes in pure rational arithmetic.
- **Optional SDP search scripts:** Discovery scripts (`code/scripts/search_*.py`, `qutrit_choi_faces.py`) import `cvxpy` and `scipy` to propose candidate witnesses numerically. They are **not** required to verify any shipped certificate or Lean theorem.
- **Optional blueprint tooling:** Building `blueprint/` locally requires `leanblueprint` and `git+https://github.com/LionSR/texra-blueprint@v0.3.8` plus Graphviz and XeLaTeX.

## Gitignored local environments and caches

Do not commit local environments, build outputs, or downloaded upstream archives. `.gitignore` excludes `.lake/`, `.venv/`, `.ruff_cache/`, `__pycache__/`, `code/figure-reproduction/generated/`, `data/references/*/source/`, `data/references/*/source.tar.gz`, `blueprint/web/`, `blueprint/print/`, `_site/`, and LaTeX auxiliary files under `paper/` (while tracking `paper/npt_minimal_dimension_note.pdf`).

## Setup verification summary

All setup steps above were executed and verified locally on 2026-12-23/24:
- `.venv` created cleanly from `environment/requirements.txt` (`Python 3.15.3`, `numpy 2.5.5`, `python-flint 0.9.0`).
- Full Lean 4 build + `check_no_admissions.py` + `check_axioms.py` passed (`0` admissions across 478 Lean files; standard axioms only; 9m 23s wall time).
- `texra-blueprint paper-gaps check`, `texra-blueprint bbl`, `texra-blueprint web`, and `leanblueprint checkdecls` passed (14 s).
- `latexmk -pdf` compiled `paper/npt_minimal_dimension_note.pdf` (9 pages, zero errors, zero overfull boxes).
