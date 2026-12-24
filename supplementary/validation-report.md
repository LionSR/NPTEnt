# Publication Validation Report (stage: full)

- **Protocol:** Agentic Publication Protocol (`agentic-publication-protocol`) `1.1.0`
- **Repository:** `https://github.com/LionSR/NPTEnt`
- **Target release tag:** `v1.1.0` (`version: "1.1.0"`)
- **Paper:** *NPT Bound Entanglement in Every Local Dimension $d \ge 3$*, Sirui Lu (2026) (`paper/npt_minimal_dimension_note.tex`, compiled as `paper/npt_minimal_dimension_note.pdf`)
- **Validated at:** `2026-12-23`
- **Result:** `passed`

---

## Passed checks

1. **Required APP 1.1.0 structure & metadata:**
   - Root files `AGENTS.md`, `CLAUDE.md` (`@AGENTS.md`), `README.md`, `LICENSE` (Apache License 2.0 covering all repository materials; downloaded upstream arXiv sources stay local and are not redistributed), `CITATION.cff`, and `.gitignore` are present.
   - Top-level APP directories `paper/`, `code/` (`code/lean/`, `code/scripts/`, `code/figure-reproduction/`), `data/` (`data/certificates/`, `data/references/`), `environment/` (`environment/README.md`, `environment/requirements.txt`), and `supplementary/` (`supplementary/README.md`, `supplementary/docs/`, `supplementary/validation-report.md`, `supplementary/paper-agent-test.md`) conform to `PROTOCOL.md`. Root Lean/site config files (`lakefile.toml` with `srcDir = "code/lean"`, `lake-manifest.json`, `lean-toolchain`, `texra-blueprint.toml`, `blueprint/`, `home_page/`, `.github/`) remain at root so `lake`, `leanblueprint`, `texra-blueprint`, and GitHub Actions work directly.
   - `AGENTS.md` YAML frontmatter (`protocol`, `protocol_version`, `title`, `authors`, `paper_format`, `version: "1.1.0"`, `domain: "quantum-information"`, `tags`) and all 6 required sections (`Identity`, `Paper Summary`, `Key Results`, `Where to Look`, `Reader-Help Operating Mode`, `Citation`) pass `registry/scripts/review.py` `compliance(agents_md, "v1.1.0")` with `0` issues.
2. **Factual & cross-document consistency:**
   - Paper title (`NPT Bound Entanglement in Every Local Dimension d >= 3`), author (`Sirui Lu`, Max-Planck-Institut für Quantenoptik and Munich Center for Quantum Science and Technology, `@LionSR`), version (`1.1.0`), license (`Apache-2.0`), and BibTeX citation match identically across `AGENTS.md`, `README.md`, `paper/README.md`, and `CITATION.cff`.
   - `paper/npt_minimal_dimension_note.tex` compiles cleanly with `latexmk -pdf` (`paper/npt_minimal_dimension_note.pdf`, 9 pages, zero errors, zero overfull `\hbox`es, visually inspected pages 1–9), with Table I, Eq. (7), and Appendix B synced to the Lean-verified $d = 3$ endpoint $\rho_3 = (5551\openone - 1853\Pi_3)/44400$ ($f = -1/1850$, $\beta = 8/5551$).
   - `code/figure-reproduction/README.md` maps Figure 1, all 9 inline TikZ diagram macros, every row of Table I, and every entry of Table II to exact commands, shipped certificates, measured runtimes, and final statuses (`reproduced`), plus the fast read-only audit script `code/figure-reproduction/quick_audit.py`.
3. **Path, link, and external URL integrity:**
   - Every relative Markdown link and inline repo path across `AGENTS.md`, `README.md`, `paper/README.md`, `code/README.md`, `code/figure-reproduction/README.md`, `data/README.md`, `environment/README.md`, `supplementary/README.md`, and `supplementary/docs/*.md` resolves from its containing file (`0` broken links).
   - External URLs (`github.com/LionSR/QICLean`, `github.com/LionSR/AgenticPublicationProtocol`, `agenticpapers.app`, `sirui-lu.com/NPTEnt/`, `arxiv.org/abs/2611.34921v1`, `github.com/leanprover-community/mathlib4`) all returned HTTP `200`.
4. **Full Lean 4 kernel, blueprint, and exact Python verification (macOS Apple Silicon, 64 GiB RAM, Lean `v4.36.0-rc1`, Python `3.15.3`, `numpy 2.5.5`, `python-flint 0.9.0`):**
   - **Full Lean 4 build & audits (`9m 23s` total):**
     - `lake build NPTEnt.Werner NPTEnt.LocalMaps NPTEnt.Certificate.Operators NPTEnt.Certificate.Symmetry` — passed.
     - `lake build NPTEnt.Main` — passed (including all three 42×42 kernel-checked $S_8$-orbit blocks).
     - `sh code/scripts/build_four_choi.sh` — passed (`FourChoi` + `FourChoi.Dimensions`).
     - `sh code/scripts/build_qutrit_choi.sh` — passed (`QutritChoi`).
     - `lake build` — passed (all targets, including `NPTEnt.NPTDimensions`, `NPTEnt.TraceNormCoherence`).
     - `python3 code/scripts/check_no_admissions.py` — `Admission scan passed (478 project Lean files).`
     - `python3 code/scripts/check_axioms.py` — `Axiom audit passed: only standard foundational axioms.` (`[propext, Classical.choice, Quot.sound]`).
     - `python3 -m unittest discover -s code/scripts -p test_verification_guards.py` — `Ran 7 tests ... OK`.
   - **Blueprint, paper-gaps, and badges (`14 s`):**
     - `texra-blueprint paper-gaps check` — passed (`1 referenced slugs resolve, all note names carry registered source keys`).
     - `texra-blueprint bbl`, `(cd blueprint && texra-blueprint web && leanblueprint checkdecls)` — passed (`0` broken Lean declaration links).
     - `python3 code/scripts/write_badges.py` — emitted `sorries: 0`, `axioms: 0`, `Lean: v4.36.0-rc1`.
   - **Exact Python certificate verifiers (stdlib & `.venv`):**
     - `python3 -B code/figure-reproduction/quick_audit.py` — passed (`0.1 s`; exact match for all 6 Table I rows, 27 dual degrees `6..32`, 13 multiplicity boxes, 478 Lean files).
     - `python3 code/scripts/fetch_source.py && python3 -B code/scripts/check_certificate.py` — passed (`10.2 s`; SHA-256 verified, ranks `4096 / 4032 / 4096`, `ALL CHECKS PASS`).
     - `python3 code/scripts/export_certificate_witnesses.py --check` — passed (`0.2 s`; 6 witness files verified).
     - `python3 code/scripts/generate_lean_certificate.py --check` — passed (`0.1 s`; 5 generated Lean modules current).
     - `python3 -B code/scripts/check_additional_certificates.py` — passed (`43.2 s`; all 3 additional $d=8,9$ states verified).
     - `python3 -B code/scripts/check_four_choi_source.py` — passed (`0.1 s`; 228 pairing coefficients agree).
     - `python3 -B code/scripts/check_symmetric_power.py data/certificates/symmetric_four.json` — passed (`1.6 s`; 29 highest weights).
     - `python3 -B code/scripts/check_symmetric_power.py data/certificates/symmetric_five.json` — passed (`0.1 s`; 9 highest weights).
     - `.venv/bin/python -B code/scripts/check_symmetric_weight_blocks.py data/certificates/symmetric_five.json` — passed (`0.2 s`; 14 full weight representatives).
     - `python3 -B code/scripts/check_exterior_six.py` — passed (`12.6 s`; 816 blocks, 11 orbit representatives, largest order 172).
     - `.venv/bin/python -B code/scripts/test_qutrit_flag_blocks.py` — passed (`1.0 s`).
     - `.venv/bin/python -B code/scripts/check_qutrit_flags.py` — passed on all four shipped certificates: `qutrit_flags_1850.json` (`107.7 s`), `qutrit_flags_2000.json` (`105.6 s`), `qutrit_flags.json` (`106.5 s`), and `qutrit_flags_44.json` (`52.3 s`).
     - `.venv/bin/python -B code/scripts/check_qutrit_pieri.py` — passed (`251.2 s`; both full seed equations pass after 54 contractions; swap `-1/1850`).
     - `python3 -B code/scripts/check_qutrit_symmetric_obstruction.py` — passed (`1.2 s`; strict Bernstein bounds `< 0` for $1 \le p \le 5$).
     - `seq 6 32 | xargs -P 10 -n 1 python3 -B code/scripts/check_qutrit_symmetric_duals.py` — passed (`3m 17s` across 10 workers; all 27 degrees `6..32` exact separation).
     - `.venv/bin/python -B code/scripts/check_qutrit_multiplicity.py` — passed (`1.7 s`; all 13 closed boxes verified, smallest lower bound `293842/100000000`).
5. **Privacy, confidentiality, and staging hygiene sweep:**
   - Scanned all tracked and newly staged text/code/config/doc files for credentials (`ghp_`, `gho_`, `sk-`, `AIza`), private absolute paths (`/Users/`, `C:\Users\`), and hidden generated caches (`.ruff_cache/` removed; `.venv/`, `.lake/`, `data/references/*/source*`, `code/figure-reproduction/generated/` gitignored): `0` leaks found. Untracked local directory `NPTFiniteCriteria/` is excluded from git commits and release trees.
6. **Fresh paper-agent smoke test (`supplementary/paper-agent-test.md`):**
   - Executed in an isolated read-only subagent session rooted at the repository root; passed all 4 questions covering ground truth vs. context and license, main mathematical contribution, exact Table I & Lean 4 audit, and reproduction/RAM/runtime warnings.

---

## Issues needing changes

- **Errors:** `0`
- **Warnings:** `0`

## Public-release blockers

- None.

## Manual verification / heavy-compute notes

- `lake build NPTEnt.Main` requires ~11 GiB RAM for each 42×42 kernel-checked block; run `lake exe cache get` before building to avoid recompiling Mathlib from source.
- Running `code/scripts/check_certificate.py` requires fetching `arXiv:2611.34921v1` once over the network via `python3 code/scripts/fetch_source.py` (SHA-256 verified); all other Table I/II checks and Lean 4 builds run offline.
- Running `code/scripts/check_qutrit_symmetric_duals.py` across all 27 degrees (`6..32`) without parallelization takes > 15 min single-threaded; parallelizing with `xargs -P` reduces wall time to ~3.3 min on 10 cores.
- After pushing the release commit and tag `v1.1.0`, GitHub Actions CI (`.github/workflows/ci.yml` and `.github/workflows/pages.yml`) will independently replay the full Lean 4 build, Python verification suite, and blueprint/Pages deployment on `ubuntu-latest`.
