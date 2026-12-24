# Fresh Paper-Agent Smoke Test

- **Date:** `2026-12-23` (UTC `2026-12-24`)
- **Protocol:** Agentic Publication Protocol (`agentic-publication-protocol`) `1.1.0`
- **Target release candidate:** `LionSR/NPTEnt` (`v1.1.0`)
- **Session setup:** Isolated read-only subagent session with no prior conversation context, rooted at the repository root, reading `AGENTS.md` first and inspecting `paper/`, `code/`, `data/`, `environment/`, `supplementary/`, and `LICENSE` directly.
- **Outcome:** **PASS** — all 4 reader questions answered accurately from staged files, every cited file path and command resolves from the repository root, exact certificate values match Table I across all six rows, evidence levels (unconditional Lean 4 kernel proofs vs. exact rational/integer Python certificates with or without Lean bridges) are sharply separated, and RAM/runtime/download warnings are accurately communicated.

---

## Q1: Ground truth vs. secondary context, license, and redistribution exclusions

**Prompt:** What are the ground-truth artifacts of this publication, and which directories are secondary context? What license covers the repository, and what is excluded from redistribution?

**Fresh agent answer (summarized verbatim findings):**
- **Ground truth** (`AGENTS.md`, `paper/README.md`, `code/README.md`, `data/README.md`):
  - `paper/` — Canonical LaTeX manuscript (`paper/npt_minimal_dimension_note.tex`), compiled PDF (`paper/npt_minimal_dimension_note.pdf`), TikZ macros (`paper/npt_diagrams.tex`), and bibliography (`paper/npt_refs.bib`).
  - `code/` — Lean 4 library (`code/lean/NPTEnt.lean`, `code/lean/NPTEnt/`, 478 project `.lean` files), exact Python verifiers and audit/build scripts (`code/scripts/`), and the figure/table reproduction map plus quick audit (`code/figure-reproduction/README.md`, `code/figure-reproduction/quick_audit.py`).
  - `data/` — 39 shipped exact integer/rational certificate files under `data/certificates/` (~4.3 MiB total; zero floating-point trust in verification).
  - If sources disagree, `paper/`, `code/`, and `data/` take precedence.
- **Secondary context** (`AGENTS.md`, `supplementary/README.md`, `paper/README.md`):
  - `blueprint/` — Lean 4 dependency blueprint sources (`blueprint/src/chapter/ch01.tex`).
  - `home_page/` — Static HTML landing page for `sirui-lu.com/NPTEnt/`.
  - `supplementary/` — APP validation report (`supplementary/validation-report.md`), paper-agent smoke test (`supplementary/paper-agent-test.md`), and `supplementary/docs/` (40+ mathematical/formalization notes and `docs/paper-gaps/`).
- **License & redistribution exclusions** (`LICENSE`, `AGENTS.md`, `README.md`, `data/README.md`, `.gitignore`, `code/scripts/fetch_source.py`):
  - **Apache License 2.0** covers all repository materials (manuscript, Lean code, scripts, certificates, blueprint, and supplementary notes).
  - Downloaded third-party upstream arXiv archives under `data/references/` (e.g. `arXiv:2611.34921v1` fetched on demand by `code/scripts/fetch_source.py` with SHA-256 verification; `arXiv:quant-ph/9910022v1` for which only `data/references/quant-ph-9910022/README.md` is shipped; optional external code table `selfdualcodes3.txt.bz2` for supplementary `check_qutrit_stabilizer_codes.py`) are gitignored and not redistributed, remaining under their original licenses.

---

## Q2: Main scientific contribution

**Prompt:** Why does Faisal's square local-map ansatz stop at local dimension $d = 8$, what obstruction occurs at $d = 3$, and how does this paper overcome both to reach every local dimension $d \ge 3$?

**Fresh agent answer:**
- **Why Faisal's square ansatz stops at $d = 8$** (`paper/npt_minimal_dimension_note.tex`, Eqs. (2)–(3), Appendix B §4):
  - Positive rescaling of the square $U(d)$-covariant local CP maps $\mathcal{E}_A(X)=a\operatorname{tr}(X)\openone-bX^T$ and $\mathcal{E}_B(X)=c\operatorname{tr}(X)\openone+eX$ leaves only two free ratios ($a/b$, $c/e$), while $U(d)$-covariance confines $J_\mathcal{S}$ to the span of $4! = 24$ partially transposed permutations (dimension $24$ for $d \ge 4$, $23$ for $d = 3$).
  - At $d = 3$, compressing the $N = 1$ block-positivity inequality onto $\ket{2,2}$ and $(\ket{2,1},\ket{1,2})$ at $\ket{z} = \ket{1,2}$ yields a $3 \times 3$ matrix $M$ with $\det M = (1+y)g(x,y) < 0$ throughout the NPT interval $x \in ((1+3y)/(3+y), 1]$ (Appendix B §4). For $4 \le d \le 7$, numerical optimization over $a/b \in [1,4]$ remains strictly PPT ($7\alpha_{\mathrm{F}} \approx -0.980 > -1$ at $d = 7$).
  - Downward projection onto $\mathbb{C}^k \otimes \mathbb{C}^k$ ($k < d$) maps $\beta \mapsto \beta_k = \frac{k}{d}(\beta + 1) - 1$, which is PPT whenever $\beta \le d/k - 1$; since $\beta = 1/23 < 1/7$, Faisal's $d = 8$ state loses NPT on every $7 \times 7$ subspace.
- **Obstruction at $d = 3$** (Main text, Appendix B §4):
  - Single-branch $\operatorname{Sym}^p(\mathbb{C}^3)$ fails across $1 \le p \le 32$: analytic ($p = 1$), exact rational Bernstein bounds ($1 \le p \le 5$, `check_qutrit_symmetric_obstruction.py`), and exact rational SDP duals ($6 \le p \le 32$, `qutrit_symmetric_duals.json`, `check_qutrit_symmetric_duals.py`).
  - Reducible $\mathbb{C}^3 \otimes \mathbb{C}^3$ is ruled out by a 13-box rational dual proving $\operatorname{tr}(\Pi_3 \rho) > 2.9 \times 10^{-3}$ (exact lower bound $293842/10^8$; `qutrit_multiplicity_duals.json`, `check_qutrit_multiplicity.py`).
  - By the one-sided $U(3)$ reduction (Appendix B §4), these exclusions hold for any NPT output state and completely arbitrary $\mathcal{H}_{B'}, \mathcal{H}_B, \mathcal{E}_B$, and pure seed on Bob's side.
- **How this paper overcomes both to reach every $d \ge 3$:**
  - Formulates the general auxiliary-space single-copy criterion (Eqs. (4)–(5), Appendix A §1) with unrestricted auxiliary input spaces and arbitrary pure entangled seeds, proving the heterogeneous all-copy Bell-overlap cap $(1+\sqrt{2})/4$ and $E_D^{\mathcal{P}} = 0$ across $\mathrm{LOCC}_{\mathbb{N}} \le \mathcal{P} \le \overline{\mathrm{SEP}}$.
  - Uses bosonic spaces $\operatorname{Sym}^p(\mathbb{C}^d)$ for $d = 5$ ($p = 2$) and $d = 4$ ($p = 7$, Bargmann–Fock harmonic reduction in Lean 4), fermionic $\bigwedge^3(\mathbb{C}^6)$ with identical local channels ($t = 5/13$) for $d = 6$, and isometric upward embeddings plus $U \otimes U$ twirling (Eq. (6)) to cover all $d \ge 4$ (plus Gurvits–Barnum separable-ball mixing for open balls of non-Werner states).
  - At $d = 3$, attaches an auxiliary qubit flag $\mathcal{H}_{A'} = \operatorname{Sym}^p(\mathbb{C}^3) \otimes \mathbb{C}^2$ (Eqs. (15)–(20)) with coherent matched-branch seed $\ket{\psi} = \frac{1}{\sqrt{2}}(\ket{\Phi_r}\ket{1,1} + \ket{\Phi_r}\ket{2,2})$. Setting $J_\mathcal{S} = 0$ on unmatched flags while retaining nonzero cross-branch coherence $(J_\mathcal{S})_{11,22} = (J_\mathcal{S})_{22,11}^T$ on matched flags—preserved by simultaneous input transposition $T_{A'B'}$ (Eq. (19))—decouples via $SU(3)$ Casimir splitting into $3p + 1 = 163$ blocks of order $\le 8$ at $p = 54$, certifying $-1/1850 \le f < 0$ and establishing the sharp minimal-dimension theorem $d \ge 3$ (`NPTEnt.exists_npt_bound_entangled_iff_three_le`).

---

## Q3: Headline numerical & formal claim audit

**Prompt:** Inspect the shipped certificates in `data/certificates/` (and `LowerWerner.lean`, `NPTDimensions.lean`, `quick_audit.py`) and compare the observed exact values for $d = 3$ ($p = 54, 44$), $d = 4, 5, 6, 8$ against Table I of `paper/npt_minimal_dimension_note.tex`. Clearly distinguish unconditional Lean 4 kernel proofs from exact Python verifiers.

**Fresh agent answer:**
Executed `python3 -B code/figure-reproduction/quick_audit.py` and `python3 -B code/scripts/check_no_admissions.py` (`Admission scan passed (478 project Lean files).`), and directly audited `LowerWerner.lean`, `NPTDimensions.lean`, `QutritChoi.lean`, `FourChoi.lean`, `FourChoi/Dimensions.lean`, `SymmetricPowerDistillability.lean`, `ExteriorSix/State.lean`, `ExteriorSixEndpoint.lean`, `Werner.lean`, and `Main.lean`:

| Case | Observed $\dim(\mathcal{H}_{A'})$ | Observed $\rho_\beta$ | Observed $f$ | Observed $\beta$ | Observed $\lambda_{\min}(\rho^{T_A})$ | Table I match | Evidence level |
|---|---|---|---|---|---|---|---|
| $d=3, p=44$ (`qutrit_flags_44.json`, 133 blocks) | $2070$ | $(120001\openone - 40003\Pi_3)/960000$ | $-1/40000$ | $8/120001$ | $-1/120000$ | Exact | Exact rational Python verifier (`check_qutrit_flags.py`); state itself also lies inside the Lean-proved interval $[-1/1850, 0)$ |
| $d=3, p=54$ (`qutrit_flags_1850.json`, 163 blocks) | $3080$ | $(5551\openone - 1853\Pi_3)/44400$ | $-1/1850$ | $8/5551$ | $-1/5550$ | Exact | **Unconditional Lean 4 kernel proof** (`QutritChoi.qutrit1850_undistillable`, `NPTEnt.qutrit_npt_bound_entangled`, `exists_npt_bound_entangled_iff_three_le`) + exact Python verifiers |
| $d=4, p=7$ (`symmetric_four.json`, 149 terms) | $120$ | $(399\openone - 100\Pi_4)/5984$ | $-1/1496$ | $1/399$ | $-1/5984$ | Exact | **Unconditional Lean 4 kernel proof** (`FourChoi.four_npt_undistillable`, `embeddedFour_npt_undistillable` for all $d \ge 4$) + exact Python verifiers |
| $d=5, p=2$ (`symmetric_five.json`, 34 terms) | $15$ | $(1547\openone - 311\Pi_5)/37120$ | $-1/928$ | $8/1547$ | $-1/4640$ | Exact | Exact rational Python certificate (`check_symmetric_power.py`, `check_symmetric_weight_blocks.py`) + Lean 4 bridge (`SymmetricPowerOccupation.five_undistillable_of_choi`) |
| $d=6, \bigwedge^3\mathbb{C}^6$ (`exterior_six.json`, 33 terms) | $20$ | $(29\openone - 5\Pi_6)/1014$ | $-1/169$ | $1/29$ | $-1/1014$ | Exact | Exact integer Python certificate (`check_exterior_six.py`) + Lean 4 bridge (`ExteriorSix.rho_undistillable_of_choi`, `Q_seed_kernel`) |
| $d=8, p=1$ (`manifest.json` + 6 witness JSONs) | $8$ | $(23\openone - 3\Pi_8)/1448$ | $-1/181$ | $1/23$ | $-1/1448$ | Exact | **Unconditional Lean 4 kernel proof** (`Certificate.appendixA_certificate`, `Main.npt_bound_entangled`, KLC superactivation, SST Corollary 1, `traceNorm_coherence_le`) + exact Python verifiers |

The agent also accurately noted that the $d = 3$ obstructions (`qutrit_symmetric_duals.json`, 27 degrees `6..32`; `qutrit_multiplicity_duals.json`, 13 boxes; $1 \le p \le 5$ Bernstein bounds) and extra $d = 8, 9$ certificates are verified by exact rational Python scripts only.

---

## Q4: Reproduction commands, `.venv`/network requirements, and RAM/runtime warnings

**Prompt:** What are the fastest lightweight checks offline, what requires `.venv` or network downloads, and what RAM/runtime warnings apply to heavy verifiers and Lean 4 builds?

**Fresh agent answer:**
- **Fast offline stdlib checks (`python3 -B`):** `quick_audit.py` (~0.1 s), `check_no_admissions.py` (~0.1 s), `check_symmetric_power.py` for $d=5$ (~0.1 s) and $d=4$ (~1.6 s), `check_four_choi_source.py` (~0.1 s), `export_certificate_witnesses.py --check && generate_lean_certificate.py --check` (~0.3 s), `check_qutrit_symmetric_obstruction.py` (~1.2 s), `check_qutrit_symmetric_duals.py 6 7 8` (~1.3 s spot check), `check_exterior_six.py` (~12.6 s), `test_verification_guards.py`, and extra $d=8,9$ `check_additional_certificates.py` (~43 s).
- **`.venv` (`environment/requirements.txt`: `numpy>=1.26`, `python-flint>=0.6`) checks (`.venv/bin/python -B`):** fast checks `check_symmetric_weight_blocks.py data/certificates/symmetric_five.json` (~0.2 s) and `check_qutrit_multiplicity.py` (~1.7 s); heavier checks `check_qutrit_flags.py` (~52 s for $p=44$, ~108 s per $p=54$ file) and `check_qutrit_pieri.py` (~251 s). Discovery scripts (`search_*.py`) need `cvxpy`/`scipy` and are not needed for verification.
- **Network downloads:** `code/scripts/fetch_source.py` downloads SHA-256-pinned `arXiv:2611.34921v1` into gitignored `data/references/2611.34921/` (needed only for `check_certificate.py` and `reduce_certificate_symmetry.py`); `lake exe cache get` fetches prebuilt Mathlib `.olean`s before `lake build`.
- **RAM and runtime warnings:** Never compile Mathlib from source (always run `lake exe cache get` first; full build + axiom audit takes ~9–15 min with cache vs. hours without). `lake build NPTEnt.Main` requires **~11 GiB RAM** per 42×42 kernel block; use the sequential low-memory wrappers `sh code/scripts/build_four_choi.sh` (~1.48 GiB physical / ~3.84 GiB RSS) and `sh code/scripts/build_qutrit_choi.sh` (~1.16 GiB physical / ~3.38 GiB RSS). Full `check_qutrit_symmetric_duals.py` ($6 \le p \le 32$) takes > 15 min single-threaded and should be parallelized via `xargs -P`.
