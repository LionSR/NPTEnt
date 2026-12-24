# Data

All exact certificate files shipped with this publication live in [`data/certificates/`](certificates/). External upstream paper references (not redistributed in git) are documented and fetched into [`data/references/`](references/).

## Shipped certificate datasets (`data/certificates/`)

All shipped certificate files contain exact integers or exact rational numbers (zero floating-point trust in verification). Total size on disk is ~4.3 MiB across 39 files.

| Files | Description | Produced by / verified by | Paper anchor |
|---|---|---|---|
| `qutrit_flags_1850.json` | Exact rational $SU(3)$ highest-weight certificate for $d=3$, $p=54$ ($163$ matched blocks of order $\le 8$), swap expectation $f = -1/1850$, $\rho_3 = (5551 I - 1853 F)/44400$, $\beta = 8/5551$ | Verified by `code/scripts/check_qutrit_flags.py` & `code/scripts/check_qutrit_pieri.py`; formalized in Lean 4 in `code/lean/NPTEnt/QutritChoi.lean` and `NPTDimensions.lean` | Table I, Eq. (7), Table II |
| `qutrit_flags.json`, `qutrit_flags_2000.json`, `qutrit_flags_44.json` | Earlier/companion $d=3$ rational certificates: $p=54$ at $f = -1/5000$ and $f = -1/2000$ ($163$ blocks), and $p=44$ at $f = -1/40000$ ($133$ blocks) | Verified by `code/scripts/check_qutrit_flags.py` (and `test_qutrit_flag_blocks.py`) | Table I ($p=44$), Table II, Appendix B §5 |
| `qutrit_symmetric_duals.json` | Exact rational SDP dual certificates ruling out single-branch $\operatorname{Sym}^p(\mathbb{C}^3)$ ($6 \le p \le 32$; $1 \le p \le 5$ handled by exact Bernstein bounds) | Verified by `code/scripts/check_qutrit_symmetric_duals.py` & `check_qutrit_symmetric_obstruction.py` | Main text ($d=3$ obstruction), Table II |
| `qutrit_multiplicity_duals.json` | Exact rational 13-box dual certificates ruling out reducible input $\mathbb{C}^3 \otimes \mathbb{C}^3$ ($\operatorname{Tr}(\Pi_3 \rho) > 2.9 \times 10^{-3}$) | Verified by `code/scripts/check_qutrit_multiplicity.py` | Main text ($d=3$ obstruction), Table II |
| `symmetric_four.json` | Exact rational occupation certificate for $d=4$, $\operatorname{Sym}^7(\mathbb{C}^4)$ ($r=120$, $149$ orbit terms), $\rho_4 = (399 I - 100 F)/5984$ ($f = -1/1496$, $\beta = 1/399$) | Verified by `code/scripts/check_symmetric_power.py` & `code/scripts/check_four_choi_source.py`; formalized in Lean 4 in `code/lean/NPTEnt/FourChoi.lean` & `FourChoi/Dimensions.lean` | Table I, Eq. (7), Table II |
| `symmetric_five.json` | Exact rational occupation certificate for $d=5$, $\operatorname{Sym}^2(\mathbb{C}^5)$ ($r=15$, $34$ orbit terms), $\rho_5 = (1547 I - 311 F)/37120$ ($f = -1/928$, $\beta = 8/1547$) | Verified by `code/scripts/check_symmetric_power.py` & `code/scripts/check_symmetric_weight_blocks.py`; bridged in `code/lean/NPTEnt/SymmetricPowerDistillability.lean` | Table I, Eq. (8), Table II |
| `exterior_six.json` | Exact integer signed-permutation certificate for $d=6$, $\bigwedge^3(\mathbb{C}^6)$ ($r=20$, identical local channels, $t = 5/13$, $33$ orbit terms), $\rho_6 = (29 I - 5 F)/1014$ ($f = -1/169$, $\beta = 1/29$) | Verified by `code/scripts/check_exterior_six.py`; bridged in `code/lean/NPTEnt/ExteriorSixEndpoint.lean` | Table I, Eqs. (8) & (13), Table II |
| `manifest.json`, `canonical_orbits_{J_plus_Q,J_minus_Q,Q_gamma_in}.json`, `reduced_blocks_{J_plus_Q,J_minus_Q,Q_gamma_in}.json` | Exact rational $LDL^T$ witnesses and SHA-256 manifest for Islam Faisal's $d = 8$ Appendix A certificate ($\rho = (23I - 3F)/1448$, $15$ canonical $S_8$-orbit blocks of sizes $1, 3, 6, 22, 42$, and $9$ stabilizer-reduced blocks of size $\le 6$) | Generated/checked by `code/scripts/export_certificate_witnesses.py --check`; converted to Lean kernel proofs by `code/scripts/generate_lean_certificate.py --check`; formalized in `code/lean/NPTEnt/Main.lean` | Table I ($d=8$), Table II |
| `qutrit_bell_face_{five,ten}.json.gz`, `qutrit_bell_penalty_five.json.gz`, `qutrit_four_double_trace_intervals.json.gz`, `qutrit_four_frames_*.json.gz`, `qutrit_four_singlet_plane.npz` | Supplementary exact integer/compressed certificates for the $d = 3$ endpoint witness $(2I - F)^{\otimes N}$ studies (Bell faces, double-trace intervals, singular frames, and four-site singlet planes) | Verified by `code/scripts/check_qutrit_bell_distribution.py`, `check_qutrit_bell_face.py`, `check_qutrit_four_double_trace_intervals.py`, `check_qutrit_four_singular_frames.py`, `check_qutrit_four_singlet_plane.py`; documented in `supplementary/docs/qutrit-werner-*.md` | Supplementary endpoint studies (not part of Table I claims) |

## External references (`data/references/`)

The repository does **not** redistribute downloaded arXiv source archives.

- **`data/references/2611.34921/` (required only for `check_certificate.py` and `reduce_certificate_symmetry.py`):**
  Islam Faisal, *Bound Entanglement with Negative Partial Transpose Exists*, [arXiv:2611.34921v1](https://arxiv.org/abs/2611.34921v1).
  - **Source URL:** `https://arxiv.org/src/2611.34921v1`
  - **Expected SHA-256 of archive:** `6a1c49f0563dff103de17bfd86cd9b2e56e3b0db3a97b0e280707b2836a60f7c`
  - **Download command (from repository root):**
    ```sh
    python3 code/scripts/fetch_source.py
    ```
  - **Local destination:** `data/references/2611.34921/source/` (and `source.tar.gz`), both gitignored.
  - **Required for default workflow?** Only for `code/scripts/check_certificate.py` (which independently parses Appendix A directly from `paper.tex`) and `code/scripts/reduce_certificate_symmetry.py`. All Lean 4 proofs, `export_certificate_witnesses.py --check`, `generate_lean_certificate.py --check`, and all $d = 3, 4, 5, 6$ verifiers run completely offline using shipped files in `data/certificates/`.
- **`data/references/quant-ph-9910022/README.md`:** Bibliographic notes and parameter translation for Dür, Cirac, Lewenstein, and Bruß (Phys. Rev. A 61, 062313, 2000; [arXiv:quant-ph/9910022v1](https://arxiv.org/abs/quant-ph/9910022v1)). No paper source is redistributed.
- **Optional external table (supplementary only):** `code/scripts/check_qutrit_stabilizer_codes.py` accepts Lars Eirik Danielsen's compressed self-dual ternary code classification table `selfdualcodes3.txt.bz2` from `https://www.codetables.de/larsed/nonbinary/` (SHA-256 verified inside the script; not required for any paper Table I/II claim).

## Quick cached-data inspection

Inspect the headline exact rational certificates in `data/certificates/` without running heavy Lean builds:

```sh
python3 - <<'EOF'
import json
for fn in ["qutrit_flags_1850.json", "qutrit_flags_44.json", "symmetric_four.json", "symmetric_five.json", "exterior_six.json"]:
    d = json.load(open(f"data/certificates/{fn}"))
    summary = {k: (f"<{len(v)} entries>" if isinstance(v, (list, dict)) and len(v) > 4 else v) for k, v in d.items()}
    print(fn, "=>", summary)
EOF
```

For full exact-arithmetic verification commands and expected outputs, see [`code/figure-reproduction/README.md`](../code/figure-reproduction/README.md).
