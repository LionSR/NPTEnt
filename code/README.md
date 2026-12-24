# Code

All Lean 4 proofs, exact-arithmetic Python verifiers, witness generators, and figure/table reproduction documentation live under `code/`.

## Layout

- [`code/lean/`](lean/) — Lean 4 library `NPTEnt` (`NPTEnt.lean` and `NPTEnt/`), built from the root [`lakefile.toml`](../lakefile.toml) (`srcDir = "code/lean"`) against pinned [QICLean](https://github.com/LionSR/QICLean) (`a90eea7c`) and Mathlib (`v4.36.0-rc1`). Key entry points:
  - `code/lean/NPTEnt/Main.lean` — end-to-end $d = 8$ bound entanglement (`npt_bound_entangled`), finite-copy & operational undistillability across $\mathrm{LOCC}_{\mathbb{N}} \le \mathcal{P} \le \overline{\mathrm{SEP}}$, all-$N$ non-decomposable KLC witnesses, PPT superactivation, and unconditional Shor–Smolin–Terhal nonadditivity and nonconvexity of $E_D^{\mathcal{P}}$.
  - `code/lean/NPTEnt/NPTDimensions.lean` — sharp minimal-dimension characterization `exists_npt_undistillable_iff_three_le` and `exists_npt_bound_entangled_iff_three_le` ($\mathbb{C}^d \otimes \mathbb{C}^d$ admits NPT bound entanglement iff $d \ge 3$), and `qutrit_npt_bound_entangled` on $-1/1850 \le f < 0$.
  - `code/lean/NPTEnt/QutritChoi.lean` & `QutritChoi/` — full Lean 4 proof of the $d = 3$, $p = 54$ flag-assisted certificate at $f = -1/1850$ and the certified qutrit Werner interval.
  - `code/lean/NPTEnt/FourChoi.lean`, `FourChoi/`, & `FourChoi/Dimensions.lean` — full Lean 4 proof of the $d = 4$, $p = 7$ harmonic certificate and coordinate embeddings into all $d \ge 4$.
  - `code/lean/NPTEnt/Certificate/` — kernel-checked $S_8$-orbit blocks (`Blocks/`) and symmetry reduction (`Symmetry.lean`, `Verification.lean`) for Faisal's $d = 8$ Appendix A certificate.
  - `code/lean/NPTEnt/TraceNormCoherence.lean` — Lean 4 proof of Faisal's arbitrary-PSD-filter trace-norm coherence bound (Lemma 5).
  - `code/lean/NPTEnt/SymmetricPowerDistillability.lean`, `ExteriorSixEndpoint.lean`, `QutritWerner.lean`, `Certificate/QutritAKLT.lean` — $d = 5$, $d = 6$ bridge theorems and $d = 3$ endpoint studies.
- [`code/scripts/`](scripts/) — exact rational/integer Python verifiers, witness generators, Lean admission/axiom audits, and sequential low-memory Lean build wrappers:
  - **Lean audit & build helpers:** `check_no_admissions.py`, `check_axioms.py`, `test_verification_guards.py`, `build_four_choi.sh`, `build_qutrit_choi.sh`, `write_badges.py`.
  - **Table I / Table II exact verifiers:** `fetch_source.py`, `check_certificate.py`, `export_certificate_witnesses.py`, `generate_lean_certificate.py`, `check_additional_certificates.py`, `check_four_choi_source.py`, `check_symmetric_power.py`, `check_symmetric_weight_blocks.py`, `check_exterior_six.py`, `check_qutrit_flags.py`, `test_qutrit_flag_blocks.py`, `check_qutrit_pieri.py`, `check_qutrit_multiplicity.py`, `check_qutrit_symmetric_duals.py`, `check_qutrit_symmetric_obstruction.py`.
  - **Search, generation, and supplementary endpoint scripts:** `search_*.py`, `generate_*.py`, `gen_exterior_projection.py`, `reduce_certificate_symmetry.py`, `check_qutrit_{aklt,bell_*,four_*,quarter,schur,stabilizer_codes,w_block,werner_*}.py`, `check_two_qutrit_copies.py`, `check_four_site_*.py`.
- [`code/figure-reproduction/README.md`](figure-reproduction/README.md) — authoritative APP figure and table reproduction map with quick claim checks, exact commands, inputs, statuses, and runtimes.

## Environment and runner prefixes

See [`environment/README.md`](../environment/README.md) for setup commands, tested platform, memory requirements, and exact runner prefixes (`python3`, `.venv/bin/python`, `lake`). Run all commands from the repository root.
