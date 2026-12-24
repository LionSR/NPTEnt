# Partial certificates in dimensions five and six

This development extends the shared symmetric-power foundations and complete
ququart proof in draft [#2](https://github.com/LionSR/NPTEnt/pull/2). Dependency
pins are unchanged. Neither dimension five nor dimension six has an unconditional
all-copy undistillability theorem in this development.

## Dimension five

For $\rho_5=(1547I-311F)/37120$, the sparse rational auxiliary has a
Lean-proved full physical complex kernel equation:

$$
 (J_C-Q)(\bar u\otimes I)=0.
$$

[FiveBridge](../../code/lean/NPTEnt/SymmetricCertificate/FiveBridge.lean) removes the
integer witness scale and identifies $J_C$ and $u$ with the preparing maps
and seed. All auxiliary rows are checked in two canonical output sectors;
[KernelOrbit](../../code/lean/NPTEnt/SymmetricCertificate/KernelOrbit.lean) transports the
checks to every ordered output. [FiveOrbit](../../code/lean/NPTEnt/SymmetricWeight/FiveOrbit.lean)
proves simultaneous mode relabeling, including reduction to sorted weights.

[FiveSmall](../../code/lean/NPTEnt/SymmetricWeight/FiveSmall.lean) proves positivity of
30 **stored** full-weight matrices, using integer Gram/residual witnesses and
kernel reduction. The matrices have order at most 13. The four remaining
representative orders are 28, 45, 71 and 109; their witnesses pass exact Python
arithmetic only. The JSON retains all 42 forms and their coordinate lists.

The stored matrices still need identification with the physical forms, removal
of the seed lift, and complete assembly into global positivity. The generic
fiber-decomposition theorem in [Coverage](../../code/lean/NPTEnt/SymmetricWeight/Coverage.lean)
requires equivalences onto entire fibers; it does not discharge those obligations.
The separate 27 highest-weight restrictions on the base branch are not a global
positivity proof either.

## Dimension six

For $\rho_6=(29I-5F)/1014$, Lean proves density, NPT, local complete
positivity and preparation using $\bigwedge^3\mathbb C^6$. The signed-permutation
witness is exported as sparse column-orbit data. Let $R$ denote that rational
raw auxiliary, let $J$ be the preparing Choi matrix, and let $V$ be the 36
signed-singlet columns. Lean proves $V^*V=20I$. It defines

$$
 P=I-VV^*/20,\qquad Q=J-P(J-R)P,
$$

and proves the full complex equation $(J-Q)V=0$, together with weight support
and an explicit rational evaluator. These facts do not assert positivity.
[Projected auxiliary](../../code/lean/NPTEnt/ExteriorSix/Projected.lean) ·
[Kernel](../../code/lean/NPTEnt/ExteriorSix/SeedKernel.lean)

The theorem
[rho_undistillable_of_projected_positive](../../code/lean/NPTEnt/ExteriorSixEndpoint.lean)
uses that proved kernel equation but explicitly assumes

$$
 J+Q\succeq0,\qquad J-Q\succeq0,\qquad Q^{\Gamma_{\rm in}}\succeq0.
$$

The exact Python verifier checks the **raw** auxiliary $R$, not the three
positivity hypotheses for the Lean projection. Equality with $R$ is proved
conditionally on its raw kernel equation; Python does not discharge that Lean
hypothesis. No numerical or external certificate result is imported as an axiom.

## Reproduction and verification boundary

After obtaining the pinned dependency caches, the focused import is:

```sh
lake build NPTEnt.LowDimensionalCertificates
```

Independent computational checks and source reproduction:

```sh
python3 -B scripts/check_symmetric_power.py data/certificates/symmetric_five.json
python3 -B scripts/generate_symmetric_choi_five.py --check
python3 -B scripts/generate_symmetric_choi_checks.py --check
python3 -B scripts/generate_symmetric_choi_paths.py --check
python3 -B scripts/generate_symmetric_weight_gram.py --verify NPTEnt/SymmetricWeight/five-full.json
python3 -B scripts/generate_symmetric_weight_lean.py NPTEnt/SymmetricWeight/five-full.json NPTEnt/SymmetricWeight/FiveSmall.lean --check
python3 -B scripts/check_exterior_six.py
python3 -B scripts/gen_exterior_projection.py --check
```

All eight commands passed during preparation of this draft. They are exact
computational evidence and reproducibility checks, not Lean proofs. Targeted
Lean source and axiom checks are recorded in the PR verification report. A full
repository build, full CI suite, and blueprint checks have not been verified for
this draft. No blueprint proof status is changed.
