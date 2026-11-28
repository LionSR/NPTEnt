# QICLean integration

General entanglement theory belongs in QICLean; NPTEnt contains the explicit
state, local maps, certificate data, and their mathematical application. The
initial foundations landed in QICLean main via
[PR #1245](https://github.com/LionSR/QICLean/pull/1245), and the unified Cirac
LOCC, distillability, witness, and superactivation theory is on branch
[feat/cirac-locc-distillability](https://github.com/LionSR/QICLean/tree/feat/cirac-locc-distillability)
in [PR #1252](https://github.com/LionSR/QICLean/pull/1252).

NPTEnt pins published immutable QICLean commit
`fc388798212ca57550d173cd2e9071dbe82867ae` in `lakefile.toml` and
`lake-manifest.json`. There is no absolute path dependency. Former downstream
copies `NPTEnt.RecurrenceAmplification`, `NPTEnt.QubitRecurrence`, and
`NPTEnt.TwoQubitDistillability` have been upstreamed into QICLean and deleted
from NPTEnt so generic definitions and theorems exist in a single canonical
place.

## Mathematical boundary

QICLean owns:

- Tensor stability of symmetric order intervals, auxiliary-map and
  Choi-certificate criteria, the two-form spectral split, and coherence and
  Bell-overlap inequalities.
- Finite-copy distillability definitions, two-qubit filter/coisometry and
  Bell-fraction criteria, the 12-element finite isotropic twirl, bilateral
  parity filtering, rational recurrence amplification, and uniform Bell-overlap
  obstructions (`RecurrenceAmplification`, `QubitRecurrence`,
  `TwoQubitDistillability`, `FiniteCopyDistillability`,
  `SeparableOperationTensor`).
- Bipartite Choi isomorphism, local Bell-filter recovery, separable-map
  characterizations, and completely PPT-preserving maps (`BipartiteChoi`,
  `CompletelyPPTPreserving`).
- Kraus-Lewenstein-Cirac distillation witnesses, decomposability
  characterizations, $N$-copy PPT superactivation, and non-decomposable
  entanglement witness construction (`DistillationWitness`, `Superactivation`).
- Operational LOCC distillability and asymptotic distillable entanglement on
  QICLean's single circuit model (`Distillation`, `BipartiteCircuit`,
  `LOCCRecurrence`, `OperationalDistillability`), including the topological
  closures `IsBipartiteLOCCClosure` and `IsSeparableTPChannelClosure`, the
  pure-target Fuchs-van de Graaf bound, constructive finite-round LOCC
  repeat-until-success amplification, and equivalence with finite-copy
  distillability across finite-round LOCC, its closure, separable TP channels,
  and their closure.

NPTEnt owns only the paper-specific objects:

- The dimension-8 Werner state `NPTEnt.Werner`,
- The explicit local CP maps `NPTEnt.LocalMaps`,
- The exact rational Appendix A certificate and symmetry-reduced LDL checks
  `NPTEnt.Certificate.*`,
- The concrete assembly and endpoints `NPTEnt.Main`.

External programs may discover rational witnesses. The accepted mathematical
argument is self-contained over QICLean and Mathlib; numerical output is not a
proof assumption.

## API hygiene

All five Cirac-line developments live on QICLean's single canonical API with no
parallel definition hierarchies:

- `QuantumCircuit.minDistillationError`, `QuantumCircuit.distillableEntanglement`,
  and `QuantumCircuit.IsOperationallyDistillable` (defined directly via single-pair
  `minDistillationError P ρ N 1`).
- `QuantumCircuit.Circuit (Geometry.sites Bool) KrausGate` for finite-round
  adaptive LOCC circuits, plus `ClosureClass` for topological closures.
- `Matrix.rectangularChoiLinearEquiv` for bipartite Choi operators.
- `QuantumInfo.bipartiteCopies`, `Matrix.omegaProj`, `Matrix.HasSchmidtRankLE`,
  `Matrix.IsSeparable`, `Matrix.IsPPT`, and `Matrix.IsDecomposableWitness`.
