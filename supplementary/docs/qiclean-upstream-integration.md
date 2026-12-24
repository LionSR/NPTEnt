# QICLean integration

General entanglement theory belongs in QICLean; NPTEnt contains the explicit
state, local maps, certificate data, and their mathematical application. The
initial foundations landed in QICLean `main` via
[PR #1245](https://github.com/LionSR/QICLean/pull/1245), the unified Cirac
LOCC, distillability, witness, and superactivation theory landed via
[PR #1252](https://github.com/LionSR/QICLean/pull/1252), arbitrary-PSD
trace-norm coherence, finite Choi certificate algebra, BDSW one-way Bell
hashing / SST nonadditivity and nonconvexity, and rate/flag criteria landed via
[PR #1253](https://github.com/LionSR/QICLean/pull/1253)–[#1256](https://github.com/LionSR/QICLean/pull/1256),
and `operatorSchmidtMap_bipartiteTensor`, `SeparableOperation.depolarizing`, and
`SeparableOperation.isFiniteCopyUndistillable_map` landed via
[PR #1264](https://github.com/LionSR/QICLean/pull/1264).

NPTEnt pins published immutable QICLean `main` commit
`061ecaa4827f9bb1a5056ba9e5614ff8f6926d5d` in `lakefile.toml` and
`lake-manifest.json`. There is no absolute path dependency. Former downstream
copies `NPTEnt.RecurrenceAmplification`, `NPTEnt.QubitRecurrence`, and
`NPTEnt.TwoQubitDistillability`—as well as duplicated `joint_kronecker`,
local depolarizing, and separable-operation undistillability-transfer proofs—have
been upstreamed into QICLean and deleted from NPTEnt so generic definitions and
theorems exist in a single canonical place.

QICLean has since removed two kinds of declaration that only NPTEnt used: the rational
LDL certificate checker (QICLean `5d9ce70c`), now `NPTEnt.RationalCertificate`, and the
orbit-transport criterion and the operator-Schmidt map of a grouped tensor product
(QICLean `0dddec6a`), now `NPTEnt.MatrixLemmas`. They keep their names and statements.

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

NPTEnt owns only the concrete paper- and dimension-specific objects:

- The dimension-8 Werner state `NPTEnt.Werner`, local CP maps `NPTEnt.LocalMaps`,
  Appendix A certificate `NPTEnt.Certificate.*`, arbitrary-filter Lemma 5
  specialization `NPTEnt.TraceNormCoherence`, and concrete assembly `NPTEnt.Main`.
- The lower-dimensional Werner states and certificates (`NPTEnt.LowerWerner`,
  `NPTEnt.FourChoi.*`, `NPTEnt.QutritChoi.*`, `NPTEnt.SymmetricPower*`,
  `NPTEnt.ExteriorSix*`, `NPTEnt.QutritWerner`, `NPTEnt.Certificate.QutritAKLT`),
  together with the exact minimum-dimension characterization `NPTEnt.NPTDimensions`.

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
