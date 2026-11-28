# Finite-copy and operational LOCC undistillability

For the concrete state $\rho=(23I-3F)/1448$ on $\mathbb C^8\otimes\mathbb C^8$,
`NPTEnt.Main` proves finite-copy undistillability, operational single-pair
undistillability across finite-round LOCC, its closure (covering infinite-round
LOCC), separable TP channels, and their closure, zero asymptotic distillable
entanglement rate across those same classes, and for every $N>0$ the existence
of a non-decomposable Kraus-Lewenstein-Cirac entanglement witness and a PPT
entangled superactivator.

## Finite-copy criterion

`NPTEnt.Main.isFiniteCopyUndistillable_rho` proves the standard
Dür-Cirac-Lewenstein-Bruß finite-copy criterion: for every $N>0$ and every
vector $\psi$ of Schmidt rank at most two,
$$
\langle\psi|(\rho^{\otimes N})^{T_A}|\psi\rangle\ge0,
\qquad
\langle\psi|(\rho^{\otimes N})^{T_B}|\psi\rangle\ge0.
$$
The Alice and Bob forms are
`partialTransposeFst_bipartiteCopies_rho_schmidtRankLE_two_nonneg` and
`partialTransposeBob_bipartiteCopies_rho_schmidtRankLE_two_nonneg`. Copies use
party-major coordinates. For this real symmetric Werner state, the two partial
transposes agree entrywise (`partialTransposeBob_bipartiteCopies_rho_eq_fst`).

## Operational LOCC equivalence and closure

Upstream in QICLean (`QICLean.Circuit.Model.LOCCRecurrence` and
`QICLean.Circuit.Model.OperationalDistillability`), a constructive adaptive
finite-round LOCC protocol combines local filtering, a two-round adaptive
realization of the 12-element finite isotropic twirl, iterated trace-preserving
bilateral parity measurements implementing
$$
g(f)=\frac{10f^2-2f+1}{8f^2-4f+5},
$$
and an adaptive repeat-until-success loop on independent copy blocks. Combined
with the pure-target Fuchs-van de Graaf bound
$\|\sigma-\Omega_2\|_1 \le 2\sqrt{1-\operatorname{Re}\mathrm{Tr}(\Omega_2\sigma)}$,
this proves that finite-copy distillability is equivalent to operational
single-pair distillability (`QuantumCircuit.IsOperationallyDistillable`) for
every protocol class between finite-round LOCC and the topological closure of
separable TP channels, including:

- finite-round bipartite LOCC (`IsBipartiteFiniteRoundLOCC`),
- the closure of finite-round LOCC (`IsBipartiteLOCCClosure`), covering
  infinite-round LOCC,
- trace-preserving product-Kraus separable channels (`IsSeparableTPChannel`),
- their closure (`IsSeparableTPChannelClosure`).

Applied to `Werner.rho`, the uniform Bell-overlap cap $(1+\sqrt2)/4<1$ yields:

- `not_isOperationallyDistillable_isBipartiteFiniteRoundLOCC_rho`,
- `not_isOperationallyDistillable_isBipartiteLOCCClosure_rho`,
- `not_isOperationallyDistillable_isSeparableTPChannel_rho`,
- `not_isOperationallyDistillable_isSeparableTPChannelClosure_rho`,
- `distillableEntanglement_isBipartiteLOCCClosure_rho_eq_zero`,
- `distillableEntanglement_isSeparableTPChannelClosure_rho_eq_zero`,
- combined endpoint `npt_bound_entangled`.

## Non-decomposable witnesses and PPT superactivation

Following Cirac-Dür-Kraus-Lewenstein (2001) and Kraus-Lewenstein-Cirac (2002),
`NPTEnt.Main.klcWitnessCopies_rho_nonDecomposable_and_exists_ppt_entangled_superactivation`
shows that for every $N>0$:

1. The $N$-copy Kraus-Lewenstein-Cirac operator
   $W_{\rho^{\otimes N}} = \Omega_2 \boxtimes (\rho^{\otimes N})^{T_A}$ is a
   Hermitian, trace-one, non-decomposable entanglement witness.
2. There exists a trace-one PPT entangled state $\sigma$ (hence operationally
   undistillable under $\overline{\mathrm{LOCC}}$ and $\overline{\mathrm{SEP}}$)
   such that $\rho^{\otimes N} \boxtimes \sigma$ is both $1$-distillable and
   operationally distillable by finite-round LOCC.

## Ownership

All general theorems live upstream in QICLean (`RecurrenceAmplification`,
`QubitRecurrence`, `TwoQubitDistillability`, `BipartiteChoi`,
`CompletelyPPTPreserving`, `DistillationWitness`, `Superactivation`,
`Distillation`, `BipartiteCircuit`, `LOCCRecurrence`,
`OperationalDistillability`). Only the concrete dimension-8 state, maps,
certificate, and assembly remain in NPTEnt.
