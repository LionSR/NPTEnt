# Comparator statements

Each directory under `NPTEntComparator` pairs a short statement file (`Challenge.lean`), which
imports Mathlib only, with its proof (`Solution.lean`), and `lake comparator` checks that the two
state the same theorems. The file `formalization.yaml` is the metadata required by the
[Palomar registry](https://palomar-registry.org).

| Directory | Theorem |
|---|---|
| `MinimalDimension` | Undistillable states with negative partial transpose exist on `ℂ^d ⊗ ℂ^d` if and only if `d ≥ 3`; the two-qutrit Werner states with swap expectation in `[-1/1850, 0)` are examples |

```sh
lake build NPTEntComparator
lake comparator --config=code/comparator/NPTEntComparator/MinimalDimension/comparator.json
```
