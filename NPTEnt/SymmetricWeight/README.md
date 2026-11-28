# Full-weight positivity pathway

## Mathematical interface

`Gram.lean` proves the following reduction. Let $A$ be an integral square
matrix, $B$ an integral rectangular matrix, and $s>0$ an integer. If
$R=sA-BB^{\mathsf T}$ is symmetric and

$$R_{ii}\geq\sum_{j\ne i}|R_{ij}|,$$

then $A$, embedded entrywise in $\mathbb C$, is positive semidefinite.
The row-dominance implication follows from the Hermitian Gershgorin theorem.
`checkGramResidual` evaluates only integer equalities and inequalities.

`Block.lean` stores the **original integral form** $A$, a positive scale $D$,
and a dyadic Gram proposal $2^{-b}C$. Its exact residual is

$$D\bigl(2^{2b}A-DCC^{\mathsf T}\bigr).$$

Thus it supplies `s = D * 2^(2*b)` and `B = D*C` to the reduction.
There is no rounding-error lemma or trusted numerical test in this inference.
A floating-point factor is only a proposal; integer row dominance accepts it.

`Coverage.lean` reuses the pinned QICLean finite-fiber decomposition.
Its enumerated-block interface requires an **equivalence onto each entire
fiber**, not merely a spanning claim about highest-weight vectors.
The separate FiveOrbit.lean module proves mode-permutation transport for the
five-dimensional occupation formulas, including transport to sorted weights.
The connection from these transported matrices to the stored forms is still missing.

## Concrete checked boundary

The degree-two, dimension-five source has 14 dominant full-weight representatives
of orders

```text
1, 1, 3, 3, 4, 4, 7, 7, 12, 13, 28, 45, 71, 109.
```

`five-full.json` retains their explicit coordinate lists, all three original
integer forms, integer Gram factors, exact margins, and source SHA-256.
All 42 forms pass integer-only recomputation and Gram checks.
This is **computational evidence**, not a Lean proof of the full certificate.

`FiveSmall.lean` proves positivity of the 30 stored matrices of order at most
13 using `decide +kernel`, followed by checker soundness. These are positivity
theorems about the **stored matrices only**. Their identification with the
other worker’s Choi/auxiliary formulas, the singlet-lift removal, and complete
weight-orbit coverage remain separate obligations. In particular this module
does not assert that the dimension-five certificate is established.

The four remaining representative orders are 28, 45, 71 and 109; their
witnesses are present but have **not** been kernel-checked here.
No highest-weight restriction is used.

## Reproduction

```sh
# Discovery and exact acceptance of every d=5 full representative:
python3 -B scripts/generate_symmetric_weight_gram.py --dimension 5 --max-order 109 \
  --output NPTEnt/SymmetricWeight/five-full.json
# Integer-only recheck; this path does not import NumPy:
python3 -B scripts/generate_symmetric_weight_gram.py \
  --verify NPTEnt/SymmetricWeight/five-full.json
# Revalidate the stored small witnesses and compare generated Lean:
python3 -B scripts/generate_symmetric_weight_lean.py \
  NPTEnt/SymmetricWeight/five-full.json NPTEnt/SymmetricWeight/FiveSmall.lean --check
lake build NPTEnt.SymmetricWeight.Coverage NPTEnt.SymmetricWeight.FiveSmall
```

The packed Python product translates signed rows by their maximum magnitude,
chooses a power-of-two radix exceeding every convolution coefficient, extracts
the middle coefficient of an integer product, and removes the translation.
Six direct-product regression examples include empty, signed, and >100-bit
entries; asymmetric and indefinite residuals are rejected. The packed-product
identity is **not yet formalized in Lean**.

## Measured costs

On the shared arm64 workspace, all 42 Python proposals and exact acceptance
checks took 2.23 seconds; the JSON is 1,190,450 bytes. The first Lean pilot
(18 forms, orders at most four) built in about 5 seconds after its dependencies.
Thirty forms through order 13 took 28 seconds with ordinary `decide`, around
36 seconds with `decide +kernel` in a subsequent run, and 107 seconds in the
final concurrent build. These are observed module build times, not scaling
guarantees; the shared workers cause substantial contention.

The present Lean checker recomputes Gram entries with finite sums, costing
roughly $O(n^2k)$ integer operations. A proved packed-product checker or a
more efficient reflected dot-product representation is needed before treating
large full blocks as tractable kernel checks. Dimension four was redirected
to the independent harmonic-kernel development; no d=4 artifacts are retained
here.
