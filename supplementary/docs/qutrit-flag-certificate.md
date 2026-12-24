# A qutrit Werner state from two equivalent auxiliary summands

Let $F$ exchange the two copies of $V=\mathbb C^3$, and write
$f=\operatorname{Tr}(F\rho)$ for the swap expectation of a Werner state.
For every $-1/1850\le f<0$, the normalized qutrit Werner state has negative
partial transpose and is undistillable at every finite copy number. At the
left endpoint the state is
$$
                  \rho=\frac{5551 I-1853 F}{44400}.
$$
Its partial transpose has eigenvalue $-1/5550$ on the maximally entangled
line. Lean proves the endpoint by exhibiting a single Choi witness on the
full physical space. A separable operation then gives every other state in
the interval.
[All-copy theorem](../../code/lean/NPTEnt/QutritChoi.lean) · [Werner states](../../code/lean/NPTEnt/LowerWerner.lean)

The auxiliary representation is
$R=\operatorname{Sym}^p(V)\otimes\mathbb C^2$, with trivial action on
the second factor. The following four choices give direct certificates. Here
$x_1,x_2$ specify Alice's two local effects and $f=\operatorname{Tr}(F\rho)$.

| $p$ | $\dim R$ | $(x_1,x_2)$ | $f$ | Highest weights | Certificate |
|---:|---:|---|---:|---:|---|
| 44 | 2070 | $(1/1000,2193/2200)$ | $-1/40000$ | 133 | [Degree 44](../../data/certificates/qutrit_flags_44.json) |
| 54 | 3080 | $(1/1000,673/675)$ | $-1/5000$ | 163 | [Degree 54](../../data/certificates/qutrit_flags.json) |
| 54 | 3080 | $(1/10000,2693/2700)$ | $-1/2000$ | 163 | [Degree 54 at $-1/2000$](../../data/certificates/qutrit_flags_2000.json) |
| 54 | 3080 | $(1/10000,2693/2700)$ | $-1/1850$ | 163 | [Degree 54 at $-1/1850$](../../data/certificates/qutrit_flags_1850.json) |

For $f=-1/K$ the normalized output is
$((3K+1)I-(K+3)F)/(24K)$. Its negative partial-transpose eigenvalue is
$-1/(3K)$. In local dimension two every NPT state is distillable from one
copy, since every test vector has Schmidt rank at most two. Together with
the higher-dimensional embeddings, the qutrit example proves that a square
bipartite system admits an NPT undistillable state exactly when $d\ge3$.
[Dimension theorem](../../code/lean/NPTEnt/NPTDimensions.lean)

## The preparation

Write $H=\operatorname{Sym}^p V$ and $r=\dim H$. Let $A_0,A_1$ be
the trace-preserving multiples of the projections onto the complement of
$\operatorname{Sym}^{p+1}V$ and onto $\operatorname{Sym}^{p+1}V$ in
$H\otimes V$. Let $B_0,B_1$ be the trace-preserving multiples of the
contraction projection and its complement in $\bar H\otimes V$.
On label $s$, Alice takes $x_s A_0+(1-x_s)A_1$. Bob takes
$b_{s0}B_0+b_{s1}B_1$, where the four nonnegative rational weights in
the certificate sum to one. The local Choi matrices are diagonal in the
label basis. [Local projections and normalizations](symmetric-power-certificates.md#the-local-channels)

The input seed in the orthonormal occupation basis is
$$
             u=(2r)^{-1/2}\sum_{s=1}^2\sum_a |a,s\rangle|a,s\rangle .
$$
The prepared operator has trace $1/2$. Its normalized swap expectation is
$$
 \sum_{s=1}^2 (x_s,1-x_s)
   \begin{pmatrix}-1/p&1/2\\1&1/(p+3)\end{pmatrix}
   \binom{b_{s0}}{b_{s1}} .
$$
The verifier also obtains both eigenvalues of the prepared operator by
compressing the joint Choi form $J$ directly to the seed on the symmetric
and alternating output spaces, of dimensions six and three.

## The certificate

Only the matched input labels $(1,1),(2,2)$ occur in $u$. On their
sum write $D=J-Q$. The two off-diagonal blocks of $D$ may be nonzero
and are transposes of one another. Set $Q=0$ on the other labels.
Transposing both input indices preserves the matched-label space and reverses
the orientation of an off-diagonal label block. On the other labels the
two order inequalities follow from positivity of $J$.

There is a short calculation of the input partial transpose on each
multiplicity space. Decompose
$$
 H\otimes\bar H=\bigoplus_{k=0}^p U_k,\qquad
                U_k\ \text{of highest weight }(k,0,-k).
$$
If $C$ contracts one slot of each input, $C^*C$ has eigenvalue
$(p-k)(p+k+2)$ on $U_k$. Indeed commuting a contraction through the
successive insertions of a trace gives this eigenvalue on the trace-free
degree-$k$ summand. In the unnormalized occupation basis $C$ removes one
occurrence of the same letter from both inputs with coefficient $p$.
These integer operations separate the $U_k$ inside each joint highest-weight
space. Tensoring with the two output vectors adds two boxes to the highest
weight. The verifier checks that the resulting multiplicities, weighted by
the Weyl dimensions, sum to $9r^2$.

The input interchange identifies each $U_k$ with its conjugate. After this
identification, input partial transpose sends an intertwiner from auxiliary
degree $k$ to degree $l$ to one from $l$ to $k$.
To compute this small change of coordinates, use the contraction diagrams
whose two internal auxiliary trace counts have minimum at most one. The two
output slots force these counts to differ by at most two. Thus at most three
letters of either occupation participate in an internal trace and at most two
more meet an output slot. This bounds the changes to either occupation by
five. On each ordered pair of degrees the verifier checks that the restricted
diagrams have full row rank by rational elimination. Exchanging the two input
labels on the diagrams gives the transpose map. Its action on every selected
diagram and its square on every degree pair are checked exactly. At degrees
one, two and three one can also form the physical matrices directly. For all
permutations of the individual tensor factors, ordinary input partial
transpose agrees with the reduced map. [Rational coordinates](../../code/scripts/qutrit_flag_blocks.py) · [Physical check](../../code/scripts/test_qutrit_flag_blocks.py)

In a highest-weight space with a seed component, take the first basis
vector along that component. The matched-label seed is then proportional to
$e=(e_1,e_1)$. Each certificate records the lower triangle of a
symmetric rational matrix $D$, including its diagonal. The verifier checks $De=0$, positive definiteness of
$D+ee^*$, of $2J-D$, and of $(J-D)^{\Gamma_{\rm in}}$. On the other
highest weights take $e=0$. Thus $D\succeq0$, $J+Q\succeq0$, and
$Q^{\Gamma_{\rm in}}\succeq0$ on the full physical spaces, and
$(J-Q)(\bar u\otimes I)=0$. Every positivity calculation has order at
most eight and uses fraction-free elimination.

## The polynomial calculation at $f=-1/1850$

Write $x,Y,z,w$ for four vectors and $X,y,Z,W$ for four covectors. The first
two labels describe the symmetric inputs and the last two the outputs.
Put $A=x\cdot X$, $B=Y\cdot y$, $C=x\cdot y$ and $D=Y\cdot X$. The kernel
of the trace-free tensors of bidegree $(a,b)$ is
$$
 H_{a,b}=\sum_{j=0}^{\min(a,b)}(-1)^j
 \frac{\binom aj\binom bj}{\binom{a+b+1}j}
 A^{a-j}B^{b-j}(CD)^j.
$$
Its mixed Laplacian vanishes. The leading term is the kernel of the
full symmetric tensors, and the other terms contain an input trace.
Orthogonal projection in the Fischer pairing therefore proves positivity
of $H_{a,b}$. Applying the two successive Pieri maps on each side and
summing with the multiplicity matrices gives three positive kernels.
Lean checks this assertion for arbitrary finite families of coefficient
functionals, with all 489 multiplicity forms of order at most eight.
[Harmonic projection](../../code/lean/NPTEnt/QutritChoi/TraceKernel.lean) ·
[Lifted forms](../../code/lean/NPTEnt/QutritChoi/Certificate.lean)

The rational verifier also expands the three sums in the physical pairings.
The sum of the two order forms is twice the product preparation. Exchanging
the two input species on each side gives the input partial transpose.
Contracting each row of the difference form 54 times gives zero. Applying
the normalized contraction on both sides of the preparation gives
$1540(5551I-1853F)/44400$. These identities are checked as polynomials
on the full physical space. Lean also proves the two seed equations for
the explicit physical difference form. In each of its 1,772 diagrams the
contraction pairs at most two exceptional output vectors. The other vector
slots contribute a factorial. The 56 batches each contain at most 32
diagrams. For the product preparation Lean proves the double contraction
with the same seed. Its unnormalized value is $1540(54!)^2$ times the
Werner kernel at $f=-1/1850$.
[Double contraction](../../code/lean/NPTEnt/QutritChoi/Preparation.lean)

For each of 33 possible output diagrams, the four auxiliary degrees
determine all the remaining exponents from the exponent of the first
diagonal input pairing. At the integer base $2^{2048}$, the sum of the
absolute coefficients is strictly smaller than the base. Equality of the
two integer evaluations therefore implies equality of the radial
polynomials. Lean checks all four flag entries of all three forms in
each of the 33 diagrams and identifies the positive sums on the full
physical space. Each comparison batch contains at most six highest weights.
Its 33 output diagrams are checked in groups of 16 and 17. [Physical Choi forms](../../code/lean/NPTEnt/QutritChoi/PhysicalForms.lean) ·
[Full seed equation](../../code/lean/NPTEnt/QutritChoi/DiagonalSeed.lean) ·
[Full polynomial verification](../../code/scripts/check_qutrit_pieri.py)

The symmetric-power representation has dimension 3,080. To apply the finite
matrix criterion, choose one finite family of rational point evaluations
that realizes the seed on both local inputs. Each local matrix is indexed
by a flag and a point in the support of the same weight function. In these
coordinates the local Choi matrices are positive,
the joint map factors on tensor products, and the same seed annihilates
$J-Q$ and prepares $1540(54!)^2\rho$. These are the hypotheses of the
tensor-power Choi criterion, so no finite number of copies of $\rho$ is
distillable.
[Finite seed](../../code/lean/NPTEnt/QutritChoi/FinitePreparation.lean) ·
[Matrix kernel equation](../../code/lean/NPTEnt/QutritChoi/MatrixSeed.lean) ·
[Prepared operator](../../code/lean/NPTEnt/QutritChoi/MatrixPreparation.lean)

Replacing the two systems by independent maximally mixed qutrits with
probability $1-t$ gives swap expectation $-t/1850+(1-t)/3$. Any
distillation from copies of this mixture would compose with the local
replacement on each copy to distill the endpoint. Taking the negative part
of the resulting interval gives $-1/1850\le f<0$, including all three
earlier rational examples in the table.
[Local mixing](../../code/lean/NPTEnt/QutritChoi/Interval.lean) ·
[Interval theorem](../../code/lean/NPTEnt/QutritChoi.lean)

For $0\le f\le1$ the partial transpose has eigenvalue $f/3$ on the
maximally entangled line and $(3-f)/24$ on its orthogonal complement.
This gives the full proved interval $[-1/1850,1]$ for undistillability,
with the PPT boundary at $f=0$.
[Partial-transpose decomposition](../../code/lean/NPTEnt/QutritChoi/Interval.lean) ·
[Complete interval](../../code/lean/NPTEnt/QutritChoi.lean)

To check the Lean proof with limited memory, run the table families in succession.

```sh
sh scripts/build_qutrit_choi.sh
```

With python-flint and NumPy installed, the following commands check the certificates.

```sh
python3 -B scripts/check_qutrit_flags.py
python3 -B scripts/check_qutrit_flags.py data/certificates/qutrit_flags_44.json
python3 -B scripts/check_qutrit_flags.py data/certificates/qutrit_flags_2000.json
python3 -B scripts/check_qutrit_flags.py data/certificates/qutrit_flags_1850.json
python3 -B scripts/check_qutrit_pieri.py
```

With NumPy, SciPy and CVXPY installed as well, the degree-54 witness can be
regenerated at the prescribed rational swap. The search maximizes a common
positivity margin, rounds in the exact kernel subspace and verifies every
inequality before writing the certificate.

```sh
python3 -B scripts/search_qutrit_flags.py 54 2 --weights 1/10000 2693/2700 \
  --certify-swap=-1/1850 --output regenerated-qutrit.json
```
