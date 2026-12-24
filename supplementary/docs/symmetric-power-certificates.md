# Symmetric-power certificates in local dimensions four and five

Let $F(x\otimes y)=y\otimes x$. Two Werner states with rational Choi certificates are
$$
 \rho_4=\frac{399I-100F}{5984},\qquad
 \rho_5=\frac{1547I-311F}{37120}.
$$
Their swap expectations are $-1/1496$ and $-1/928$. On the line spanned by
$\sum_i e_i\otimes e_i$, their partial transposes have eigenvalues $-1/5984$
and $-1/4640$. The construction uses an auxiliary symmetric power on each
side. Its degree can grow while the dimension of the physical state stays fixed.
In local dimension two every negative test vector for the partial transpose
has Schmidt rank at most two and already witnesses one-copy distillability.
Thus three is the only smaller local dimension that can support an NPT state
undistillable at every copy number. Two equivalent auxiliary summands yield
such a qutrit state. [Repeated symmetric-power certificate](qutrit-flag-certificate.md)

## The local channels

Put $V=\mathbb C^d$, $H=\operatorname{Sym}^p V$, and $r=\dim H$.
Use the unnormalized input-first Choi convention. On Alice's Choi space
$H\otimes V$, let $P_s$ be the orthogonal projection onto
$\operatorname{Sym}^{p+1}V$. On Bob's Choi space $\bar H\otimes V$, let
$P_c$ be the orthogonal projection onto the image of the adjoint of contraction
$\bar H\otimes V\to\overline{\operatorname{Sym}^{p-1}V}$. The two ranks are
$s=\binom{d+p}{p+1}$ and $c=\binom{d+p-2}{p-1}$. Define
$$
 J_L=r\left(x\frac{I-P_s}{dr-s}+(1-x)\frac{P_s}{s}\right),\qquad
 J_M=r\left(y\frac{P_c}{c}+(1-y)\frac{I-P_c}{dr-c}\right).
$$
These matrices are positive. Their output partial traces are the identity by
unitary covariance and the choice of trace $r$. The seed is the unit vector
$u=r^{-1/2}\sum_A |A,A\rangle$, with $A$ running through the orthonormal
occupation basis of $H$. Thus $C=L\otimes M$ prepares a normalized state
$C(uu^*)$ on $V\otimes V$. It is invariant under $U\otimes U$.

| Physical dimension $d$ | Degree $p$ | $r$ | $x$ | $y$ | Coefficients |
|---:|---:|---:|---:|---:|---|
| 4 | 7 | 120 | $73/74$ | $384433/531760$ | [Four-dimensional certificate](../../data/certificates/symmetric_four.json) |
| 5 | 2 | 15 | $80/87$ | $25/64$ | [Five-dimensional certificate](../../data/certificates/symmetric_five.json) |

The exchange expectation provides a scalar objective for the search. In the
order of the two summands in $J_L$ and $J_M$ it is
$$
 \operatorname{Tr}(F C(uu^*))=
 (x,1-x)\begin{pmatrix}-1/p&1/(d-1)\\1&1/(d+p)\end{pmatrix}
 \binom{y}{1-y}.
$$
The entry $1$ comes from symmetrizing one more particle on Alice's side and
contracting one on Bob's. The two output particles are then symmetric. Mixing
either local pair of projections in proportion to their ranks gives the
depolarizing channel and swap expectation $1/d$. These two identities determine
the remaining three entries. The verifier also evaluates the output directly.

## The search in dimensions three and four

At fixed $x$, minimize the swap expectation over the remaining channel
weight $y$ and the coefficients of $Q$. The objective is affine in $y$,
and the constraints below are linear matrix inequalities and linear
equalities. One can therefore scan $x$ on an interval and refine it near a
negative value. After choosing rational $x,y$ strictly inside the feasible
region relative to the kernel equations, one solves those equations over
the rationals and rounds only the free coordinates of $Q$.

In dimension four the numerical values of $\operatorname{Tr}(F\rho)$ at
degrees $5,6,7,8$ were approximately $0.004654$, $0.000946$, $-0.001235$
and $-0.001929$. This led to the rational degree-seven example above.
In dimension three, degrees $3,7,12,20,28$ gave $0.072506$, $0.029589$,
$0.015646$, $0.008235$ and $0.005433$. These are values at sampled and
locally refined channel weights. They give neither a global optimum nor
an exclusion of a qutrit example. Searches with mixed symmetry
representations of $SU(3)$, with rotation symmetry, and with independent
charge-preserving local maps also produced no verified negative value in
dimension three.

The numerical search requires NumPy, SciPy and CVXPY with Clarabel. The
following commands locate a negative swap expectation, construct a new
rational certificate at the displayed weights, and search the corresponding
qutrit family. The certificate is written after the exact checks succeed.

```sh
python3 -B scripts/search_symmetric_power.py 4 7 --at 0.986486486486
python3 -B scripts/search_symmetric_power.py 4 7 --certify 73/74 384433/531760 regenerated-four.json
python3 -B scripts/search_symmetric_power.py 3 7
```

### An obstruction in dimension three

For $d=3$ and $1\le p\le5$, **no choice of the two channel weights**
in this family admits a Choi certificate for an NPT output. The auxiliary
matrix $Q$ may be arbitrary. This strengthens the numerical search at
these degrees.

Suppose an NPT output admitted a certificate. Depolarizing part of Bob's
output preserves the certificate conditions, keeps $x$ fixed, and varies
the swap expectation continuously up to $1/3$. Hence a certificate would
exist at zero swap expectation. Write
$$
 x=(p+t)/(p+1),\quad
 h=1-x-x/p,\quad b=x/2+(1-x)/(p+3),\quad y=b/(b-h).
$$
The NPT inequality forces $0<t\le1$. The Werner state at the crossing is
$\rho=(I-F/3)/8$. For $D=b-h>0$ the four mixing weights multiplied by $D$
are $xb,-xh,(1-x)b,-(1-x)h$. Each is a quadratic polynomial in $t$.

Let $u_0=\sum_A|A,A\rangle$ in the orthonormal occupation basis, so
$C(u_0u_0^*)=r\rho$. Write $E_{ab}=ab^*$. Every admissible Choi certificate
gives, for every real auxiliary vector $z$,
$$
 \begin{pmatrix}
 C(E_{u_0u_0})& C(E_{zu_0})\\
 C(E_{u_0z}) & C(E_{zz})
 \end{pmatrix}\succeq0 .
$$
Indeed, the kernel condition gives agreement of the auxiliary map and $C$
on both cross terms. Complete copositivity gives the reversed Gram block,
and complete positivity of the difference supplies the lower diagonal
correction. Test this matrix on $(w,-v)$. With $w,v,z$ fixed, its
expectation multiplied by $D$ is a rational quadratic $g(t)$.
For a product output ket the lower quadratic form in $z$ is diagonal in
occupations. Its minimizer at a rational midpoint is rational in the
unnormalized basis. At degree five one also takes
$v=|01\rangle-q|10\rangle$ with rational $q$. Weight conservation then
reduces the minimization to a rational linear system of order at most $r$.

On an interval $[a,b']$ put $c=(a+b')/2$. Strict negativity of
$g(a)$, $g(b')$, and $2g(c)-(g(a)+g(b'))/2$ proves $g<0$ on the entire
interval by the degree-two Bernstein expansion. For $p=1,2,3,4,5$ respectively,
the exact verifier covers $[0,1]$ with $1,2,4,9,6$ such intervals. Thus the
necessary block inequality fails throughout.

```sh
python3 -B scripts/check_qutrit_symmetric_obstruction.py
```

### A separating inequality for higher degrees

For every degree $6\le p\le32$ the full Choi conditions are infeasible at
the qutrit PPT boundary for every $x$ in the interval above. A single
separating inequality works for the entire interval at each of these
degrees. Combined with the elementary obstruction, this rules out all
degrees from one through thirty-two in this family.

To see what such an inequality proves, first average a putative $Q$ over
the unitary symmetry and over complex conjugation. All the conditions on $Q$
are convex and invariant under these operations. Multiply $J$ and $Q$ by
the positive denominator $D=b-h$. In each highest-weight space choose
orthogonal rational columns, rescaled to squared norms less than two. In
the two singlet sectors choose the first column on the known kernel line.

Pair each of $J+Q$, $J-Q$ on the kernel complement, and
$Q^{\Gamma_{\rm in}}$ with a positive semidefinite rational Gram matrix.
Add real multiples of the kernel equations. Feasibility would give
$$
 0\le P(t)+\sum_\ell e_\ell q_\ell ,
$$
where the $q_\ell$ list the lower triangular entries of the scaled
restrictions of $Q$. The local weights are quadratic after clearing $D$,
so $P$ is quadratic. The verifier identifies the residual coefficients
$e_\ell$ by evaluating the two sides on every invariant permutation table.
These tables span the invariant operators by Schur–Weyl duality after
transposing the conjugate input and compressing to the symmetric powers.

The norms of the two input-first local Choi matrices are at most $1$ and
$3$, and $D\le3/2$. Each diagonal entry of a rescaled restriction of $J$
is thus at most $9$. From $-J\preceq Q\preceq J$, testing the sum and the
difference of two coordinate vectors gives $|q_\ell|\le9$, including the
off-diagonal entries. The three Bernstein coefficients of
$P+9\sum_\ell |e_\ell|$ on $[0,1]$ are strictly negative. This contradicts
the displayed inequality. All matrix products and sign tests in this
verification use integers and fractions.
[Separating inequalities](../../data/certificates/qutrit_symmetric_duals.json) ·
[Exact verifier](../../code/scripts/check_qutrit_symmetric_duals.py)

```sh
python3 -B scripts/check_qutrit_symmetric_duals.py
```

To search for a separating inequality, use the independent entries of $Q$
on the highest-weight spaces as coordinates. The permutation restrictions
give the matrix of input partial transpose in these coordinates by rational
linear algebra. A semidefinite program then maximizes the common separation
from zero at the three Bernstein coefficients. Rounding its positive
multipliers as Gram factors gives a candidate for exact verification. The
search uses python-flint in addition to the numerical dependencies above.

```sh
python3 -B scripts/search_qutrit_symmetric_dual.py 6 regenerated-dual.json
python3 -B scripts/check_qutrit_symmetric_duals.py --data regenerated-dual.json
```

### Allowing an arbitrary channel on Bob's side

The exclusion at each verified degree needs covariance only on Alice's
side. Bob may use any finite auxiliary and output spaces, any completely
positive map, and any joint pure seed. To see this, write the seed as
$v=(I\otimes S)u$, where $u=r^{-1/2}\sum_A|A,A\rangle$ is the canonical
seed. Replace Bob's map $M$ by $X\mapsto M(SXS^*)$. This leaves the
output unchanged. On input-first Choi matrices the substitution is the
congruence $J\mapsto B^*JB$ with $B=I\otimes\bar S\otimes I_{\rm out}$.
Apply the same congruence to $Q$. The two order inequalities are preserved,
and input partial transpose gives a congruence with the conjugate input
matrix. The kernel equation follows from
$B(\bar u\otimes I_{\rm out})=\bar v\otimes I_{\rm out}$.

It now suffices to work with the canonical seed. If the output is NPT, write
a negative test vector for its partial transpose as
$(I\otimes K^*)\sum_{i=1}^3 |ii\rangle$. Filtering Bob's output by
$\bar K$ gives two qutrits with strictly negative swap expectation, since
$F^{\Gamma}=uu^*$ for $u=\sum_i|ii\rangle$. Output filtering carries
all four Choi conditions to the filtered maps.

Write $R=\operatorname{Sym}^p$ for the auxiliary representation, so
Alice's input transforms by $\bar R$ and Bob's by $R$. For each unitary $U$
replace Bob's filtered map $M$ by
$$
 M_U(X)=U M(R(U)^* X R(U))U^* .
$$
The seed is invariant under $\bar R(U)\otimes R(U)$. By Alice's covariance,
the resulting state is the conjugate of the filtered state by $U\otimes U$.
The same changes of input and output bases transport the certificate.
Average $M_U$ and the transported certificates over $U$. As Alice's map
is fixed, the averaged joint map is still a product map. Its swap expectation
is negative and its certificate satisfies the four convex conditions.
Irreducibility makes the output partial trace of Bob's averaged Choi
matrix a positive scalar times the identity. After division by that scalar,
the matrix has precisely the two summands in $J_M$. This contradicts the
exclusion for the two-parameter family.

The same argument excludes sufficiently small perturbations of Alice's
covariant channels, at each fixed verified degree. Normalize the Choi
traces of the two local maps to $r$. After absorbing the seed and filtering
Bob, both maps have fixed finite input and output dimensions. The normalized
positive Choi matrices form compact sets. The inequalities $-J\preceq Q\preceq J$
bound $Q$ uniformly, and all four certificate conditions are closed. If
there were examples arbitrarily close to the covariant family on Alice's
side, a convergent subsequence would therefore give a covariant Alice map
and a certified output of nonpositive swap expectation. Twirling Bob would
preserve this expectation. At the limit Alice is trace preserving and Bob's
Choi trace is $r$, so the output has trace one. A negative expectation can
be brought to zero by depolarizing Bob. The separating inequalities exclude
zero itself, including the endpoint $t=0$. This proves the existence of an
open neighborhood of the covariant family with the same exclusion. Its size
may depend on $p$.

## The auxiliary matrix

Group $2p+2$ slots into blocks of lengths $(p,p,1,1)$. For a permutation
$\pi$ let $N_{ij}(\pi)$ count how many slots in block $i$ read from block $j$,
with $U_\pi|w\rangle=|w_{\pi(1)},\ldots,w_{\pi(2p+2)}\rangle$.
Each table entry $m_N$ supplies the coefficient of both $N$ and $N^T$.
All other coefficients are zero. With the denominator $D$ in the file, put
$$
 K=D^{-1}\sum_{\pi\in S_{2p+2}} m_{N(\pi)} U_\pi.
$$
Compress $K$ to the two symmetric input powers and transpose the second input
in the occupation basis to obtain $Q$. Write $J$ for the Choi matrix of $C$,
with the two inputs first. The exact checks give
$$
 J+Q\succ0,\qquad Q^{\Gamma_{\rm in}}\succ0,\qquad
 (J-Q)(u\otimes I)=0,\qquad J-Q+ r\, uu^*\otimes I\succ0.
$$
Consequently $J-Q\succeq0$. The last positive perturbation acts only on the
known kernel. Here $\Gamma_{\rm in}$ transposes both auxiliary inputs, whereas
the NPT test transposes one physical output.

## Why the small matrices suffice

All three Hermitian forms commute with $U(d)$ on
$H\otimes\bar H\otimes V\otimes V$, after exchanging the two auxiliary
factors in the case of $Q^{\Gamma_{\rm in}}$. Suppose such a form has a
negative eigenvalue. Its eigenspace is invariant, so it contains a weight
vector of lexicographically largest weight. Permuting the modes shows this
weight is decreasing. Every simple raising operator annihilates the vector,
since its image would have larger weight in the same eigenspace. Thus strict
positivity on the common kernels of the raising operators proves strict
positivity on the whole space. The same argument applies to the orthogonal
complement of the kernel of an intertwiner. In particular, to check that
$(J-Q)(u\otimes I)$ vanishes, it suffices to test the highest vectors of
$\operatorname{Sym}^2V$ and $\bigwedge^2V$.

There is a further saving when computing a restriction. Let $T$ have as
columns an integral basis of a highest-weight space, and let $G$ be the
diagonal Gram matrix of the occupation basis. If $M$ is the matrix of an
invariant Hermitian form in that basis, then $G^{-1}MT=TA$ for a small
matrix $A$. Choose free coordinates $I$ for which $T_I$ is invertible.
Then
$$
 A=T_I^{-1}(G^{-1}MT)_I,\qquad T^*MT=(T^*GT)A.
$$
Only the rows indexed by $I$ need to be evaluated. In dimension four the
full Choi matrix has order $230400$. Its 29 nonzero highest-weight spaces
have dimensions at most four. In dimension five there are nine such spaces,
also of dimension at most four.

The verifier uses the unnormalized occupation vector $f_A$, the sum of the
distinct words with multiset $A$. Its squared norm is
$N_A=p!/\prod_j A_j!$, where $A_j$ is the multiplicity of $j$. The metric
on an input pair $(A,B)$ is $N_AN_B$. A simple raising operator moving an
index $j+1$ to $j$ sends $f_A$ to $(A_j+1)f_{A-e_{j+1}+e_j}$ when
$A_{j+1}>0$. On the conjugate input it acts by the negative transpose in
the orthonormal basis. These formulas give the integer equations for $T$.
For each mode with block multiplicities $a_i$ in the row and $b_j$ in the
column, the number of bijections with table $n_{ij}$ is
$\prod_i a_i!\prod_j b_j!/\prod_{ij} n_{ij}!$. Multiplying across modes
gives the entries of $Q$. Fraction-free elimination verifies the positive
leading principal minors of every restricted form.

## Distillability and verification

Faisal's tensor-power argument gives the uniform conditional Bell-overlap
bound $(1+\sqrt2)/4$ for every finite product-Kraus separable operation from
any number of copies to two qubits. A distillable output would violate this
bound after finitely many rounds of two-qubit recurrence. The resulting
states are therefore undistillable at every finite copy number, and have
zero distillable entanglement under finite-round, finite-outcome LOCC.
[Tensor-power criterion](https://arxiv.org/abs/2611.34921v1)
[Recurrence implication](../../code/lean/NPTEnt/Main.lean)

For every $n\ge4$, the isometric embedding of the four-dimensional state
in the first four coordinates is NPT and undistillable from every finite
number of copies. Local compression recovers the original state, and every
operation on the embedded copies composes with the isometry on each copy.
[Lean theorem for all dimensions at least four](../../code/lean/NPTEnt/FourChoi/Dimensions.lean)

Applying the $U\otimes U$ twirl preserves its swap expectation $-1/1496$. The twirl
on this single input is a finite convex combination of points of its compact
unitary orbit. Thus it can be applied with shared randomness. In the
convention $I+\alpha F$ the resulting parameter is
$\alpha_n=-(1496+n)/(1496n+1)$. Mixing with the maximally mixed state gives
all $\alpha_n\le\alpha<-1/n$ while preserving undistillability.

The rational certificate checks use only the Python standard library.

```sh
python3 -B scripts/check_symmetric_power.py data/certificates/symmetric_four.json
python3 -B scripts/check_symmetric_power.py data/certificates/symmetric_five.json
```

A second verifier tests each full weight space up to permutations of the
modes. It uses 114 weight representatives in dimension four, of order at
most 1304, and 14 in dimension five. It checks every row of the two
inequivalent singlet equations. For positivity it proposes a Cholesky
factor, rounds it to dyadic rationals, and proves strict diagonal dominance
of the residual after allowing for rounding errors. All acceptance tests
use integers. This verification requires NumPy and is independent of the
highest-weight reduction.

```sh
python3 -B scripts/check_symmetric_weight_blocks.py data/certificates/symmetric_four.json
python3 -B scripts/check_symmetric_weight_blocks.py data/certificates/symmetric_five.json
```

### The full four-dimensional proof

In dimension four the physical Choi matrix acts on a space of dimension
$120^2\cdot 4^2=230400$. Its three order inequalities can be proved in the
polynomial ring of the coherent coordinates. A pairing monomial records
how the input and output indices are contracted. Extracting its occupation
coefficients recovers the physical matrix.

Group the terms according to the number $k$ of contracted auxiliary slots.
For $0\leq k\leq7$ the surviving tensor features have Gram matrices of
orders $72,72,57,43,31,21,13,7$, respectively. The Fischer inner product
makes multiplication by a scalar product adjoint to the corresponding
mixed Laplacian. Thus a harmonic polynomial which agrees with the raw
Gram form modulo traces is its projection on the trace-free subspace.
Projecting on both sides and restoring the contracted scalar products
preserves positivity. The eight forms obtained in this way sum to the
prescribed Choi polynomial. This argument applies to each of $J+Q$,
$J-Q$, and $Q^{\Gamma_{\rm in}}$.
[Gram forms](../../code/lean/NPTEnt/FourChoi/Gram.lean) ·
[Harmonic projection](../../code/lean/NPTEnt/FourChoi/Fischer.lean) ·
[Sum of the trace layers](../../code/lean/NPTEnt/FourChoi/GlobalPositive.lean)

The seed equation has a shorter verification. The seventh power of the
input scalar product expands in the diagonal occupation basis. Pairing
against this power is therefore proportional to multiplying the physical
matrix by $\bar u\otimes I$. Seven applications of the adjoint Laplacian
annihilate $J-Q$. Lean proves the four Choi conditions and finite-copy
undistillability of $(399I-100F)/5984$. Its partial transpose has eigenvalue
$-1/5984$ on the maximally entangled line.
The 228 integer coefficient entries can also be reproduced directly from
the rational occupation witness in `symmetric_four.json`.
[Input contraction](../../code/lean/NPTEnt/FourChoi/SeedKernel.lean) ·
[Full theorem](../../code/lean/NPTEnt/FourChoi.lean) ·
[Coefficient comparison](../../code/scripts/check_four_choi_source.py)

In dimension five, Lean proves the density and NPT properties, local complete
positivity, preparation, and positivity of the 27 tabulated highest-weight
forms. It now also proves the full complex physical seed-kernel equation
for the sparse auxiliary, mode-permutation transport to sorted weights,
and positivity of 30 stored full-weight forms of order at most 13.
The four larger representatives have exact integer witnesses but are not
Lean-checked. Identification of the stored forms with the full Choi matrices,
removal of the kernel lift, and global positivity remain open. There is no
unconditional five-dimensional all-copy Lean theorem.
[Physical kernel](../../code/lean/NPTEnt/SymmetricCertificate/FiveBridge.lean) ·
[Mode transport](../../code/lean/NPTEnt/SymmetricWeight/FiveOrbit.lean) ·
[Stored-block checks](../../code/lean/NPTEnt/SymmetricWeight/README.md) ·
[Verification scope](low-dimensional-certificates.md)

For the four-dimensional state, a three-dimensional NPT output would require
more than 249 copies. [Proof of the compression bound](dimension-compression.md)
