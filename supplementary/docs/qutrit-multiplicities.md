# Qutrit preparations with equivalent irreducible summands

Two copies of a symmetric power give explicit NPT Werner states at degrees 44
and 54. The stronger certificate gives normalized swap expectation `-1/5000`.
[Qutrit states and rational Choi certificates](qutrit-flag-certificate.md)

## An obstruction with two equivalent adjoint summands

Let \(V=\mathbb C^3\) and \(R=V\otimes V\). Give Alice's input the representation
\(\bar R\) and her output the defining representation \(V\). Suppose her
channel is covariant. For the canonical seed \(u=\sum_{a=1}^9|a,a\rangle/3\)
and a covariant completely positive map on Bob's side, normalize the output
\(\rho\) to have trace one. If the joint map admits the four Choi certificate
conditions, then
\[
                    \operatorname{Tr}(F\rho) > 1/10000 .
\]
Here \(F\) interchanges the two qutrits. The rational certificates in fact
give the lower bound \(293842/10^8\), rounded down. They exclude a negative
partial transpose for any output obtained from such an Alice channel with
an arbitrary completely positive Bob map and arbitrary pure seed. Absorbing
the seed into Bob's map, filtering Bob's output along a negative test
vector, and averaging Bob's map would otherwise produce a certified
covariant output with negative swap expectation. These operations and their
action on the auxiliary matrix are described in the
[symmetric-power argument](symmetric-power-certificates.md#allowing-an-arbitrary-channel-on-bobs-side).

## The multiplicity parameters

Alice's Choi representation is \(V^{\otimes3}\). Its completely symmetric
and antisymmetric subspaces have dimensions ten and one. The orthogonal
complement consists of two copies of the adjoint representation, of dimension
eight each. Write \(P_{10},P_1\) for the first two projections. Write \(U,W\)
for the adjoint projections on which the first two factors have positive and
negative exchange parity. With \(S_{23}\) the transposition of the last two
factors, put \(X=U S_{23} W\). Then \(XX^*=3U/4\).

The trace-preserving Choi matrices have the form
\[
 A=\tfrac35(1-x)P_{10}+3(1-y)P_1
   +\tfrac34 x U+\tfrac38 y W+\tfrac58 z(X+X^*).
\]
An input phase on one of the two exchange-parity subspaces makes the
off-diagonal coefficient real and nonnegative. Its conjugate on Bob's
input preserves the seed. Positivity gives \(0\le x,y\le1\) and
\(25z^2\le24xy\). In particular \((x,y,z)\in[0,1]^3\).
After this choice of phase, averaging with complex conjugation allows real
Bob and auxiliary matrices. Bob's Choi matrix \(B\) is positive and has
trace nine. Its partial trace need not be scalar since \(R\) is reducible.

## A rational lower bound on each box

Write \(B_0=B,\ B_1=xB,\ B_2=yB,\ B_3=zB\). On a closed box with endpoints
\(l_h,u_h\) for the three scalar parameters, every such quadruple satisfies
\[
 B_0\succeq0,\qquad
 l_hB_0\preceq B_h\preceq u_hB_0\ (1\le h\le3),\qquad
 \begin{pmatrix} B_1&B_3\\ B_3&B_2\end{pmatrix}\succeq0 .
\]
The joint Choi matrix \(J=A\otimes B\), with the tensor factors reordered,
is linear in these four matrices. Allowing all quadruples subject to the
displayed inequalities gives a convex relaxation. A lower bound for this
relaxation holds for every product channel in the box.

After transposing Bob's two input factors, permutation operators on six
tensor factors span the joint commutant by Schur–Weyl duality. Averaging a
permutation and its inverse gives the real symmetric part. The highest-weight
spaces have orders \(1,1,3,8,2,13,12,11\), with 282 independent symmetric
entries. In the last two spaces the first coordinate lies on the prescribed
seed. The verifier computes the action of input partial transpose on all
permutation operators in rational coordinates. It pairs positive Gram
matrices with \(J+Q\), the restriction of \(J-Q\) to the seed complement,
\(Q^{\Gamma_{\rm in}}\), and the local box inequalities. Real multipliers
enforce the seed columns and the trace normalization.

The rational rounding error is bounded in the same coordinates. Every
highest-weight column used for an entry of \(Q\) has norm less than two.
Since \(-J\preceq Q\preceq J\) and \(\operatorname{Tr}J=81\), each entry
has absolute value at most 324. Five independent physical entries of \(B\)
give a bound of 36 for each of its permutation coefficients. Multiplication
by \(x,y,z\) preserves that bound. Subtracting the sum of these bounds times
the absolute residual coefficients gives the certified lower bound on each
of thirteen closed boxes. The verifier checks that the boxes cover the
closed cube. [Rational certificates](../../data/certificates/qutrit_multiplicity_duals.json)
· [Exact verifier](../../code/scripts/check_qutrit_multiplicity.py)

With NumPy and python-flint installed, run the following command.

```sh
python3 -B scripts/check_qutrit_multiplicity.py
```

## Repeated irreducible inputs

Consider the auxiliary space
\[
             R=\mathrm{Sym}^p(V)\otimes\mathbb C^m ,
\]
with trivial action on the second factor. Its local Choi representation
has two isotypic components. Trace preservation makes the two rescaled
positive operators on the multiplicity space sum to the identity. They
have a common eigenbasis. Let \(x_s\) be the first eigenvalue on copy
\(s\), so the second is \(1-x_s\).

At fixed \((x_s)\), Bob's coefficients and the auxiliary Choi form satisfy
a semidefinite program. The seed is supported on the matched labels
\((s,s)\). The program allows a matrix between every two matched labels
\((s,s)\) and \((t,t)\). For \(s\ne t\) each such block is an arbitrary real
matrix and the reverse block is its transpose. Input partial transpose
also interchanges the two flag labels. This retains the coherences that
would disappear on measuring the seed's multiplicity index.

The search included \(m=2,3,4\). For three copies of the degree-16
representation, the weights \((0,0.93,0.99)\) gave a computed swap
expectation of approximately \(0.006885\). At degree 24 the weights
\((0,0.95,0.9933333333333333)\) gave approximately \(0.002639\).
At degree 28, weights $(0,1-1.2/28,1-0.16/28)$ gave approximately
$0.001641$. These floating-point results at the stated weights have
reduced solver accuracy. Splitting the input by its auxiliary trace degree
allows higher powers, where two labels already suffice. At degrees 44 and
54 the negative swap expectations have rational certificates.
[Symmetric-power search](../../code/scripts/search_qutrit_flags.py)

For a fixed Alice channel, one can impose the kernel equation before
solving the inequalities. Let $J_0$ be the joint Choi matrix for a
full-rank Bob channel. Every allowed $J$ is supported on
$\operatorname{ran} J_0$. In each highest-weight space choose an isometry
$V$ onto the part of this range orthogonal to the prescribed seed.
Then $0\preceq J-Q\preceq 2J$ and the kernel equation are equivalent to
$J-Q=VSV^*$, $S\succeq0$, and $2J-VSV^*\succeq0$.
Input partial transpose is evaluated on the full space. The program
reports the largest violation of the original three inequalities, the
kernel equation and the local constraints. [Support reduction](../../code/scripts/qutrit_choi_faces.py)

A second family permits noncommuting multiplicity operators. Take
\(R=\mathfrak{sl}_3(\mathbb C)\otimes\mathbb C^2\), with the adjoint
action on the first factor. The local Choi representation contains two
copies of each irreducible representation of dimensions \(3,6,15\).
After rescaling by these dimensions, Alice's three positive multiplicity
operators sum to the identity. Compressing the three coordinate
projections of \(\mathbb R^3\) to a common plane gives three effects which
typically fail to commute. Mixing them with \((3,6,15)I/24\) moves the
channel into the interior. The calculation retains all four joint
multiplicity labels; the eight highest-weight spaces before adjoining
these labels have orders \(1,1,3,6,2,9,7,6\).

For the plane perpendicular to \((1,1,1)\) and a half-and-half mixture,
the numerical program after support reduction gave about \(0.13050415\)
with maximum constraint violation below \(5\times10^{-11}\). The depolarizing endpoint returns
\(1/3\) to within \(10^{-7}\). The exact lower bound in the first section
applies to the separate input \(V\otimes V\). Existence of an example
with a repeated adjoint input remains open.
[Adjoint search](../../code/scripts/search_qutrit_adjoint.py)

To reproduce the two calculations, install NumPy, SciPy, CVXPY, and
python-flint, then run

```sh
python3 -B scripts/search_qutrit_flags.py 16 3 --weights 0 .93 .99
python3 -B scripts/search_qutrit_adjoint.py --mix .5
```
