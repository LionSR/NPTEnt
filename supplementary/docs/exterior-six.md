# An exterior-power certificate in local dimension six

Let $V=\mathbb C^6$, let $F(x\otimes y)=y\otimes x$, and put
$$
\rho=\frac{29I-5F}{1014}.
$$
The symmetric and alternating subspaces have eigenvalues $24/1014$ and
$34/1014$, respectively. The trace is one. On the vector
$v=\sum_{i=0}^5 e_i\otimes e_i$, the partial transpose has eigenvalue
$-1/1014$, since $F^{\Gamma_B}=|v\rangle\langle v|$.

## The local preparation

The auxiliary single-party space is $H=\bigwedge^3 V$, of dimension $20$.
In the ordered exterior basis write $e_S$ for the vector of a three-element
set $S\subset\{0,\dots,5\}$. Let
$$
 u=\sum_{|S|=3}\varepsilon(S,S^c)e_S\otimes e_{S^c},
 \qquad E(e_S\otimes e_i)=e_S\wedge e_i .
$$
Here $\varepsilon(S,S^c)$ is the sign of the concatenation of the two
increasing triples. Since $EE^*=4I_{\wedge^4 V}$, the operator $P=E^*E/4$
is an orthogonal projection. Use the same completely positive map
$L:\mathcal L(H)\to\mathcal L(V)$ on each side, with unnormalized,
input-first Choi matrix $I+5P$. Write $C=L\otimes L$ and $J=J_C$. In all four-leg matrices the inputs precede the outputs.

There is a simple way to choose the coefficient $5$. After the Hodge
identification of the input, $(4/3)P$ is the Choi matrix of the channel
which retains one of three fermions. Indeed, a Kraus family for retaining
one particle is given by contraction against the ordered two-particle
basis, divided by $\sqrt3$. Taking complements turns its Choi entries
into the signed entries of $4P/3$. Applied on both halves of the
normalized six-particle determinant, these channels produce the uniformly
mixed two-particle alternating state $(I-F)/30$. Each one-particle
marginal is $I/6$. Thus mixing each channel with the completely
depolarizing channel, retaining the fermionic channel with probability
$t$, gives
$$
 \rho_t=(1-t^2)\frac{I}{36}+t^2\frac{I-F}{30},
 \qquad \operatorname{Tr}(F\rho_t)=\frac{1-7t^2}{6}.
$$
At $t=5/13$ the local Choi matrix is proportional to $I+5P$.
In the unnormalized convention above the exact preparation identity is
$C(|u\rangle\langle u|)=\tfrac{15}{8}(29I-5F)$.
It can also be checked directly in the exterior basis.

## The finite witness

Group eight slots into ordered blocks of lengths $3,3,1,1$. For
$\pi\in S_8$, let $N_{ab}(\pi)$ count the slots in block $a$ that
read from block $b$ under $U_\pi|x\rangle
=|x_{\pi(1)},\ldots,x_{\pi(8)}\rangle$. Read a matrix $N$ in row-major
order and use the lexicographically smaller of $N,N^T$ as its key.
The 33 nonzero integer coefficients $m_N$ are listed in the
[coefficient table](../../data/certificates/exterior_six.json).

Let $B:H\otimes H\otimes V\otimes V\to V^{\otimes8}$ send each
occupation basis vector to the word with both triples written in increasing
order. The certificate is
$$
 Q=\frac1{12288} B^*
       \left(\sum_{\pi\in S_8}\operatorname{sgn}(\pi)m_{N(\pi)} U_\pi\right)B .
$$
The signed sum alternates in both triples on each side. The definition
uses ordered words, so no factorial normalization is needed. It is real
symmetric. In this basis the four identities and inequalities are
$$
 J+Q\succeq0,\qquad J-Q\succeq0,\qquad
 Q^{\Gamma_{\mathrm{in}}}\succeq0,\qquad
 (J-Q)(u\otimes I_{V\otimes V})=0 .
$$

For completeness, the blocks can be checked without decomposing tensor
products into irreducible representations. For a coordinate $(S,T,i,j)$,
let $w=1_S+1_T+e_i+e_j$. Both $J\pm Q$ preserve $w$. After input
transposition the weight is $-1_S-1_T+e_i+e_j$. A permutation of the six
modes acts on each exterior basis vector by the sign of the reordering.
Thus sorting a weight identifies its whole matrix block with a
representative by a signed permutation. In either convention the 14,400
coordinates form 816 blocks with eleven representative weights. The largest
block has order 172.

The integer verifier constructs the auxiliary matrix from the permutations
of the eight slots, transposes its two inputs entrywise, and checks the
signed identification on every sparse column. For $J-Q$ it first checks
all 36 singlet columns. Adding $|u\rangle\langle u|\otimes I$ then
makes this matrix positive definite, and leaves its restriction to the
orthogonal complement of these columns unchanged. Fraction-free elimination
gives strictly positive leading principal minors for all three lists of
representatives. The same program checks the preparation identity directly.
Run `python3 -B scripts/check_exterior_six.py`.
[Exact verifier](../../code/scripts/check_exterior_six.py)

## Consequences of the certificate conditions

The four conditions are the hypotheses of Faisal's tensor-power
criterion. The following consequences require all four conditions for the same
auxiliary; the Lean endpoint below remains conditional on global positivity. They give the upper bound $(1+\sqrt2)/4$ on the conditional
Bell overlap of every two-qubit output of a finite separable operation on
any number of copies. Finite two-qubit recurrence amplification therefore
excludes distillation at every finite copy number. The uniform bound also
gives zero distillable entanglement under finite-round, finite-outcome LOCC.
[Original criterion](https://arxiv.org/abs/2611.34921)
[Generic Lean criterion and recurrence application](../../code/lean/NPTEnt/Main.lean)

For $D\ge6$, embed $V$ isometrically in $\mathbb C^D$ on both sides
and take the $U\otimes U$ twirl. This preserves the swap expectation
$-1/169$. In finite dimension the Haar average belongs to the convex hull
of the compact unitary orbit, so a finite shared-randomness mixture suffices.
The resulting Werner parameter in the convention $I+\alpha F$ is
$$
 \alpha_D=-\frac{D+169}{169D+1}.
$$
In particular $\alpha_7=-11/74$. Local depolarization gives the entire
interval $\alpha_D\le\alpha<-1/D$. These operations preserve the
all-copy obstruction by composition.

Lean verifies the state, its negative partial transpose, and its local preparation.
It also constructs a rational auxiliary from the sparse integer data and projects
the difference off the signed singlet columns. This proves the complete seed-kernel
equation and weight support for the projected auxiliary. The three global positive
forms for this Lean auxiliary have not yet been verified in Lean; the integer
verifier above checks the original witness.
[Exact seed-kernel equation](../../code/lean/NPTEnt/ExteriorSix/SeedKernel.lean)
[Lean state](../../code/lean/NPTEnt/ExteriorSix/State.lean)
[Lean preparation](../../code/lean/NPTEnt/ExteriorSix/Preparation.lean)

The conditional Lean endpoint
[rho_undistillable_of_projected_positive](../../code/lean/NPTEnt/ExteriorSixEndpoint.lean)
uses the proved kernel equation for the projected auxiliary and retains precisely
the three global positivity hypotheses. Equality of the raw and projected
auxiliaries follows if the raw kernel equation is supplied; the exact Python
check does not supply that Lean hypothesis.
