# Four-copy endpoint bounds for unrestricted singular frames

Write $P=|\Omega\rangle\langle\Omega|$, $\Omega=(|00\rangle+|11\rangle+|22\rangle)/\sqrt3$, and $Q(t)=(I-3tP)^{\otimes4}$. For a coefficient matrix $X$, let $q_t(X)=\langle\mathrm{vec}(X),Q(t)\mathrm{vec}(X)\rangle$, and abbreviate $q=q_{1/2}$. We use vectorization $ab^*\mapsto a\otimes\bar b$ and inner products conjugate-linear in the first slot.

**Theorem.** For every nonzero four-qutrit matrix $X$ of rank at most two,
$$
 s_2(X)/s_1(X)\le23/50\quad\Longrightarrow\quad q(X)>0.
$$
Every rank-two stationary point of the Rayleigh quotient with nonpositive value satisfies $s_2/s_1>11/20$. In particular this applies to a negative global minimum.

Here and below the singular planes can be different. The first three finite integer certificates establish the bounds $3/7$ and $10/21$. The additional comparisons below give $23/50$ and $11/20$. The certificates using a near-endpoint estimate invoke Tomar's four-copy bound $q_{4979/10000}(X)\ge (2294/10^8)\|X\|_F^2$ for rank at most two. [Tomar, Sections 3 and 8](https://hexagonmath.org/pdf/2611.00464v1)

## Singular-value estimates

Write $x=u v^*,\ y=w z^*$, where $u,w$ and $v,z$ are orthonormal pairs, and write
$$
 a=q(x),\quad b=q(y),\quad c=\langle\mathrm{vec}(x),Q(1/2)\mathrm{vec}(y)\rangle,
 \qquad f(r)=a+2r\Re c+r^2 b .
$$
The singular-value decomposition writes $X=s_1(x+ry)$. Partial transposition gives the rank-one bound $a\ge1/16$, since $Q(1/2)^{\Gamma}=(I-F/2)^{\otimes4}\succeq I/16$. Also $b\le1$ by the norm of $Q(1/2)$. The exact certificates give
$$
 21a-10|c|>0.0089,\qquad 25f(2/5)>0.0742,\qquad49 f(3/7)>0.0247.       \tag{1}
$$
The first certificate verifies the inequality with $\Re c$ in place of $|c|$. One can rotate $w$ by an arbitrary phase while preserving both orthonormal pairs and $a$, so the absolute-value version follows.

The near-endpoint estimate in the first paragraph gives $q(X)\ge-\epsilon\|X\|_F^2$ on rank at most two, with $\epsilon=21/5000$. Indeed $Q(1/2)\succeq (5000/4979)Q(4979/10000)-(21/4979)I$, as seen from the five Bell-hit eigenvalues; the resulting scalar lower bound is greater than $-21/5000$. In particular
$$
 b\ge |c|^2/(a+\epsilon)-\epsilon .
$$
Put $C=21/10$. For $0\le r\le37/100$, the quadratic $a-2r s+r^2s^2/(a+\epsilon)-r^2\epsilon$ decreases for $0\le s\le Ca$, as $rC<1$. Using (1) and substituting $s=Ca$ yields
$$
 f(r)\ge a\left((1-Cr)^2-r^2\epsilon
       \left(16+\frac{C^2}{1/16+\epsilon}\right)\right)>0 .
$$
For the last inequality it suffices to substitute $37/100$.

For $x_0<x_1$ and $0\le s\le1$ one has
$$
 f((1-s)x_0+sx_1)=(1-s)f(x_0)+sf(x_1)-b(x_1-x_0)^2s(1-s).
$$
Apply this on $[37/100,2/5]$ and on $[2/5,3/7]$. In both intervals $f(2/5)>0.0742/25$ exceeds the squared interval length, and the other endpoint is positive. Since $b\le1$, this proves the first assertion.

Finally a negative global minimizer is also a minimizing eigenvector of the Hermitian compression to $\operatorname{span}(x,y)$. Thus $a+rc=\mu$ for its negative eigenvalue $\mu$, after choosing the singular phases. In particular $c$ is real. Equation (1) now gives $a<r|c|\le(21/10)ra$. This proves the second assertion.

## The three-replica certificates

Set $(h_0,h_1,h_2,h_3)=(u,w,v,z)$. A word $s=(s_1,s_2,s_3)$ encodes the tensor $h_s=h_{s_1}\otimes h_{s_2}\otimes h_{s_3}$. Each of the four physical sites now carries three replicas. With $V_\pi$ sending factor $i$ to factor $\pi(i)$, define
$$
 m_{\pi;s,t}=\langle h_t,(V_{\pi_1}\otimes\cdots\otimes V_{\pi_4})^*h_s\rangle .
$$
All these moments have magnitude at most one. Average over local physical unitaries, permutations of the four sites, complex conjugation, and interchange of flags $0\leftrightarrow 2,1\leftrightarrow3$. The flag interchange replaces coefficient matrices by their adjoints and preserves all three real objectives in (1). Also average phases $h_j\mapsto e^{i(\alpha \lfloor j/2\rfloor+\beta (j\bmod2))}h_j$. This leaves $a,b,c$ unchanged. Only words $s,t$ with equal sums of each of the two label bits survive. The moments can now be taken real. Permuting the three tensor factors in $h_s,h_t$ separately, and using the adjoint relation, reduces the coordinates to 510. All reductions are just relabelings of matrix entries or symmetries of the objectives.

If every $\pi_i$ fixes slot $j$, its local inner product $\langle h_{t_j},h_{s_j}\rangle$ factors out. It is one when the labels coincide, and zero between $0,1$ or between $2,3$. This gives the linear equalities, together with normalization of each $h_s$. The checker regenerates these equalities from the labels.

Here is how the positive squares are formed. In the case of three ordinary replicas, choose several words $s$ of the same bit charge and form the positive block matrix with entries $|h_s\rangle\langle h_t|$, averaged over the stated symmetries. In a second family conjugate the third replica in every row vector. Choose all the words in a block to have the same *signed* charge, subtracting the third label's bits. Its entry $(s,t)$ is obtained by exchanging the third letters of $s,t$ and partially transposing the third replica of that ordinary moment. These operations preserve positivity of the complete block because it is constructed as an averaged outer product.

For clarity, the coefficients of either block are determined by the moments just defined. By the local Schur–Weyl decomposition, the ordinary three-replica unitary twirl lies in the span of the six permutation operators at each site. Their Gram matrix has entries $3^{\#\mathrm{cycles}(\pi^{-1}\sigma)}$. Its inverse multiplied by $120$ has entries $7,-3,2$ on the identity, transposition and three-cycle classes. Therefore the coefficients in its expansion are obtained by applying this inverse Gram matrix on each site. For conjugated entries one then partially transposes the third replica. The checker compresses the resulting operators to explicit integer local vectors $J$, using $J^*V_\pi J$, or $J^*V_\pi^{\Gamma_3}J$. Its further symmetric-word and antisymmetric-pair projections are integer linear maps on those test vectors. Every certificate term is the expectation of one of the positive blocks on the listed integer vector, after harmless positive rescaling. No completeness of the tested vectors is needed.

For the objectives use the swap between replica slots one and two on exactly $k$ sites, and the identity elsewhere. Its moments with $s=t=(0,2,0)$ give the reduced overlaps for $a$, and $s=t=(1,3,0)$ give those for $b$. Taking $s=(0,3,0),\ t=(1,2,0)$ gives those for $\Re c$, since
$$
 \overline c=\langle w\otimes v,(I-F/2)^{\otimes4}(u\otimes z)\rangle .
$$
The real parts agree. Expanding the product over subsets gives the coefficients ${4\choose k}(-1/2)^k$. In a near-endpoint term replace $1/2$ by $4979/10000$ and subtract the stated margin times the squared norm of the corresponding rank-two dyad pencil.

Each certificate gives nonnegative multipliers for the positive blocks and signed multipliers for the equalities. Subtract these multiples from the objective. Its remaining coefficient vector $d$ satisfies $d\cdot m\ge-\sum_i|d_i|$. Using exact integer arithmetic the standalone verifier gives the following rational lower bounds, with each objective in the normalization of (1):

| objective | certified lower bound |
|---|---|
| $21a-10\Re c$ | $39656492114711852656673398646680230819/4440892098500626161694526672363281250000$ |
| $25 f(2/5)$ | $168784942956695423753850993090864599329633/2273736754432320594787597656250000000000000$ |
| $49 f(3/7)$ | $7027347871188566890907397782019372869679/284217094304040074348449707031250000000000$ |

Each row uses 425 positive squares $including a near-endpoint square in the last two rows$. The certificates are finite computational evidence backed by the indicated matrix identities. They have no Lean formalization.

Run the [integer verifier](../../code/scripts/check_qutrit_four_singular_frames.py) on the files matching `data/certificates/qutrit_four_frames_*.json.gz`.

## A negative minimizer has second singular value greater than half the first

Throughout, the Hilbert space is the tensor product of four copies of the qutrit space. On its matrices, equipped with the Hilbert–Schmidt inner product, let
$$
 M=(A\mapsto A-\tfrac12\operatorname{Tr}(A)I)^{\otimes4},\qquad
 q(X)=\langle X,M(X)\rangle.
$$
Let $x=uv^*,y=wz^*$, where $(u,w)$ and $(v,z)$ are orthonormal pairs. Put $X_s=x+sy$, $a=q(x),\ b=q(y),\ c=\Re\langle x,M(y)\rangle$. Let $P_U,P_V$ denote the projections onto the two respective planes. For real $s$, set
$$
 J(s)=\tfrac12\bigl(\|M(X_s)P_V\|_F^2+\|P_U M(X_s)\|_F^2\bigr),\qquad
 J_y=\tfrac12\bigl(\|M(y)P_V\|_F^2+\|P_U M(y)\|_F^2\bigr).
$$
The norm of $M$ on Hilbert–Schmidt space is one, whence $J_y\le1$.

Suppose the minimum of $q$ on the unit Hilbert–Schmidt sphere of matrices of rank at most two is negative. Write a minimizing matrix as a positive multiple of $X_r$ by singular-value decomposition, with $0<r\le1$, and denote the minimum by $\mu$. The rank-one lower bound excludes $r=0$. The full linear spaces of matrices supported on the right by $P_V$, and supported on the left by $P_U$, consist of matrices of rank at most two. The minimum is attained on each, so that their respective orthogonal projections satisfy
$$
 M(X_r)P_V=P_U M(X_r)=\mu X_r.
$$
In particular $a+rc=\mu,\ b+c/r=\mu$, with $c<0$. The near-endpoint bound gives $-\epsilon<\mu<0$, with $\epsilon=21/5000$. For every real $s$, expanding around $r$ gives
$$
 J(s)=\mu^2(1+s^2)+(s-r)^2(J_y-\mu^2)
 \ \le\ \epsilon^2(1+s^2)+(s-r)^2.                         \tag{1}
$$
Indeed the mixed term in the expansion is $2(s-r)\mu\Re\langle X_r,M(y)\rangle=2(s-r)r\mu^2$, since $yP_V=P_U y=y$.

Here is the three-replica expression for the left side of (1). Let $(h_0,h_1,h_2,h_3)=(u,w,v,z)$, and use the moment convention $m_{\pi;s,t}=\langle h_t,V_\pi^*h_s\rangle$, taking the real and flag-interchange averages described in the accompanying frame calculation. At a single site let
$$
 K=V_{(0,2,1)}-\tfrac12(V_{(2,0,1)}+V_{(1,2,0)})+\tfrac14 V_{(1,0,2)} .
$$
The tuples here are permutation values in order, with slots numbered from zero. This operator is self-adjoint. For $i,j\in\{0,1\}$ and $e\in\{2,3\}$, take words $A=(i,2+j,e)$, $B=(j,2+i,e)$. Before averaging, $\langle h_B,K^{\otimes4}h_A\rangle$ is the inner product $\langle M(h_jh_{2+j}^*)h_e,M(h_ih_{2+i}^*)h_e\rangle$, up to complex conjugation if the opposite slot convention is used. To check the contraction on product input vectors, expand $M_1(uv^*)e=u\langle v,e\rangle-e\langle v,u\rangle/2$ at one site. The four terms are the four permutations above. Multilinearity extends the identity to arbitrary entangled input vectors, by expanding each occurrence of each vector in a product basis. Summing over $i,j,e$ with coefficients $s^{i+j}$ gives $\|M(X_s)P_V\|_F^2$. Interchanging flags replaces all matrices by their adjoints and gives $\|P_U M(X_s)\|_F^2$. Their arithmetic mean is precisely $J(s)$. All other averaging operations in the accompanying calculation preserve the real scalar $J(s)$.

The exact certificate with target $(46950,830,25218,64000,1,2)$ gives
$$
 64000J(1/2)+46950a+830b+25218c>
 110.15.                                                        \tag{2}
$$
The certified rational lower bound is
$244584773065207505675149689260850338014601/2220446049250313080847263336181640625000$.
The same 425-positive-square arithmetic as in the accompanying note suffices. The first three target integers give the coefficients of $a,b,c$, and the last three give the coefficient of $J$ and its rational argument. The supplementary checker generates its coefficients directly from the entries $4,-2,-2,1$ of $4K$.

The previous frame estimate at a negative minimum gives $r>10/21$. Suppose $r\le1/2$. Since $c<0$, one has $a+c/2\le\mu<0$ and $b+21c/10\le\mu<0$. Consequently
$$
 46950a+830b+25218c
 =46950(a+c/2)+830(b+21c/10)<0.
$$
It follows from (2) that $J(1/2)>110.15/64000$, whereas (1) gives
$$
 J(1/2)\le\tfrac54(21/5000)^2+1/42^2<0.00059.
$$
This contradiction proves that every negative global minimizer has $s_2/s_1>1/2$.

Two more applications of (1) improve the necessary ratio to $r>17/32$. The exact certificates give the following lower bounds:
$$
\begin{split}
 262144J(65/128)+56768(a+33c/64)+896(b+2c)&>137.18,\\
 262144J(67/128)+21792(a+17c/32)&>36.66.
\end{split}
$$
On the interval $[1/2,33/64]$, both parentheses in the first line are at most $\mu$, using $c<0$. On $[33/64,17/32]$, the parenthesis in the second line is at most $\mu$. In either case the argument of $J$ is the midpoint of the interval, whose half-length is $1/128$. Equation (1) gives $262144J\le262144\epsilon^2(1+(67/128)^2)+16<22$, contradicting the corresponding lower bound.

One further certificate extends the necessary ratio to $r>27/50$. Its bound is
$$
 1048576 J(137/256)+70000(a+27c/50)+1700(b+32c/17)>49.91.
$$
If $17/32\le r\le27/50$, each parenthesis is at most $\mu$, while (1) yields $1048576 J(137/256)\le15123701/312500<48.40$.

The ratio improves further to $r>11/20$. At a nonpositive stationary point the other eigenvalue of the compression to the two singular dyads is $(1+r^2)b-r^2\mu\le1$. Thus $b\le1/(1+r^2)$. On either fixed-support space the endpoint compression $B$ satisfies $-\epsilon I\preceq B\preceq I$, so $B^2\preceq(1-\epsilon)B+\epsilon I$. Applying this to $y$ gives $J_y\le(1-\epsilon)b+\epsilon<0.78$ for $r\ge27/50$.

Suppose $r\in[l,u]$ and let $h=\max(|s-l|,|s-u|)$. Since $a+uc\le\mu$ and $\mu^2\le-\epsilon\mu$, formula (1) gives
$$
 J(s)+\gamma(a+uc)\le h^2 J_y\quad\text{whenever}\quad\gamma\ge\epsilon(1+s^2).
$$
On $[27/50,35/64]$ take $(s,L,A)=(139/256,1048576,30784)$; on $[35/64,11/20]$ take $(281/512,4194304,87240)$. In both cases $Lh^2=16$ and $A/L\ge\epsilon(1+s^2)$. The corresponding certificates give $LJ(s)+A(a+uc)>13.87$ and $>27.55$, respectively. Both contradict the upper bound $16\cdot0.78=12.48$.

## Positivity through singular-value ratio 23/50

We use the frame moments and quadratic $f(r)=a+2rc+r^2b$ of the accompanying four-copy calculation. The following additional positive forms involve at most three replicas. Their application proves $q(X)>0$ for every nonzero matrix of rank at most two satisfying $s_2(X)/s_1(X)\le23/50$, with no relation assumed between its two singular planes.

On four-site matrices let $M_t=(A\mapsto A-t\operatorname{Tr}(A)I)^{\otimes4}$. Let $P$ be the projection either onto a single frame vector or onto one of the two singular planes, and let $B$ be the Hilbert–Schmidt compression of $M_t$ to matrices $Z=ZP$. We use two pairs $(t,m)$. When $P$ has rank one, set $t=1/2,m=1/16$. When it has rank two, set $t=4979/10000,m=2294/10^8$. Then $mI\preceq B\preceq I$, the lower bounds being respectively the product swap estimate for rank one and Tomar's near-endpoint four-copy estimate. The upper bound follows from the operator norm of $M_t$. By applying the scalar identity $(\lambda-m)(1-\lambda)\ge0$ to $B$, we obtain
$$
 (1+m)\langle Z,M_t(Z)\rangle-m\|Z\|_F^2-\|M_t(Z)P\|_F^2\ge0.       \tag{1}
$$
Interchanging row and column frames gives the corresponding inequality with left projection.

Write $(h_0,h_1,h_2,h_3)=(u,w,v,z)$. For the certificate tests let $Z$ be any indicated real linear combination of the matrices $h_i h_j^*$, with $h_j$ in the selected frame spanning $P$. The checker also averages (1) with its version after the interchange of flags. For the first two terms in (1) the two-replica local operator is $I-tV_{(1,0,2)}$ (or the identity when $t=0$); the spectator is a normalized third vector. For $\|M_t(Z)P\|_F^2$ use
$$
 K_t=V_{(0,2,1)}-t(V_{(2,0,1)}+V_{(1,2,0)})+t^2V_{(1,0,2)}
$$
with the word contraction in the stationary calculation. Explicitly, the matrix entry belonging to a pair of dyads $(i,j),(k,l)$ uses words $(k,j,e),(i,l,e)$ for $K_t^{\otimes4}$, summed over frame vectors $h_e$ spanning $P$. Four tensor powers of the two-replica operator use the same words with $e=0$. This verifies each additional positive form by expanding (1). No inversion of a reduced density matrix is required.

The standalone integer checker gives
$$
 400f(9/20)>0.34608,\qquad 2500 f(23/50)>0.58040.
$$
The first certificate uses three instances of (1), the second uses two, in conjunction with the ordinary frame squares, the near-endpoint lower bound, and normalization equalities. In both cases the total number of positive terms is 425. To infer strict positivity throughout the interval, start with the previously established $f(r)>0$ for $0\le r\le3/7$, with $f(3/7)>0.0247/49$. For $p\le r\le q$ and $r=(1-s)p+sq$,
$$
 f(r)=(1-s)f(p)+sf(q)-s(1-s)b(q-p)^2.
$$
Use $b\le1$, first on $[3/7,9/20]$, then on $[9/20,23/50]$. In each interval at least one endpoint lower bound is greater than the squared interval length and the other is positive. This proves the claim.

The stationary-point argument uses only that the derivative of the Rayleigh quotient vanishes on both fixed-support spaces and that its value belongs to $[-21/5000,0]$. It therefore also excludes every rank-two stationary point of nonpositive value in the indicated interval.

## Square-zero matrices at four copies

Under the notation of the four-vector frame calculation, assume in addition that $X^2=0$ and that $X$ has rank two. Writing $X=USV^*$ in thin singular-value form, the equality $X^2=0$ is equivalent to $V^*U=0$, since $S$ is invertible and $U,V$ are isometries. Thus the four frame vectors form one orthonormal family. In the three-replica moment calculation the inner product in a fixed slot now vanishes for every pair of unequal labels. These equalities are the only additional input. The first four certificates in this section use 387 positive squares apiece.

For these frames the integer certificates prove
$$
 4 f(1/2)>0.01797,\qquad 2500 f(27/50)>1.5175.
$$
The unrestricted positivity interval already reaches $23/50$. Applying the quadratic interpolation identity first on $[23/50,1/2]$, then on $[1/2,27/50]$, proves $f(r)>0$ throughout. In both cases the squared length $1/625$ is less than the lower bound $0.01797/4$ at their common endpoint.

The same conclusion holds for nearly orthogonal singular planes. In thin singular-value form $X=USV^*$, it suffices that $r\le27/50$ and $\|U^*V\|_{\rm op}\le1/12000$. To see this normalize $s_1=1$. In the two intervals above the orthogonal-frame lower bound is at least $0.58040/2500$. Indeed the bound $0.01797/4$ at their shared endpoint exceeds each outer endpoint bound by more than the squared interval length, so the smaller endpoint bound holds on each whole interval. Put $\eta=\|U^*V\|_{\rm op}$ and replace $V$ by the isometry $V'$ in the polar decomposition of $(I-UU^*)V$. Then $\|V-V'\|_{\rm op}\le[2(1-\sqrt{1-\eta^2})]^{1/2}\le21\eta/20$. The endpoint operator has norm one, whence replacing $V$ by $V'$ changes the quadratic form by at most $(21/10)(1+r^2)\eta<0.58040/2500$. Below the first interval the unrestricted result applies.

There is a stronger necessary condition when a square-zero matrix is a stationary point of the unrestricted rank-two Rayleigh quotient and its value is nonpositive. The first certificate for this purpose gives $43a-25|c|>0.0435$. Consequently $a+rc=\mu\le0$ implies $r>25/43$. The second certificate gives
$$
 16384J(19/32)+26600(a+3c/5)+1250(b+43c/25)>46.34 .
$$
If $25/43\le r\le3/5$, both parentheses are nonpositive by the two singular-frame equations. On that interval (1) of the stationary calculation bounds $16384J(19/32)<3$, a contradiction. Thus a square-zero nonpositive stationary point necessarily has $r>3/5$. This second conclusion concerns critical points in the full manifold of rank-two matrices.

A fifth square-zero certificate strengthens the stationary exclusion to $r>8/13$. It gives
$$
 65536J(39/64)+12584(a+8c/13)+330(b+5c/3)>23.9.
$$
On $[3/5,8/13]$ both parentheses are nonpositive and (1) gives $65536J(39/64)<8$. The separate verifier regenerated its 385 nonnegative terms.

## A second derivative at an unrestricted minimum

Let $X=AB^*$ attain a local minimum $\mu$ of the rank-two Rayleigh quotient, with $A,B$ both of full column rank two. Put $J=M-\mu I$ and $q_J(Z)=\langle Z,JZ\rangle$. For all two-column matrices $C,D$ one has
$$
 \big|\langle CB^*,J(AD^*)\rangle\big|
 +\big|\langle X,J(CD^*)\rangle\big|
 \le \sqrt{q_J(CB^*)q_J(AD^*)}.
$$
Consider $(A+tC)(B+sD)^*=X+tCB^*+\bar sAD^*+t\bar s CD^*$. The linear terms vanish by stationarity. Taking either parameter zero shows that both diagonal quadratic terms are nonnegative. In the remaining quadratic terms the phases appear as $\bar t\bar s$ and $t\bar s$. Their two arguments can be prescribed independently. Choose both real parts nonpositive, then minimize the resulting quadratic expression over the ratio $|t|/|s|$. This proves the inequality, including vanishing diagonal terms by continuity. The term involving $CD^*$ tests a direction that need not belong to either fixed-support space.

The local unitary symmetries give a sign for each cross term separately. Let $H$ be any sum of one-site Hermitian matrices and put $E=JX$. At an unrestricted local minimum one has
$$
 q_J(HX)=q_J(XH),\qquad
 \langle HX,J(XH)\rangle\in[0,\infty),\qquad
 \langle E,HXH\rangle\in(-\infty,0].
$$
Indeed $e^{itH}Xe^{-itH}$ has constant Rayleigh quotient. The second-order terms involving $H^2X$ and $XH^2$ pair to zero with $E$ by first-order stationarity. Thus, writing $a=q_J(HX)$, $b=q_J(XH)$, $p=\langle HX,J(XH)\rangle$ and $d=\langle E,HXH\rangle$, one has $a+b-2\Re p+2\Re d=0$. The preceding inequality applied to $C=HA$, $D=HB$ gives $|p|+|d|\le\sqrt{ab}$. Equality in the arithmetic-geometric mean and the real-part inequalities gives all three assertions.

For example, let $B_i$ be the operation $X\mapsto I_i\otimes\operatorname{Tr}_iX$ and let $M_{\hat i}$ omit factor $i$ in $M=\prod_i(I-tB_i)$. For each $i$ the last two signs imply
$$
 \langle X,[(B_i-tI)M_{\hat i}-\mu B_i]X\rangle\ge0,\qquad
 \langle X,(M-\mu I)B_iX\rangle\le0 .
$$
Sum over a Hilbert–Schmidt orthonormal Hermitian basis at $i$. In vectorized coordinates $\sum_H H\otimes H^T=B_i$ and $\sum_H(H\otimes I)B_i(I\otimes H^T)=I$, since the vectorized basis matrices are orthonormal. This proves the first inequality, and $\sum_H HXH=B_iX$ proves the second. The same argument works at every length.

## Vanishing double partial traces

Suppose $X=uv^*+r wz^*$ has $\operatorname{Tr}_{ij}X=0$ at every pair of positions. At the four-copy endpoint the exact frame inequalities give $16q(X)>0.4709$ for $r=3/4$ and $100q(X)>0.1418$ for $r=9/10$. Both Schmidt spaces are arbitrary. These two bounds concern their specified ratios.

For the extra moment equalities, put $h_0=u,h_1=w,h_2=v,h_3=z$ as before, and fix any $h_e$. At each marked physical site the unnormalized Bell projection $B$ between the first and conjugated third replicas performs the local trace. Thus the product of two marked projections annihilates
$$
 h_0\otimes h_e\otimes\bar h_2+r h_1\otimes h_e\otimes\bar h_3 .
$$
This equality also holds after averaging the frame and its adjoint. In the ordinary three-replica permutation notation write $R_\pi=V_\pi^{\Gamma_3}$. At a marked site, $B R_\pi$ is a positive scalar times one other $R_\sigma$; the verifier checks all six identities as integer matrices of order $27$. At unmarked sites it retains $R_\pi$. Testing the displayed equality against a conjugated frame word after these permutations therefore yields a two-term equality $m_{a}+r m_b=0$. Exchanging the third letters of the two word labels converts the conjugated moments to ordinary coordinates. The verifier generates all these equalities independently, allows only the ones associated with the specified singular-value ratio, and verifies the two positive lower bounds by exact substitution.

In fact, for every nonzero four-site matrix $X$ of rank at most two,
$$
 \operatorname{Tr}_{ij}X=0\ (i<j),\qquad s_2(X)\le\tfrac9{10}s_1(X)
 \quad\Longrightarrow\quad q_4(1/2,X)>0 .
$$
For $r\le23/50$ this follows from the unrestricted inequality. For the rest divide $[23/50,9/10]$ into fourteen intervals. On one such interval $[l,u]$, set $d=(l+u)/2$ and write
$$
 g_x=a+2x\Re c+(2dx-d^2)b=f(x)-(x-d)^2 b .
$$
Here $b$ is nonnegative by the rank-one bound. For $x=l,u$ the integer inequalities establish
$$
 g_x\ \ge\ \varepsilon_x+\sum_{ij}\beta_{ij}(m_i+xm_j),
 \qquad \varepsilon_x>0 .
$$
Both inequalities hold for every frame and use the same rational numbers $\beta_{ij}$ throughout that interval. For a frame satisfying the double-trace hypothesis at its actual ratio $r$, interpolate the two inequalities at $x=r$. The moment sum vanishes and $f(r)\ge g_r>0$. This keeps the frame fixed throughout the interpolation while imposing the trace equalities only at $r$.

The [integer verification](../../code/scripts/check_qutrit_four_double_trace_intervals.py) reconstructs 2,343 nonnegative forms and checks the endpoint residuals and the coverage of the fourteen intervals in the [rational data](../../data/certificates/qutrit_four_double_trace_intervals.json.gz). Strict positivity cannot extend to $r=1$ on this class. For example, take $X=\operatorname{diag}(1,1,0)\otimes(|0\rangle\langle1|)^{\otimes3}$, for which every double trace vanishes and $q_4(1/2,X)=0$.

There is also a quantitative version. For $r\le9/10$ it suffices to have $\max_{i<j}\|\operatorname{Tr}_{ij}X\|_F\le10^{-9}s_1(X)$. Indeed, normalize $s_1=1$ and denote this maximum by $D$. On the three-replica vector above, the norm after the two unnormalized Bell contractions is at most $3D$. Each $R_\pi$ has norm at most three: a permutation either fixes the third slot or is a transposition across that slot multiplied on the left and right by permutations of the other two. Thus the product of the remaining four permutation tests, one per site, has norm at most $3^4$. The local scalar factors removed from $BR_\pi$ are at least one. Hence each linear relation has error $|m_i+rm_j|\le243D$, also after averaging. The integer verification checks $\varepsilon_x>243\cdot10^{-9}\sum_{ij}|\beta_{ij}|$ at each endpoint. The same interpolation now gives the claimed strict inequality.
