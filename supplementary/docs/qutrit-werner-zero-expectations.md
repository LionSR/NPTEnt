# Zero expectations at the qutrit Werner parameter three eighths

Let $P=|\Phi_3\rangle\langle\Phi_3|$ be the normalized qutrit Bell projector, $\tau=I/9$, and $Q_n(t)=(I-3tP)^{\otimes n}$. The bipartition is $A^n:B^n$. For the randomly positioned Bell pair
$$
  Z_n(p)=(1-p)\tau^{\otimes n}+\frac pn\sum_i P_i\otimes\tau_{\widehat i}
$$
one has $\operatorname{Tr}(Q_n(3/8)Z_n(7/8))=0$. Strict positivity of $Q_n(3/8)$ on nonzero vectors of Schmidt rank at most two rules out a decomposition of $Z_n(7/8)$ into such vectors. Excluding only a decomposition into zero-expectation vectors suffices if two-block positivity has also been proved.

## A criterion for the zero ensemble itself

Fix the length and write $Q=Q_n(3/8)$, $Z=Z_n(7/8)$. Let $\Pi_j$ be the projection for exactly $j$ Bell successes and $p_j(v)=\|\Pi_jv\|^2$ for unit vectors. Set $w_j=(-1/8)^j$ and $\bar p_j=\operatorname{Tr}(Z\Pi_j)$. There is no decomposition of $Z$ into Schmidt-rank-at-most-two zero vectors if and only if there are real $h_0,\ldots,h_n$ and $C\ge0$ such that
$$
 \sum_jh_j\bar p_j<0,\qquad
 \sum_jh_jp_j(v)+C\left(\sum_j w_jp_j(v)\right)^2\ge0
 \quad\text{for every unit } v\text{ of Schmidt rank at most two}.
$$
This characterization imposes no sign assumption on $Q$. For necessity, the convex hull of the normalized zero projectors is compact. Strictly separate it from $Z$, add a scalar multiple of the identity to make the separating form strictly positive on the zeros and strictly negative on $Z$, and average it over the twirls and permutations. The result is $\sum h_j\Pi_j$. It stays positive on a neighborhood of the zero set in the compact unit rank-at-most-two locus. On the complement the squared expectation of $Q$ has a positive minimum, so a finite $C$ suffices. If there are no zeros take all $h_j=-1$ and use compactness directly. The reverse implication follows by averaging the inequality in a putative zero ensemble.

There is a small bound on the number of distinct vectors one needs before taking the averages. An ensemble exists if and only if there are at most $n$ matrices $X_k$ of rank at most two such that
$$
 q_n(3/8,X_k)=0\quad\hbox{for every }k,\qquad
 \sum_k\|\Pi_j\operatorname{vec}X_k\|^2=\bar p_j\quad(0\le j\le n).
$$
Indeed the distributions of unit zero vectors lie in the intersection of $\sum_j p_j=1$ and $w\cdot p=0$, of dimension $n-1$. Carathéodory's theorem gives at most $n$ representatives. Absorb the square roots of their weights into the matrices. Conversely twirling each representative independently at every site and averaging over positions gives the required state, since the invariant operator is determined by the sector weights. Writing $X_k=A_kB_k^*$ with two columns exhibits this as a system of real polynomial equations of degree at most four with rational coefficients at every fixed length.

Equivalently such an ensemble exists exactly when there is a state $T$ in the convex hull of $(vv^*)^{\otimes2}$ over unit vectors of Schmidt rank at most two, with first marginal $Z$ and $\operatorname{Tr}(Q^{\otimes2}T)=0$. Every contribution to this last trace is a square. This identifies which moments need to track the *same* pure vector on the two replicas. Retaining only the Bell-count frequencies, with no constraints from the singular vectors, loses this information: the classical moment matrix $\bar p\bar p^T$ already has marginal $\bar p$ and annihilates $w$, since $w\cdot\bar p=0$.

The set of lengths admitting a zero ensemble is upward closed. Indeed $Z_N(7/8)$ for $N\ge n$ is the position average of $Z_n(7/8)\otimes\tau^{\otimes(N-n)}$. Choose product pure states for the spectators. Each resulting expectation factors, its first factor vanishes, and the Schmidt rank is preserved. Thus it would suffice to exclude zero ensembles along any unbounded sequence of lengths. More precisely, a zero ensemble at length $n$ would give one at every larger length with at most $n$ sites having two full one-qutrit marginals in each component.

## A sixteen-copy inequality

For $1\le n\le16$ and every vector $v$ of Schmidt rank at most two,
$$
     \langle v,Q_n(3/8)v\rangle\ \ge\ \frac{8^{-16}}{60}\,\|v\|^2 .
$$
The proof uses the five-copy bound $H=Q_5(47/100)-I/250$ on Schmidt-rank-two vectors. The five-copy proof uses coefficient matrices of squared norm $1/2$, with a trace slack and a residual whose difference exceeds $1/500$. Homogeneity gives the stated unit-norm margin. [Tomar, Sections 3 and 8](https://hexagonmath.org/pdf/2611.00464v1)

For an operator invariant under independent isotropic twirls and permutations of its $r$ sites, denote its eigenvalue in the sector with $j$ Bell successes by $h_j$. Associate to it the polynomial $\sum_j {r\choose j}h_j x^j$. Symmetrized tensor products multiply these polynomials. Coefficientwise comparison at fixed length is precisely the ordinary operator order.

The single-site separable factor $A=I-P$ has polynomial $1$. There is a two-site separable factor $B$ with polynomial $1+8x^2$. Indeed, start with $|\Phi_3\rangle_{A_1 A_2}\otimes|\Phi_3\rangle_{B_1 B_2}$. Each Bell success has probability $1/9$ and the joint success also has probability $1/9$. Twirling the product projector independently at the two sites gives eigenvalues $1/72,0,1/9$ on the sectors with zero, one and two successes. Multiply by $72$.

Use six nonnegative coefficients, written as terminating decimals,
$$
(c_0,\ldots,c_5)=(0.96175,\ 0.023758,\ 0.000052288,\ 0.00000011635,\
0.000000000013694,\ 0.000000000000006739).
$$
With $h(x)=(1-41x/100)^5-(1+x)^5/250$ one has the coefficientwise inequality
$$
 (1-x/8)^{16} -h(x)\sum_{j=0}^5 c_j(1+8x^2)^j
           \ \ge_{\mathrm{coeff}}\ \frac1{60}(1+x/8)^{16}.       \tag{1}
$$
The term with index $j$ represents the symmetrization of $H\otimes B^{\otimes j}\otimes A^{\otimes(11-2j)}$ and is therefore two-block-positive before subtraction. The right-hand side has smallest eigenvalue $8^{-16}/60$. This proves the assertion at length sixteen. For smaller lengths, adjoin pairs of orthogonal local vectors on the remaining sites. Their product expectation of $I-9P/8$ is one.

For an arithmetic check of (1), put
$$
 h_i=\binom{5}{i}\big[(-41/100)^i-1/250\big],\qquad
 b_k=8^k\sum_{j=k}^5 \binom{j}{k}c_j .
$$
Take $h_i=0$ outside $0\le i\le5$. For $l=0,\ldots,16$ subtract $\sum_{k=0}^5 b_k h_{l-2k}$ from $\binom{16}{l}(-1/8)^l$ and divide by $\binom{16}{l}8^{-l}$. The smallest of the seventeen rational numbers exceeds $0.0183$.

One can improve the scalar lower bound without changing (1). For a unit vector of Schmidt rank at most two let $J$ count the Bell successes. For a product vector across the parties one has $\Pr(P_S)\le3^{-|S|}$ on every subset $S$, by the overlap bound for a maximally entangled state against a product marginal. The Schmidt decomposition, followed by the triangle and Cauchy–Schwarz inequalities for the norm of the projected vector, gives $\Pr(P_S)\le2\cdot3^{-|S|}$ at rank two. Expanding $2^J$ gives $\mathbb E 2^J\le2(4/3)^{16}$. Applying Jensen to $x\mapsto x^{-3}$ in the positive remainder of (1) proves
$$
 \langle Q_{16}(3/8)\rangle\ge \delta,\qquad
 \delta=\frac1{480}(3/4)^{48}.
$$
The same $\delta$ works at smaller lengths by adjoining orthogonal product pairs.

The [rational comparisons](../../code/scripts/check_qutrit_werner_sector_bounds.py) also prove strict positivity at $t=1883/5000$ for sixteen sites, at $1169/3125$ for seventeen, and at $1859/5000$ for eighteen. They use the same five-site slack $1/250$ and replace $1/8$ in the target and the positive remainder by $3t-1$.

These estimates give a restriction on zero vectors at **every** length. If at most sixteen sites have both one-qutrit marginals of rank three, then a unit vector of Schmidt rank at most two satisfies
$$
  \langle Q_n(3/8)\rangle \ge \delta\,4^{-\max(n-16,0)} .
$$
Indeed, retain sixteen sites (or all sites if fewer), including all the sites with two full marginals. At every other site compress the party with a deficient marginal to a two-dimensional support. On that $2\times3$ space the compressed $I-3tP$ dominates $(1-2t)I$. After subtracting this scalar its partial transpose is still positive, since $I-tF\succeq(1-t)I$. The $2\times3$ separability theorem therefore gives a positive separable remainder. Expand the spectator product into these remainders and the scalar identities. Product contractions preserve the Schmidt-rank bound, and the term with only identities gives the stated lower bound. [Horodecki, Horodecki and Horodecki](https://arxiv.org/abs/quant-ph/9605038)

In particular **each** member of a hypothetical zero-expectation decomposition at $n\ge17$ must have both one-qutrit marginals of rank three on at least seventeen sites. Even without assuming zero expectations, the total weight of such members in any Schmidt-rank-at-most-two decomposition of $Z_n(7/8)$ must be at least
$$
     \frac{64}{1947}\left(\frac{13117}{15000}\right)^{n-1}.
$$
For this last assertion use $t=1883/5000$. Components outside the indicated event have nonnegative expectation by the same compression argument. Every component has expectation at least $-(3t-1)$ by the spectrum of $Q_n(t)$, while the expectation in the prescribed state is $(1-t/3)^{n-1}(1-8t/3)$.

There is a first-order obstruction to extending this comparison to seventeen sites. For any positive spectator polynomial $b$ one has $b(0),b'(0)\ge0$. For the five-copy input the slope divided by the constant coefficient is
$$
 h'(0)/h(0)=-5\frac{41/100+1/250}{1-1/250}=-345/166 .
$$
The four-copy, three-copy and shorter inputs in the [finite-threshold estimates](qutrit-werner-boundary.md) give no smaller ratio. In a positive sum of these tests with separable spectators the linear coefficient is at least $-(345/166)$ times the constant coefficient. If this sum is dominated coefficientwise by $(1-x/8)^{17}$ its constant coefficient is at most one, but its linear coefficient must be at most $-17/8<-345/166$. This contradiction applies even to spectators entangled among their own sites on either party. Other five-copy tests and filters coupling the five sites to the spectators are outside this argument.


More generally, suppose a coefficient comparison for $Q_n(t)$ uses arbitrary two-block-positive tests on at most $m$ sites, tensored with positive spectators on complementary sites, with nonnegative multipliers and a positive-semidefinite remainder. Necessarily
$$
                  n(3t-1)\le m/2 .
$$
Indeed after independent local twirls and permutation averaging, a core of size $k$ has constant eigenvalue $h_0\ge0$ in the zero-success sector. Put a two-level maximally entangled vector on one site and orthogonal product vectors on the others. This vector has Schmidt rank two, with probabilities $1/3,2/3$ in the first two sectors. Averaging the distinguished site gives $h_1\ge-h_0/2$, so the linear polynomial coefficient is at least $-k h_0/2$. A positive spectator has nonnegative constant and linear coefficients. Products, sums and the positive-semidefinite remainder therefore retain the lower bound $-m/2$ times their constant coefficient. The target coefficients are $1,n(1-3t)$. In particular a proof at $3/8$ in this class must test at least $\lceil n/4\rceil$ sites jointly, even if all valid core tests of each permitted size are supplied.

One numerical attempt at seventeen sites illustrates the role of completeness in the moment test. A proposed nine-site inequality appeared positive after six out of 1,554 real coordinates were discarded. Restoring all coordinates gave a negative value, approximately $-0.00295$, in the outer relaxation. Even with the additional sector inequalities, mixing this moment point with physical moments gave a value below $-0.002$ with positive margins in the tested constraints. These computations rule out the apparent numerical evidence from the truncation. They give no Schmidt-rank-two vector of negative expectation.

## Product filters on one party

There is an all-length obstruction to separating the zero-expectation ensemble by filtering the proposed witness. Let $F_i$ be the swap on site $i$, let $1/3\le t<1$, $\rho=(I-tF)/(9-3t)$, and $f=\operatorname{Tr}(\rho F)=(1-3t)/(3-t)$. If one party applies a product of one-site filters and the other applies an arbitrary joint filter, the output of $\rho^{\otimes n}$, conditional on success, satisfies
$$
             \sum_i\langle F_i\rangle_{\rm out}\ge nf .
$$
At $t=3/8$ one has $f=-1/21$ and $9^n Z_n(7/8)^\Gamma=(I+21\sum_iF_i/n)/8$. Consequently this entire class of filters gives nonnegative expectation when $Q_n(3/8)$ is tested on the filtered $Z_n(7/8)$. The equivalence follows by taking the adjoint branch and conjugating the Kraus operator on the transposed party.

For the one-site calculation let the two filter matrices be $A,B$ of unit Frobenius norm. Put $g=-f$, $h=|\operatorname{Tr}(A^*B)|^2$, $a=\operatorname{Tr}(AA^*BB^*)$, and $b=\operatorname{Tr}(A^*AB^*B)$. Before normalization the desired difference, up to the factor $9-3t$, is
$$
                a-th+g(1-tb).
$$
One has $a\ge h/3$ by the trace inequality. Also $b-a\le1-h$. Indeed, on two vectorized matrices the two individual swaps $F_1,F_2$ have expectations $a,b$, and their product has expectation $h$. Use the operator inequality $I-F_1F_2\ge F_2-F_1$. It follows that the displayed difference is at least
$$
       (1-gt)a+(gt-t)h+g(1-t)\ \ge\ g(1-t)(1-h)\ \ge0 .
$$
For fixed $A_i$ on each site this is positivity of a quadratic form on the entries of $B_i$. Its denominator form, the success probability, is also positive semidefinite. On an arbitrary joint $B$, the numerator for $\sum_i(F_i-fI)$ is the sum over $i$ of tensor products of this one-site difference form and the success probability forms on all other sites. Each term is positive. The argument also permits positive mixtures of the indicated product branches.

The same conclusion holds site by site if, in possibly different input and output product bases, Alice's joint filter is diagonal. Its diagonal entries may depend arbitrarily on the entire word, and Bob's filter is unrestricted. Fix a tested site $i$. Tracing out Alice's other output sites amounts to summing over their product-basis words $x$. In the summand $x$, Alice projects her other input sites onto the corresponding word and applies a one-site filter $A_x$ at $i$. The unnormalized state left on Bob's other inputs is the positive matrix $\sigma_x=\langle x|\rho_{\widehat i}|x\rangle$, independent of the input pair at $i$. Feeding $\sigma_x$ to Bob's joint filter and tracing out his other outputs gives a completely positive map from his input qutrit at $i$ to his output qutrit there. Apply the one-site inequality to $A_x$ and each Kraus operator of this map and sum over $x$. This proves $\langle F_i\rangle_{\rm out}\ge f$ even when Alice's diagonal filter couples all sites. Every single product of one-site filters is included by taking local singular-value decompositions.

There is another all-length case allowing both parties to couple arbitrary positions. For bistochastic local channels on both parties, the combined channel is bistochastic on the full system. The Gibbs state $\rho^{\otimes n}$ is proportional to $\exp(-\operatorname{arctanh}(t)\sum_iF_i)$. Positivity of relative entropy relative to this Gibbs state and entropy increase under a bistochastic channel show that the energy $\sum_i\langle F_i\rangle$ cannot decrease. This includes arbitrary local unitaries on each full register.

## Two simultaneous Bell successes

Let $p_j$ be the probability of exactly $j$ Bell successes in a normalized Schmidt-rank-at-most-two vector. At eighteen sites one has
$$
       p_2+\cdots+p_{18}=0\quad\Longrightarrow\quad
       \langle Q_{18}(3/8)\rangle>0.                                      \tag{2}
$$
There is no restriction on the singular values or the Schmidt spaces of the vector.

Indeed, under the hypothesis, twirling independently at the sites and then permuting them produces $\Omega_{18}(p_1)$, the mixture with zero or one Bell factor and with the complementary state $(I-P)/8$ everywhere else. This preserves the Schmidt-number bound. Apply the effect $I-P$ on each of thirteen discarded sites. The normalized result on five sites is $\Omega_5(b)$ with
$$
                \frac b{1-b}=\frac5{18}\frac{p_1}{p_0}.
$$
The effect is separable, so this conditioning preserves the bound. If $p_0=0$, then $b=1$ and the same contradiction follows. The [five-site certificate](qutrit-werner-bell-face.md) gives $b<20/29$, hence $p_1/p_0<8$. The expectation in (2) is $p_0-p_1/8$. All shorter lengths follow by adjoining orthogonal product pairs. Equivalently the support hypothesis is $\operatorname{Tr}_{ij} C=0$ on every pair of distinct positions for the coefficient matrix $C$, since the squared norm of the simultaneous Bell projection equals $\|\operatorname{Tr}_{ij}C\|_F^2/9$.

At seventeen sites a quantitative estimate applies even with multiple successes:
$$
       \langle Q_{17}(3/8)\rangle
       \ \ge\ \frac1{766}-\frac{3249}{24512}\sum_{j=2}^{17}p_j .           \tag{3}
$$
To verify it, let $h=(100,-43,200,200,200,200)$, the second [five-site inequality](qutrit-werner-bell-face.md). Its symmetrized tensor product with twelve copies of $I-P$ has eigenvalues $g_j=h_j\binom5j/\binom{17}j$ for $j\le5$, and zero afterwards. Thus $\sum_jg_jp_j\ge0$. For $j=0,1$,
$$
      (-1/8)^j=1/766+(153/15320)g_j .
$$
For $2\le j\le17$ the largest value of $1/766+(153/15320)g_j-(-1/8)^j$ is $3249/24512$, attained at $j=2$. Summing proves (3). In particular any nonpositive vector must have probability at least $32/3249$ of two or more successes. The mixed state $Z_n(7/8)$ itself has positive mass in every Bell sector.

## Projecting both parties onto stabilizer codes

Consider a single branch that projects Alice and Bob onto arbitrary qutrit stabilizer codes, whose stabilizers may couple all $n$ positions. Suppose $r$ positions are absent from both stabilizers. If $r=0$ the resulting state is separable. If $r>0$, its Schmidt number is at most that of $Z_r(p_*)$, where
$$
       \frac{p_*}{1-p_*}=\frac{r}{n}\frac p{1-p}.
$$
This bound is attained by retaining $r$ sites and projecting each discarded pair onto orthogonal basis vectors. Subsequent local processing of any branch preserves the bound.

To prove this, write $W(v)$ for the qutrit Weyl operators indexed by $v\in\mathbb F_3^2$, with $W(2v)=W(v)^2$. Use the conjugate Weyl convention on Bob. Bell orthogonality gives
$$
      9^n Z_n(p)=I+\frac pn\sum_{i=1}^n\sum_{v\ne0} W_i(v)\otimes\overline{W_i(v)}.
$$
For a stabilizer projection $D$, the compression $D W_i(v)D$ vanishes if $W_i(v)$ fails to commute with a stabilizer, and is a unitary on the code if it commutes. On site $i$ the labels surviving on both parties therefore form a subspace of $\mathbb F_3^2$. If its dimension is two, both codes factor off the full qutrit there. This gives the $r$ retained sites. At a site of dimension zero all nonidentity terms vanish. At any of the $s$ sites of dimension one, the two surviving terms are powers of a single local product unitary of order three. These operators commute on each party across the $s$ sites. The remaining code spaces thus decompose into orthogonal local joint eigenspaces.

In a pair of such eigenspaces, let $m$ count the sites where the product eigenvalue is one. Their contribution to the sum is $3m-s$. On the $r$ bare pairs the resulting unnormalized operator is proportional to
$$
       [1-(r+s)p/n+3mp/n]I+(9p/n)\sum_{i=1}^{r} P_i ,
$$
tensored with a product of local projections on the other degrees of freedom. The coefficient of $I$ is at least $1-p$. For $0\le p<1$ each block is consequently a positive multiple of $Z_r(p')$ with $p'/(1-p')\le rp/[n(1-p)]$. Convexity with the separable state $Z_r(0)$ proves the assertion; the case $p=1$ follows by taking a limit. For $r=0$ every nonzero block is itself separable.

The [double-partial-trace inequality](qutrit-werner-double-traces.md) gives the length-independent lower bound $5/8$ for unit vectors in the zero and one Bell sectors whose combined coefficient-matrix range and adjoint range has dimension at most three, for every length at least five.

At length thirty-two, conditioning on the Bell-complement effects on twenty-two sites gives $b/(1-b)=(10/32)p_1/p_0$. The [ten-site certificate](qutrit-werner-bell-face.md) excludes $b\ge5/7$, whence $p_1/p_0<8$. Thus (2) holds through thirty-two sites with the same support condition and arbitrary Schmidt planes.

The same certificate gives an explicit margin. In its normalization the residual is bounded by $\epsilon<10^{-18}$ times the trace, and the multiplier $\gamma$ on the fixed-distribution constraint lies between $8.93$ and $8.94$. Evaluated on an arbitrary zero-and-one-sector distribution at ten sites, that constraint is $21(b-5/7)$ times the trace. All remaining terms besides the identity and the residual are nonnegative or zero. Hence $1+21\gamma(b-5/7)\le\epsilon$ and $b<709/1000$. The conditioning formula now gives $p_1<11344/12799$, so for each unit vector in (2) through thirty-two sites one has $\langle Q_n(3/8)\rangle>37/12799>1/350$.

## Postselection onto a product of local subspaces inside the zero and one sectors

Let $D$ project onto $U\otimes V$ and suppose $P_iP_jD=0$ for $i\ne j$. Write $H=D(\sum_i P_i)D$ on this product space and $d_0=\dim U\dim V$. Then
$$
    0\le H\le I,\qquad \|H^\Gamma\|_\infty\le 1/3,\qquad
    \operatorname{Tr}(H^2)\le d_0/9 .                                  \tag{4}
$$
To prove the second inequality conjugate the Bob space, writing $D'$ for its product projection after conjugation. For $|S|\ge2$, the compression $D'F_S D'$ of the product of swaps on $S$ vanishes by partial transposition of $D(\prod_{i\in S}P_i)D=0$. The two positive products $\prod_i(I\pm F_i)$ therefore compress to $I\pm D'(\sum_iF_i)D'$. Since $H^\Gamma=D'(\sum_iF_i)D'/3$, this proves (4), the last inequality following from invariance of the Hilbert–Schmidt norm under partial transpose.

In particular every vector $v$ in this rectangle satisfies $\langle H\rangle_v\le(\sum s_i)^2/3$, where $s_i$ are its Schmidt coefficients. Indeed the trace norm of the partial transpose of $vv^*$ is $(\sum s_i)^2$. Hence the one-success probability is at most $2/3$ for Schmidt rank at most two. This argument requires the whole product of subspaces to lie in the specified sectors.

For the original full-rank state $Z_n(p)$ with $p<1$, postselection by this same orthogonal projection produces a state proportional to $I+sH$ on the rectangle, with $s=9p/[n(1-p)]$. Its one-success probability is
$$
       \frac{h+s b}{1+s h},\qquad
       h=\operatorname{Tr}H/d_0,\quad b=\operatorname{Tr}(H^2)/d_0 .
$$
It cannot exceed $2/3$ when $s\le15$. Indeed $b\le\min(h,1/9)$ by (4), and $h\le1/3$ by the same inequality and Cauchy–Schwarz. At $s=15$ the desired inequality is $15 b\le 2/3+9h$, which follows on each side of $h=1/9$. At $s=0$ it follows from $h\le1/3$, and interpolation proves the claim. The constants are sharp for a single unrestricted pair with orthogonal product spectators. At $p=7/8$ this rules out using the one-success probability after any such projection as a certificate beyond four sites. For $n\ge21$ the conditional state is PPT as well, since $s\le3$ in (4).

## Exchange of positions within one party

At the fixed parameter $t=3/8$ there is also an all-length result without a restriction on the number of Bell successes. Partition the sites into $a$ pairs and $b$ triples. For each block choose either party, and on that party impose complete symmetry or complete antisymmetry within the block. Let $K$ be the resulting subspace. The two sides and the signs can be chosen independently on different blocks. Then
$$
      Q_n(3/8)|_K \succeq 32^{-a}512^{-b} I_K,\qquad n=2a+3b .
$$
This inequality holds at arbitrary Schmidt rank. In particular for every $n\ge2$ it applies when one party is in the symmetric power of its $n$ qutrits, while the opposite party has its whole Hilbert space.

It suffices to prove the bounds at two and three sites, since both the compression and the form factor over the chosen blocks. A [short rational calculation](../../code/scripts/check_qutrit_werner_exchange.py) verifies these two cases. On the selected party take as basis the unnormalized orbit sums of words with sorted letters $s$, inserting permutation signs for antisymmetry and omitting repeated letters in that case. On the other party take all words $b$. In this orthogonal basis the Gram matrix $G$ is diagonal with entries the orbit sizes. Applying $8I-3uu^*$ to one pair sends $|ij\rangle$ to $8|ij\rangle-3\delta_{ij}\sum_k|kk\rangle$. This formula builds every entry of the integer matrix $M$ of the tensor product. The difference of the two letter-count vectors is conserved. On each such block all pivots of $M-8^n\epsilon G$ are strictly positive by rational elimination, with $\epsilon=1/32$ or $1/512$ according as $n=2$ or $3$. The exchange of the two parties preserves the form.

For $n\ge5$, it already suffices that the range of a rank-at-most-two coefficient matrix be invariant under all permutations of the sites. Indeed the transpositions act on that range as unitary involutions. If one acts as a scalar, conjugacy shows that all act as the same scalar. Otherwise they all have distinct eigenvalues on a two-dimensional space. Two disjoint transpositions commute and hence have the same eigenlines. The graph of pairs joined when disjoint is connected for $n\ge5$, so the whole representation is diagonal in the same basis. Each line then has either trivial or alternating character. The alternating subspace vanishes for $n>3$ on qutrits. Thus the range lies in the symmetric power. The same argument applies to the range of the adjoint. A putative zero vector must therefore break this permutation invariance in both of its Schmidt spaces, although its twirled density matrix can be permutation invariant.

The dimension six of the symmetric two-site space is optimal for a positive compression on one party. In fact for every seven-dimensional $U\subset\mathbb C^3\otimes\mathbb C^3$ and every $1/3<t\le1/2$, the compression to $U\otimes B$ contains an eigenvector of eigenvalue $1-3t$ and Schmidt rank at most four.

To see this identify the two vectors spanning $U^\perp$ with matrices $D,E$. First suppose $D$ is invertible and $ED^{-1}$ has distinct eigenvalues. Take a rank-one spectral projection $S$ of $ED^{-1}$, allowing a nonorthogonal projection, and put $A=S-I/3$. Choose $B$ with $B^T=-D^{-1}AD$. Then $AD+DB^T=AE+EB^T=0$. The operator $T=A\otimes I+I\otimes B$ on the two sites annihilates $U^\perp$, so $T^*$ has range in $U$. Both $A$ and $B$ have trace zero. Consequently the vectorization of $T^*$ lies entirely in the sector with exactly one Bell success. The two eigenvalue multiplicities of $A$ are $1,2$, and $B$ is similar to $-A^T$. Diagonalizing both matrices shows $\operatorname{rank}T=1\cdot2+2\cdot1=4$. Finally such matrix pencils form a dense set, and a subsequence of the normalized vectors for approximating subspaces converges. The restriction on Schmidt rank and the one-success eigenspace are closed. This proves the assertion for every $U$.

## From a zero to a negative endpoint vector with prescribed Alice space

Let $U$ be a subspace on Alice's $n$ sites and let $\mu_U$ be the least eigenvalue of the compression of $Q_n(1/2)$ to $U\otimes B$. For every unit vector in this space,
$$
 \langle Q_n(3/8)\rangle
 \ge 4^{-n}+\mu_U\big[(21/20)^n-(3/10)^n\big]. 
$$
Indeed let $\Delta(X)=\operatorname{Tr}(X)I/3$ on a single Bob qutrit. Put $W=I-3P/2$. Then $(\mathrm{id}\otimes\Delta)W=5I/6$ and
$$
 I-9P/8=\big[\mathrm{id}_A\otimes(3\,\mathrm{id}_B/4+3\Delta/10)\big]W .
$$
Expand the tensor power of this map on Bob. Every unital summand commutes with the compression on Alice and preserves the bound by $\mu_U I$. For the term depolarizing all sites, the exact output is $(5/6)^n I$, with coefficient $(3/10)^n$. Summing proves the inequality.

In particular if a Schmidt-rank-two vector has zero or negative expectation at $3/8$, then some vector with the same allowed Alice space has endpoint expectation at most $-4^{-n}/[(21/20)^n-(3/10)^n]$. Interchanging the parties gives the corresponding assertion for the Bob space. Conversely endpoint positivity on $U\otimes B$ gives the strict interior lower bound $4^{-n}$ throughout that space. This applies at all lengths if one of Alice's Schmidt vectors, or any nonzero vector in their span, factors over blocks of one and two sites, by the [prescribed-vector endpoint theorem](qutrit-werner-schur.md). It also applies when that span meets the [tensor powers of the four-site singlet space](qutrit-werner-four-singlet-plane.md) at lengths divisible by four. Both statements allow the opposite Schmidt space to be arbitrary and simultaneous Bell successes to occur.

There is a quantitative conclusion for arbitrary ensembles, without any zero-expectation assumption. The expectation of $Q_n(1/2)$ in $Z_n(7/8)$ is $-(5/6)^{n-1}/3$, and the smallest eigenvalue of $Q_n(1/2)$ is $-1/2$. Consequently in any Schmidt-rank-at-most-two ensemble at least $(2/3)(5/6)^{n-1}$ of the weight must be on vectors with strictly negative endpoint expectation. Neither of their Schmidt spaces can satisfy one of the one-party endpoint positivity criteria above.

## Joint filters near the identity

For the dual filtering test at $t=3/8$, even two unrestricted joint local filters cannot decrease the swap energy in a neighborhood of the identity. This holds separately for each finite length. Write $G=\rho^{\otimes n}$, $f=-1/21$, and $K=\sum_i(F_i-fI)$. The sign of the filtered energy difference is the sign of
$$
   \operatorname{Tr}\big[K(A\otimes B)G(A\otimes B)^*\big].
$$
Its first variation vanishes. To compute the quadratic term set $A=I+\epsilon X$ and $B=I+\epsilon Y$. On each site use a Hermitian basis, orthogonal for $\operatorname{Tr}(S T)/3$, consisting of the identity and eight normalized traceless matrices. Cross terms between different tensor words vanish by the one-site trace identities. For a nonidentity word acting at $k$ sites let $x,y$ be the coefficients of $X,Y$ in that word. Its quadratic term is
$$
 k(d-f)(|x|^2+|y|^2)+2k g^{k-1}\Re\{ f(1-g)x\bar y+(d-fg)xy\},
 \qquad g=-1/7,\quad d=8/21.
$$
Indeed for each normalized traceless letter $S$ one has $\langle S_A S_B\rangle_\rho=g$ and $\langle F S_A S_B\rangle_\rho=d$. In the term with both variations on Alice, at a tested site $\langle S_A F S_A\rangle_\rho=d$; at all spectator sites $\langle S_A^2\rangle_\rho=1$. Varying Alice and Bob on opposite sides of $G$ gives the coefficient $f(1-g)$ at the tested site. Placing both on the same side gives $d-fg$. All other active sites contribute $g$. These identities follow from $F S_A F=S_B$ and the Werner density formula.

Here $f(1-g)<0$, $d-fg>0$, and the sum of their absolute values is $d-f$. For $k\ge2$ the quadratic term is bounded below by $k(d-f)(1-|g|^{k-1})(|x|^2+|y|^2)$. At $k=1$ its only null directions have $x=y$ purely imaginary. Together with scalar multiples of the identity these are precisely the tangents of the scalar rescalings and the simultaneous one-site unitary rotations on the two parties. The normalized energy is invariant under these transformations. Its Hessian is positive definite on a transverse slice at the identity, proving the local assertion.
