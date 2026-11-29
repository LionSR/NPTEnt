# Compressions of tensor powers of the qutrit Werner operator

Let $u=\sum_{j=0}^2|jj\rangle$ and $Y_n(t)=(I-tuu^*)^{\otimes n}$, with Alice's factors grouped together. The Werner endpoint is $t=1/2$. The all-copy question asks whether the compression of $Y_n(1/2)$ to $L\otimes B^n$ is positive for every two-dimensional Alice space $L$. The coordinate and random-subspace criteria allow larger Alice spaces with unrestricted Bob. The final occupation estimate treats coherent subspaces on both parties.

## A distance matrix for a subspace spanned by words

Let $C\subset\{0,1,2\}^n$, and let $H_C$ have orthonormal basis the words in $C$. Write $d(x,y)$ for Hamming distance. For $0\le t<1$, set $r=t/(1-t)$ and
$$
                K_C(x,y)=(-r)^{d(x,y)},\qquad x,y\in C .
$$

**Proposition.** The following are equivalent.

1. The compression of $Y_n(t)$ to $H_C\otimes B^n$ is positive semidefinite.
2. The same compression is separable across Alice and Bob.
3. The matrix $K_C$ is positive semidefinite.

Indeed, on the span of $|x\rangle_A|x\rangle_B$, $x\in C$, the compression is $(1-t)^nK_C$. For the converse put
$$
 Z=(1-t)uu^*+\sum_{i\ne j}|ij\rangle\langle ij| .
$$
This operator is separable. If $v=\sum_j e^{i\theta_j}|j\rangle$ with independent uniform phases, then the average of $vv^*\otimes\bar v v^T$ is $uu^*+\sum_{i\ne j}|ij\rangle\langle ij|$. Add the remaining diagonal terms with coefficient $t$. The entries of the compressed $Y_n(t)$ are obtained from the compressed $Z^{\otimes n}$ by multiplying the Alice $(x,y)$-block by $K_C(x,y)$. Each off-diagonal local entry on Alice changes the coefficient $1-t$ to $-t$. A Gram decomposition of $K_C$ implements this entrywise multiplication by diagonal Kraus operators on Alice. It therefore preserves separability.

At the endpoint the test has a combinatorial form. Positivity of a matrix with unit diagonal and entries in $\{1,-1\}$ means that its unit Gram vectors all lie on the same line. Thus $K_C\succeq0$ precisely when, in every triple of words from $C$, the number of coordinates displaying all three letters is even. Indeed the parity of that count is the parity of the sum of the three pairwise distances. Taking one word as origin then writes the signs as $K_C(x,y)=s_xs_y$. This condition is exact for positivity of the full coordinate compression. Failure gives a negative direction involving three matched words and by itself says nothing about two-copy or many-copy distillation.

For a ternary linear code with full-row-rank generator matrix, the test says that each nonzero projective column occurs with even multiplicity. In fact triangle parity makes $x\mapsto d(0,x)\bmod 2$ additive on the code, hence zero. Conversely an even-weight code passes the triangle test. Index the nonzero projective columns by points of $\mathbf P^{k-1}(\mathbb F_3)$, where $k\ge1$ is the code dimension. The incidence matrix $A_{xg}=\mathbf1_{x\cdot g\ne0}$ sends their multiplicities to the word weights modulo two. Its diagonal row inner products are $3^{k-1}$ and its off-diagonal row inner products, when $k\ge2$, are $2\cdot3^{k-2}$. It is therefore invertible over $\mathbb F_2$. Zero columns have no effect.

More generally, delete $m$ coordinates from $C$. If the remaining projected words pass the triangle test, the endpoint inequality holds for every Schmidt-rank-two vector whose Alice support lies in $H_C$, provided the unrestricted $m$-copy endpoint inequality holds. Compress the remaining factors to their coordinate span and decompose their separable operator into product projectors. The local contractions leave Schmidt rank at most two on the $m$ factors. In particular $m\le3$ is allowed by the known finite-copy results. Each site can use its own orthonormal basis, accompanied by its conjugate on Bob. [Three-copy inequality](https://hexagonmath.org/pdf/2611.00464v1)

## A qubit delocalized over any number of qutrits

At every site distinguish a vacuum $|0\rangle$ from a two-dimensional excited space. For $p_i>0$ with $\sum_i p_i=1$, encode a qubit by
$$
 V|r\rangle=\sum_{i=1}^n \sqrt{p_i}\,
 |0\cdots 0\, r_i\,0\cdots0\rangle,\qquad r=1,2.
$$
Each site's pair of excited vectors can be independently rotated. For $n\ge2$ and $\max p_i\le2\min p_i$, the compression of $(2I-uu^*)^{\otimes n}$ to this plane and arbitrary Bob is positive. In particular the equally weighted code works at every length, even though its one-site supports are three-dimensional.

To verify this, remove the spectator vacuum block $2I-|0\rangle\langle0|$ at each Bob site by congruence with its inverse square root. In the two-dimensional logical space $R$ put $|\Omega_i\rangle=\sum_{r=1}^2 |r\rangle_R|r\rangle_i$, write $P_{0,i}$ for the vacuum projection, and define $T_i=|0\rangle_i\langle\Omega_i|$ from $R\otimes B^n$ to $B^n$. The conjugated compression is
$$
 I+\sum_i p_i P_{0,i}
   -\sum_i p_i |\Omega_i\rangle\langle\Omega_i|
   +\tfrac12\left(\sum_i\sqrt{p_i}T_i\right)^*
             \left(\sum_i\sqrt{p_i}T_i\right).
$$
Identity factors are suppressed. The formula follows by contracting the two distinct excited sites in an off-diagonal matrix entry. Each contributes a minus sign and a factor $1/\sqrt2$; the same-site contraction gives $(I+P_{0,i})\delta_{rs}-|r\rangle\langle s|_i/2$.

The first three terms preserve the set $S$ of occupied Bob sites. On this subspace,
$$
 \left\|\sum_{i\in S}p_i|\Omega_i\rangle\langle\Omega_i|\right\|
 \le \sum_{i\in S}p_i+\max_{i\in S}p_i
$$
when $S$ is nonempty. Indeed the Gram matrix of the embeddings $x\mapsto|\Omega_i\rangle x$ has diagonal blocks $2I$ and off-diagonal blocks of norm one, since contracting two different unnormalized Bell pairs merely relabels the free qubit. Its weighted norm is bounded by that of the scalar Gram majorant $\operatorname{diag}(p_i)+(\sqrt{p_ip_j})_{i,j\in S}$. Thus the first three terms alone are positive on every proper $S$, since $2\sum_{i\notin S}p_i\ge\max_{i\in S}p_i$. The last term preserves total occupation number. At full occupation, removal at different sites has orthogonal ranges, so this term restores half the negative sum. Each Bell projector has norm two, and positivity follows there as well. For equal weights the conjugated compression has lower bound $\min\{1/n,(1-1/n)/2\}$, using the same Gram majorant at full occupation.

## Random Alice subspaces

The unrestricted problem concerns the worst two-dimensional plane. The following calculation gives a different answer to the question of how much of a typical Alice space can be kept with *full* positivity. Let $D=3^n$ and choose a Haar-random $r$-dimensional subspace of $\mathbb C^D$. With probability tending to one as $n\to\infty$ the following assertions hold.

* If $\limsup r^{1/n}<25/11$, the full compression is positive definite.
* If $\liminf r^{1/n}>25/11$, the compression has a negative eigenvalue.
* If $\limsup r^{1/n}<(25/11)^{1/3}$, the compression is separable.

A negative eigenvector in a large random subspace need not have Schmidt rank two.

**Upper estimate for the fluctuations.** Let $G$ be a $D$-by-$r$ standard complex Gaussian matrix, $Y=(2I-uu^*)^{\otimes n}$, and set
$$
 J=(G^*\otimes I)Y(G\otimes I),\qquad F=J-5^n I .
$$
The range of $G$ is Haar-distributed, and congruence on Alice does not change the claims. The centering follows from $\operatorname{Tr}_A(2I-uu^*)=5I$. Write $Y_{ij}$ for Alice's blocks. For any fixed $p\ge1$,
$$
 \big(\mathbb E\|F\|^p\big)^{1/p}
 \ \le C_p(1+n)\max\{\sqrt r\,11^{n/2},\,r2^n,\,3^n\}.                 \tag{1}
$$
Here and below the norm without a subscript is the operator norm. To see (1), subtract an independent copy of $J$ before taking the moment, using Jensen's inequality. Rotating the two Gaussian matrices to their sum and difference divided by $\sqrt2$ expresses the difference as $K+K^*$, with $K=(G_1^*\otimes I)Y(G_2\otimes I)$ and $G_1,G_2$ independent. Its coefficients are
$$
 M_{i\alpha,j\beta}=E_{\alpha\beta}\otimes Y_{ij}.
$$
The rectangular matrix Gaussian inequality bounds a Gaussian series in $L^p$ operator norm by $C\sqrt{p+\log(d_1+d_2)}$ times the larger norm of its coefficient row and column. Apply it conditionally on $G_1$, then to both resulting Gaussian block rows and columns. All matrix dimensions have logarithm $O(1+n)$ since $r\le D$. The four variance norms are the two square roots of the row and column sums of squares and the norms of the two block arrays $[M_{i\alpha,j\beta}]$ and $[M_{j\beta,i\alpha}]$. The first two are $\sqrt r\,11^{n/2}$, since $\operatorname{Tr}_A Y^2=11^n I$. Up to factor order the latter arrays are $uu^*_{(r)}\otimes Y$ and $F_{(r)}\otimes Y^{\Gamma_A}$, with $uu^*_{(r)}$ the unnormalized maximally entangled projector in dimension $r$ and $F_{(r)}$ the swap. Their norms are $r2^n$ and $3^n$. This proves (1). [Tropp, Theorem 1.5](https://arxiv.org/pdf/1004.4389)

Below the first threshold (1) gives $\|F\|/5^n\to0$ in probability. Below the third it also gives $(2r+1)\|F\|/5^n\to0$. To see separability in the latter case, write $J_x=\langle x|J|x\rangle$ for a unit Alice vector. The second moment of a random pure state gives
$$
 J=r\int |x\rangle\langle x|\otimes\big((r+1)J_x-\operatorname{Tr}_A J\big)\,dx .
$$
The second factor is positive when $(2r+1)\|F\|\le5^n$.

**Lower estimate.** By nesting random subspaces, it suffices to take $r=\lfloor c^n\rfloor$ for $25/11<c<11/4$. Set $\sigma=\sqrt r\,11^{n/2}$ and let $\operatorname{tr}$ denote trace divided by $rD$. Wick's formula gives
$$
 \mathbb E\operatorname{Tr}F^2=r^2\,33^n,\qquad
 \mathbb E\operatorname{Tr}F^3=r\,87^n+r^3\,63^n .
$$
For example, in a cyclic trace of order $j$ center each Gaussian pair, so only derangements $\pi$ of the $j$ positions contribute. Pair the conjugated Gaussian at position $l$ to the unconjugated one at $\pi(l)$. With $\gamma=(1\,2\,\dots\,j)$ the logical indices give $r^{\#\mathrm{cycles}(\gamma\pi)}$. The physical contribution is the $n$-th power of $\sum_{a,b}\prod_l (2I-uu^*)_{a_l b_l,\,a_{\pi^{-1}(l)} b_{\gamma(l)}}$, with all indices from one to three. For $j=2$ this is $\operatorname{Tr}(2I-uu^*)^2=33$. The two three-cycles give $\operatorname{Tr}(2I-F_{(3)})^3=87$ and $\operatorname{Tr}(2I-uu^*)^3=63$, respectively.

The normalized moments of $F/\sigma$ of orders one, two and three thus have expectations tending respectively to $0,1,0$. In the cubic moment the terms are $r^{1/2}(21/11^{3/2})^n$ and $r^{-3/2}(29/11^{3/2})^n$. They concentrate at these expectations. Indeed the gradient norm of $\operatorname{tr}(F/\sigma)^j$, for the Frobenius metric on $G$, is at most
$$
 (2j/\sigma)\,\|Y\|\,\|G\|\,\|F/\sigma\|^{j-1}.
$$
Gaussian Poincaré and Cauchy–Schwarz now suffice. The fixed moments of $\|G\|$ are bounded in $L^p$ by $C_p\sqrt{D(1+n)}$ by the same rectangular Gaussian estimate, and (1) bounds those of $\|F/\sigma\|$ by $C_p(1+n)$ in the chosen range. The resulting variance bound tends to zero because $2^n\sqrt D/\sigma=(12/11)^{n/2}/\sqrt r$. As $5^n/\sigma\to0$, the same limiting moments hold for $J/\sigma$. For a positive matrix $T$, Cauchy–Schwarz gives $(\operatorname{tr}T^2)^2\le\operatorname{tr}T\,\operatorname{tr}T^3$. The limiting moments violate this inequality. Thus the probability of positivity tends to zero, as claimed.

## One excitation on Alice and a prescribed occupation on Bob

At each physical site distinguish one vacuum level from its orthogonal complement. Allow Alice the entire subspace with exactly one excited site, and allow Bob arbitrary superpositions of words with at most two excited sites. Then the endpoint inequality holds for every vector of Schmidt rank at most two in the resulting space, for any number of copies. Each party can use the full local dimension at every site. In fact this assertion holds in every local dimension, with the same unnormalized factor $2I-uu^*$.

To prove it, put $C_{i\alpha}=|\alpha\rangle\langle0|_i$ for each excited color $\alpha$ and $D_i=2I-|0\rangle\langle0|_i$. Conjugate the compressed form on Bob by $\bigotimes_i D_i^{-1/2}$. The resulting operator $J$ has Alice blocks
$$
 J_{i\alpha,j\beta}
   =\delta_{ij}\big(\delta_{\alpha\beta}(I+P_{0,i})
                 -|\alpha\rangle\langle\beta|_i\big)
      +\tfrac12 C_{i\alpha}C_{j\beta}^* .
$$
Indeed distinct active sites each furnish a negative matrix unit with coefficient $1/\sqrt2$. For equal sites the second term restores half the subtracted matrix unit. The operator preserves Bob's number $\ell$ of occupied sites. Projecting on any such number is local on Bob and preserves the rank bound.

Write $X$ for the coefficient matrix in one number sector, $X_{i,S}$ for its block with Alice excited at $i$ and Bob occupied exactly on $S$, $|S|=\ell$. For $i\notin T$ let $v_{i,T}$ be the vector on the excited color spaces in $T$ obtained from $X_{i,T\cup\{i\}}$ by contracting the two colors at $i$ against the unnormalized maximally entangled vector. The displayed formula gives
$$
 \langle X,JX\rangle
  =\sum_{i,S}(1+\mathbf1_{i\notin S})\|X_{i,S}\|_F^2
   -\sum_{|T|=\ell-1}\left(\sum_{i\notin T}\|v_{i,T}\|^2
                    -\tfrac12\left\|\sum_{i\notin T}v_{i,T}\right\|^2\right).
$$
Suppose first that $\ell\ge1$. Let $X_T$ retain the rows $i\notin T$ and the columns with occupation $T\cup\{j\}$, $j\notin T$. Then
$$
 \sum_{i\notin T}\|v_{i,T}\|\le\|X_T\|_1 .
$$
Indeed in the diagonal block $i,j=i$ of a dual test, identify the two color spaces at $i$ and contract the remaining colors on $T$ against the unit vector in the direction of $v_{i,T}$. Choose zero if this vector vanishes. These tests have norm at most one and act on mutually orthogonal row and column spaces. Trace-norm duality gives the bound. For any vectors $v_i$ one has
$$
 2\sum_i\|v_i\|^2-\left\|\sum_i v_i\right\|^2
         \le\left(\sum_i\|v_i\|\right)^2
$$
by pairwise Cauchy–Schwarz. Each submatrix $X_T$ has rank at most two, so that $\|X_T\|_1^2=2\|X_T\|_F^2-(\sigma_1(X_T)-\sigma_2(X_T))^2$, allowing zero singular values. In the sum of the squared Frobenius norms a block $X_{i,S}$ occurs once if $i\in S$ and $\ell$ times otherwise. Consequently
$$
 \langle X,JX\rangle\ge
 (2-\ell)\sum_{i\notin S}\|X_{i,S}\|_F^2
 +\tfrac12\sum_{|T|=\ell-1}(\sigma_1(X_T)-\sigma_2(X_T))^2 .
$$
This is nonnegative for $\ell=1,2$ and also for $\ell=n$. For $\ell=0$ the operator is $2I$. This proves the assertion.

More generally, let Bob's allowed occupied sets of size $\ell$ form a family $\mathcal F$. For each $T$ retain only rows and columns indexed by $j\notin T$ with $T\cup\{j\}\in\mathcal F$ in the definition of $X_T$. The same proof works. A block with $i\notin S$ now occurs
$$
 m_{i,S}=\#\{j\in S:(S\setminus\{j\})\cup\{i\}\in\mathcal F\}
$$
times, so its coefficient in the lower bound is $2-m_{i,S}$. Thus the inequality holds if every allowed $S$ admits at most two such replacements for each $i$ outside it. For example, if the occupied sets choose one site from each cell of a fixed partition, there is at most one replacement. Different number sectors can again be superposed freely.
