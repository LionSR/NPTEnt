# Vanishing double partial traces and a common three-dimensional span

Let $H=\bigotimes_{i=1}^n H_i$ be a product of finite-dimensional Hilbert spaces. For an operator $C$ on $H$ set
$$
       q_n(t,C)=\sum_{S\subseteq[n]}(-t)^{|S|}\|\operatorname{Tr}_S C\|_F^2.
$$
This is the quadratic form of the partially transposed Werner tensor power in vectorized coordinates. Suppose that $\operatorname{Tr}_{ij} C=0$ for all distinct $i,j$. All terms with $|S|\ge2$ then vanish. The condition is equivalent to zero probability for two simultaneous local Bell successes.

**Theorem.** Suppose $n\ge5$. If $C$ is Hermitian with at most one strictly positive or at most one strictly negative eigenvalue, then
$$
       \sum_{i=1}^n\|\operatorname{Tr}_i C\|_F^2\le\|C\|_F^2.              \tag{1}
$$
The same inequality holds for arbitrary complex $C$ with $\dim(\operatorname{ran} C+\operatorname{ran} C^*)\le3$. In either case $q_n(t,C)\ge(1-t)\|C\|_F^2$ for $t\ge0$. In particular the qutrit form at $t=3/8$ is bounded below by $5\|C\|_F^2/8$ uniformly in the length.

**Local representations.** A nonzero $C$ in the Hermitian assertion has zero trace. After a sign and rescaling, write
$$
      C=|u\rangle\langle u|-\sum_{k=1}^r|v_k\rangle\langle v_k|,\qquad \|u\|=1.
$$
For each two-site set $S$, equality of the complementary marginals gives operators $T_{S,k}$ on $H_S$ with
$$
       T_{S,k}u=v_k,qquad \sum_k T_{S,k}^* T_{S,k}=I .
$$
Indeed $u$ and $\sum_k v_k\otimes e_k$ purify the same marginal on $H_{S^c}$. The isometry between their Schmidt vectors extends from the support in $H_S$ to an isometry $H_S\to H_S\otimes\mathbb C^r$. Taking its components gives the stated operators.

Write $\rho_S=\operatorname{Tr}_{S^c}|u\rangle\langle u|$. A disjoint pair $T$ implements the same trace-preserving operation on $|u\rangle\langle u|$, with output $\sum_k|v_k\rangle\langle v_k|$. It leaves the marginal on $S$ fixed. Hence $\sum_k T_{S,k}\rho_S T_{S,k}^*=\rho_S$. All the $T_{S,k}$ preserve $\operatorname{ran}\rho_S$, on which $\rho_S$ is faithful.

For disjoint pairs $S,T$, operators on the two pairs commute, so
$$
 T_{S,k}T_{S,l}u=T_{T,l}T_{S,k}u=T_{T,l}T_{T,k}u .
$$
Thus each move from a pair to a disjoint pair reverses the order of the two indices. Every pair lies on an odd cycle of such moves as soon as $n\ge5$. On five sites one cycle is $12,34,15,23,45,12$; relabel the sites to begin at the desired pair. Returning to the initial pair gives $T_{S,k}T_{S,l}u=T_{S,l}T_{S,k}u$. The Schmidt decomposition of $u$ across $S:S^c$ implies that the restricted operators commute on $\operatorname{ran}\rho_S$.

On this support the operators are simultaneously unitarily diagonalizable. To see this, let $P$ project onto a common eigenline of the commuting operators. Relative to the line and its orthogonal complement, their matrices have the form $\left(\begin{smallmatrix}\lambda_k&b_k\\0&D_k\end{smallmatrix}\right)$. Trace preservation gives $\sum|\lambda_k|^2=1$ and $\sum\bar\lambda_k b_k=0$. Therefore $\sum T_{S,k}^* P T_{S,k}-P$ is positive with lower diagonal block $\sum b_k^*b_k$. Its trace against the faithful stationary state is zero, so all $b_k=0$. The orthogonal complement inherits a faithful stationary state from the corresponding diagonal block of $\rho_S$. Induction finishes the argument.

**A common orthogonal decomposition.** For each pair the joint spectral projections of its restricted operators are indexed by the tuple $\alpha=(\lambda_1,\ldots,\lambda_r)$ of eigenvalues. Given two disjoint pairs $S,T$ and a polynomial $f$ in the $r$ variables, one has $f(T_{S,1},\ldots,T_{S,r})u=f(T_{T,1},\ldots,T_{T,r})u$. This follows by transferring one factor at a time across the two commuting families. By finite polynomial interpolation on the union of their joint spectra it holds in particular for a joint spectral projection, including the value zero for a tuple absent on one pair. Any two pairs with a common site admit a third pair disjoint from both. Consequently all pairs give the same nonzero components $u_\alpha$ and
$$
      u=\sum_\alpha u_\alpha,qquad v_k=\sum_\alpha\alpha_k u_\alpha .
$$
The local supports of $u_\alpha$ and $u_\beta$ on every pair are orthogonal for $\alpha\ne\beta$. Also $\sum_k|\alpha_k|^2=1$ by trace preservation. It follows that $C$ is a sum of terms $c_{\alpha\beta}|u_\alpha\rangle\langle u_\beta|$ with $\alpha\ne\beta$.

For such a term $D=|x\rangle\langle y|$, the partial trace over any two sites is zero. If $F_i$ exchanges the two replicas at $i$, positivity of $\bigotimes_i(I-F_i)$ gives
$$
 0\le\langle x\otimes y,\bigotimes_i(I-F_i)(x\otimes y)\rangle
   =\|D\|_F^2-\sum_i\|\operatorname{Tr}_iD\|_F^2.
$$
Here the expectation of $\prod_{i\in S}F_i$ is $\|\operatorname{Tr}_S D\|_F^2$. For each fixed $i$ a pair disjoint from $i$ still distinguishes all $u_\alpha$ on the surviving sites. Thus the partial traces of the terms indexed by different ordered pairs $(\alpha,\beta)$ are Hilbert–Schmidt orthogonal. Summing the preceding bounds proves (1).

Finally, the Hermitian and skew-Hermitian parts $H=(C+C^*)/2$ and $K=(C-C^*)/(2i)$ of a matrix with combined span at most three are traceless Hermitian operators on that span. Each nonzero part has a positive or a negative spectral subspace of dimension one. Apply (1) to them and use $\|\operatorname{Tr}_S C\|_F^2=\|\operatorname{Tr}_S H\|_F^2+\|\operatorname{Tr}_S K\|_F^2$.

The constant in (1) is attained. Take product unit vectors $x,y$ that agree at one position and are orthogonal at every other position. Then $|x\rangle\langle y|+|y\rangle\langle x|$ has every double partial trace zero, and tracing out the one matching position preserves its squared norm.

## Four-dimensional combined spans

There are further conclusions without a bound on the combined dimension. Suppose $C=s_1u_1v_1^*-s_2u_2v_2^*$ is a singular decomposition with orthonormal left and right frames. If $\rho_{u_1,S}=\rho_{v_1,S}$ on each of three pairwise disjoint pairs $S$, inequality (1) still holds. If this equality holds on just two disjoint pairs, its right side may be replaced by $2\|C\|_F^2$.

For a good pair $S$, the trace norm of $\operatorname{Tr}_S(u_1v_1^*)$ is one. Indeed equality of the marginals gives a unitary $W$ on the complement carrying $u_1$ to $v_1$. Conversely the trace norm of a rank-one transition operator after partial trace is at most one, by the variational formula over unitaries on the complement. The zero double trace and $s_1\ge s_2$ now force $s_1=s_2$. The same maximizing $W$ takes $u_2$ to $v_2$, since the two partial transition operators agree with the indicated phase convention. Multiplying their common value on the right by $W$ shows that the complementary marginals of $u_1$ and $u_2$ agree. A unitary $U_S$ on $S$ therefore carries $u_1$ to $u_2$, and it also carries $v_1$ to $v_2$ because it commutes with $W$.

The unitaries on the disjoint good pairs commute. Each induces the same spectral decomposition on $u_1$ and, separately, on $v_1$, by polynomial interpolation. Thus $C$ is a sum of transitions $u_\alpha v_\beta^*$ with coefficient $s_1(1-\alpha\bar\beta)$ indexed by their common unit-circle labels. The partial traces of different transitions are orthogonal whenever a complete good pair survives. With three disjoint good pairs, tracing out any pair leaves one intact; hence every nonzero transition has zero double trace on every pair. The rank-one argument proving (1) applies. With only two disjoint good pairs $S,T$, split the positions into $S$ and $S^c$. A pair of sites in either group leaves an intact good pair in the other group. Apply the product-of-antisymmetrizers argument within each group and add the two bounds.

There is also a restriction on the local ranks of any putative rank-two example. For a two-site set $S$ let $r_U(S)$ be the dimension of the span of the supports, on the complementary sites, of all vectors in $U=\operatorname{ran} C$. Define $r_V(S)$ with $V=\operatorname{ran} C^*$. In qutrit dimension,
$$ r_U(S)+r_V(S)\le18. $$
Indeed each partial trace is the product of a matrix with $18$ columns and a matrix with $18$ rows, obtained by concatenating the two singular vectors' coefficient matrices across $S:S^c$. Their ranks are $r_U(S),r_V(S)$, and the product is zero.

If some $u\in U$ has full Schmidt rank $27$ across a particular triple $T$ and its complement, at least one of the three pairs $S\subset T$ satisfies $r_V(S)\le8$. Otherwise every such $S$ would have $r_U(S)\le9$. The single vector $u$ already uses all nine complementary directions for that pair. Every $w\in U$ could then be represented as $w=L_S u$ by an operator $L_S$ on $S$, for each of the three pairs in the triple. The full rank of $u$ on $T$ makes the three embedded operators on $T$ equal. The three pair algebras intersect only in the scalars, contradicting $\dim U=2$. In particular a rank-two matrix satisfying the double-trace conditions cannot have, on the same triple, a fully ranked vector in each Schmidt plane.

There is a direct quantitative test for cancellation in an arbitrary singular decomposition. Write $C=D_1+D_2$ with rank-one singular dyads, including their singular values. For every $|S|\ge2$ the hypothesis gives $\operatorname{Tr}_S D_1=-\operatorname{Tr}_S D_2$. Define the common value
$$
 h=\sum_{|S|\ge2}(-1)^{|S|}\|\operatorname{Tr}_S D_1\|_F^2
   =\sum_{|S|\ge2}(-1)^{|S|}\|\operatorname{Tr}_S D_2\|_F^2 .
$$
For each dyad the product-of-antisymmetrizers inequality above gives $\sum_i\|\operatorname{Tr}_i D_j\|_F^2\le\|D_j\|_F^2+h$. Adding and using $\|a+b\|^2\le2\|a\|^2+2\|b\|^2$ yields
$$
  q_n(3/8,C)\ge\tfrac14\|C\|_F^2-\tfrac32 h .
$$
In particular a nonpositive example on the zero-and-one-success subspace must satisfy $h\ge\|C\|_F^2/6$ in every singular decomposition. When the two dyads vanish individually after each double trace, one obtains the uniform lower bound $\|C\|_F^2/4$, with no assumption on either singular plane.
