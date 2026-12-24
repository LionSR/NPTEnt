# Tests for four copies with independent Schmidt planes

Put $\Phi=|\sum_{a=0}^{2}aa\rangle\langle\sum_{a=0}^{2}aa|$ and $Y_n(t)=(I-t\Phi)^{\otimes n}$. For a matrix $X$ of coefficients across the two parties write $q_n(X)=\langle\operatorname{vec}X,Y_n(1/2)\operatorname{vec}X\rangle$ and $T_S(X)=\|\operatorname{Tr}_S X\|_F^2$. The maps and inequalities below act on complex matrices.

## Symmetric partial traces distinguish the common-plane class

Set $n=4$, and let $\overline T_j$ denote the average of $T_S$ over $|S|=j$. If both the range and the adjoint range of $C$ lie in one two-dimensional subspace, then
$$
 |\overline T_1(C)-\overline T_3(C)|\le\tfrac12\|C\|_F^2. \tag{1}
$$
This holds in every local dimension. First take $C$ Hermitian, with spectral decomposition $s|a\rangle\langle a|+t|b\rangle\langle b|$ for orthonormal $a,b$ and real $s,t$ (a zero eigenvalue is allowed). Set $c_S=\operatorname{Tr}(\rho_{a,S}\rho_{b,S})$. Purity is unchanged on exchanging the two sides of a pure state, whence $T_S-T_{S^c}=2st(c_{S^c}-c_S)$. In $a\otimes b$ measure the four commuting local swaps. If exactly $j$ outcomes have sign $-1$, the mean singleton sign is $1-j/2$, and the sign of the total swap is $(-1)^j$. Therefore $\overline c_1-\overline c_3=\Pr(j=1)-\Pr(j=3)$, which has absolute value at most $1/2$ because $\langle a,b\rangle=0$ makes the total odd probability $1/2$. Equation (1) follows from $2|st|\le s^2+t^2$. For $C=H+iK$ both Hermitian parts are supported on the same plane, and $T_S(C)=T_S(H)+T_S(K)$ for every $S$, including the empty set.

Let $P_2=|0\rangle\langle0|+|1\rangle\langle1|$ and take
$$
 X=(P_2/\sqrt2)\otimes|0\rangle\langle1|\otimes|0\rangle\langle1|\otimes|0\rangle\langle0|.
$$
This rank-two matrix has Frobenius norm one. Its singleton partial traces have squared norms $2,0,0,1$, and its three-site partial traces all vanish. Thus $\overline T_1-\overline T_3=3/4$, violating (1). The factor $P_2$ gives $q_4(X)=0$. Since $\overline T_j$ is an independent-local-unitary and site-permutation invariant expectation of the coefficient vector, the symmetric partial-trace profile of $X$ does not belong to the closed convex hull of the profiles of common-plane matrices. The strict gap persists under small perturbations. The local-positivity theorem at a one-site Bell equality, applied using three-copy undistillability, gives a neighborhood of this particular $X$ in the rank-two variety on which $q_4$ is nonnegative.

## Polarization in a three-dimensional combined span

The four-copy common-plane theorem implies $q_4(X)\ge0$ for
$$
 X=|u\rangle\langle v|+|w\rangle\langle u|
$$
with arbitrary $u,v,w$. Each of $X+X^*$ and $iX-iX^*$ is Hermitian of rank at most two, and their form values sum to $4q_4(X)$ by Hermiticity preservation of the form. More generally the same argument applies when the combined range and adjoint range have dimension three and $\det(aX+bX^*)$ on that space vanishes identically. For rank two the condition is $\langle v_0,Xu_0\rangle=0$, where $u_0$ and $v_0$ span the respective kernels of $X^*$ and $X$ there. Indeed the coefficients of $a^3,b^3$ vanish, and those of $a^2b,ab^2$ are conjugate. The first is $\operatorname{Tr}(\operatorname{adj}(X)X^*)$ with $\operatorname{adj}(X)$ a nonzero multiple of $|v_0\rangle\langle u_0|$. If the combined span has dimension four then every rotated Hermitian part has rank four. Writing $X=USV^*$ in singular frames shows this by congruence using the four independent columns of $[U,V]$.

## A local slice criterion

Choose a site and write its matrix slices on the other three sites as $X_{ij}$. Define $T(C)=\sum C_{ij}X_{ij}$ on $3$-by-$3$ coefficient matrices, and put $L=(\ker T)^\perp$ for the Hilbert--Schmidt product. A sufficient condition for $q_4(X)\ge0$ for any rank-two $X$ is
$$
                    \|\Pi_L I_3\|_F^2\le2. \tag{2}
$$
To see this, let $G$ be the Gram matrix of the $X_{ij}$ for the polarized three-copy form. The matrix $G$ is block-positive on two qutrits. Indeed contraction against a product of two local covectors produces a three-copy matrix of rank at most two. Furthermore $q_4(X)=\operatorname{Tr}G-\langle I_3,G I_3\rangle/2$. Inside the second term $I_3$ may be replaced by $D=\Pi_L I_3$. The operator $I-|\operatorname{vec}D\rangle\langle\operatorname{vec}D|/2$ is separable under (2). For a normalized Schmidt vector $\sum_i s_i|ii\rangle$, write the complement of its projector as the sum, over $i<j$, of the projector on $s_j|ii\rangle-s_i|jj\rangle$ plus $s_i s_j(|ij\rangle\langle ij|+|ji\rangle\langle ji|)$, and add the remaining nonnegative off-diagonal basis projectors. Each indicated summand has positive partial transpose on a two-by-two space and is separable. This proves (2). If it fails, the restriction to $L$ of $I-|I_3\rangle\langle I_3|/2$ has a negative eigenvalue. Thus block positivity and the support $L$ of $G$, taken by themselves, characterize exactly this test.

## What a transfer from three copies would require

No pair of global linear maps on the two parties, into three sites of any local dimensions, realizes $Y_4(1/2)$ as a nonzero positive multiple of the pullback of $Y_3(1/2)$. On rank-one inputs $|a\rangle\langle b|$ of unit norm the three-copy form lies in $[1/8,7/4]$. The lower bound is the minimum eigenvalue of $(I-F/2)^{\otimes3}$, where $F$ exchanges the two local systems. The upper bound follows by discarding the negative terms in the partial-trace formula; each of its three positive two-site overlap terms is at most $1/4$.

Take $x=|0000\rangle$, $y=|1111\rangle$. For $(s,t)=(x,x),(y,y)$, the four-copy form on $|s\rangle\langle t|$ equals $1/16$, and on the two crossed pairs it equals one. If $q_3(A\, \cdot \, B^*)=c q_4$ with $c>0$, the two products $\|As\|^2\|Bt\|^2$ are at most $c/2$ on the aligned pairs, and at least $4c/7$ on the crossed pairs. Multiplying the two aligned products gives exactly the same number as multiplying the crossed products. This contradicts $4/7>1/2$.

The polynomial inequality that the crossed product of expectations is at most $14^2$ times the aligned product holds on every individual pullback and passes to its limits. The four-copy form has ratio $16^2$. By the exposed-ray characterization of the endpoint form in the qutrit Werner boundary note, the normalized endpoint is an extreme point of the trace-normalized compact slice of the two-block-positive cone. Thus it is even outside the closed convex hull of the normalized individual pullbacks, including pullbacks from arbitrary source dimensions.

## Isometric dilations and unequal planes

Let $X=sUV^*$ with orthonormal two-column frames $U,V$, equal singular values $s>0$, and distinct range and adjoint range. There is no trace-preserving completely positive map $\mathcal E:M_2\to M_H$ and matrix $M$ with $\mathcal E(M)=X$ and $\|M\|_F\le\|X\|_F$. Indeed
$$
 2s=\|X\|_1\le\|M\|_1\le\sqrt2\|M\|_F\le2s ,
$$
so that $M=sW$ for a unitary $W$. Write $A=\mathcal E(I)$ and $B=\mathcal E(W)$, giving a positive block matrix with both diagonal entries $A$ and off-diagonal entry $B$. Since $\|B\|_1=\operatorname{Tr}A$, extend the polar part of $B$ to a unitary $Z$. The trace of the compression of the block matrix to vectors $(Zz,-z)$ is zero. Positivity forces all such vectors into the kernel, yielding $AZ=B=ZA$. Hence $|B|=|B^*|=A$, contradicting the unequal supports. In particular an arbitrary common-plane isometric dilation followed by tracing out ancillary spaces cannot preserve all the partial-trace norms of these inputs.

## A four-qutrit bound away from balanced singular values

In the qutrit case let $t_0=4979/10000$ and $\delta=2294/10^8$, so the certified four-copy inequality at $t_0$ gives expectation at least $\delta$ on normalized vectors of Schmidt rank at most two. For $\ell=63/14937$, the five eigenvalues indexed by the number of Bell factors give
$$
 Y_4(1/2)\succeq(1+\ell)Y_4(t_0)-\ell I.
$$
Indeed the comparison is $(-1/2)^j\ge(1+\ell)(-4937/10000)^j-\ell$, $j=0,\dots,4$, with equality for $j=0,1$. Set $\epsilon=\ell-(1+\ell)\delta$. The compression to the span of any two Schmidt product vectors, with diagonal entries $a,b$ and off-diagonal entry $c$, therefore has $|c|^2\le(a+\epsilon)(b+\epsilon)$. Both diagonal entries lie in $[1/16,1]$ by the partial-transpose lower bound and the qutrit operator norm. For singular values $s_1\ge s_2$, it follows that $q_4(X)\ge0$ whenever
$$
 \frac{s_2}{s_1}\le
 \sqrt{(1/16+\epsilon)(1+\epsilon)}-\sqrt{\epsilon(1+1/16+\epsilon)}
 =0.19190294\ldots .
$$
In fact, in this range $s_1\sqrt{a+\epsilon}-s_2\sqrt{b+\epsilon}\ge s_1\sqrt{1/16+\epsilon}-s_2\sqrt{1+\epsilon}\ge0$. Taking the square and subtracting $\epsilon(s_1^2+s_2^2)$ gives the claimed bound. The numerical threshold uses the qutrit certificate and is independent of the two Schmidt planes.

## A one-party test using local marginals

Let $L$ be any subspace on Alice, with orthogonal projection $D$. For four qutrits one has the operator inequality on $L\otimes B$
$$
 Q_4(1/2)\big|_{L\otimes B}\succeq
 \left(1-\tfrac12\sum_{i=1}^4\big\|\operatorname{Tr}_i D\big\|_\infty\right) I .
$$
Indeed $Q_4(1/2)\succeq I-\tfrac32\sum_i P_i$, as follows by evaluating at each joint eigenvalue of the Bell projections. For an isometric embedding $V$ of $L$, the map $(\langle u_3|_{A_iB_i})(V\otimes I_{B_i})$ times its adjoint is $\operatorname{Tr}_i D$ on the remaining Alice sites. Its squared norm is therefore $\|\operatorname{Tr}_i D\|_\infty$.

If every unit vector of $L$ has marginal $I/3$ on each single site, polarization gives $V^*(O_i\otimes I)V=(\operatorname{Tr}O_i/3)I$ for every one-site operator $O_i$. Thus each compressed Bell projector equals $I/9$ and the lower bound improves to $I/3$. This allows any logical dimension and the whole Bob space. For example the two commuting qutrit Pauli operators $X^{\otimes4}$ and $Z\otimes Z\otimes Z^{-1}\otimes Z^{-1}$ have a common $+1$ space of dimension nine. Every nonidentity one-site Pauli fails to commute with one of the two operators and has zero compression. The result applies to this code and to independent tensor products of such codes on disjoint groups of four sites. The latter assertion follows by tensoring positive compressions.
