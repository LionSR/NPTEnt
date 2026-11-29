# A weighted Schwarz inequality for the Werner map

For $d\ge2$ let $\Phi(X)=2\operatorname{Tr}(X)I-X$ on $M_d$. The normalization of $\Phi$ is immaterial for the weighted inequality below. The qutrit Werner endpoint is $n$-copy undistillable if and only if $\Phi^{\otimes n}$ is two-positive. For a positive definite $D$, the corresponding Schwarz inequality for a map $\Lambda$ is
$$
 \Lambda(Y^*D^{-1}Y)\succeq
 \Lambda(Y)^*\Lambda(D)^{-1}\Lambda(Y).                         \tag{1}
$$
Testing (1) for all $Y$ and all $D>0$ is equivalent to two-positivity by the Schur complement and continuity. All the inverses on the output side exist for the maps considered here.

**Proposition.** For every $n$, inequality (1) holds for $\Phi^{\otimes n}$ whenever $D$ is separable across the $n$ input factors. The matrix $Y$ is arbitrary. The input dimensions may differ.

Here is a single-site matrix inequality that persists under tensor products. For an anchor $C\ne0$ put $D_C=\Phi(C^*C)$. Define block matrices $A,B$ with blocks indexed by matrix units $X,Z$, in that order, by
$$
 A_{X,Z}=\Phi(Z^*X),\qquad
 B_{X,Z}=\Phi(Z^*C)D_C^{-1}\Phi(C^*X).
$$
Then $-A\preceq B\preceq A$. Indeed, left and right unitary changes in $C$ give unitary changes of the block basis and output, by unitary covariance of $\Phi$. Normalize $C$ to be diagonal with entries $c_i\ge0$ and $\sum_i c_i^2=1$. On basis vectors $|i,j,k\rangle$, the first two indices label $X=E_{ij}$ and the last is an output index. Let $F$ exchange the last two indices, $d_i=2-c_i^2$, $b_i=c_i^2/d_i$ and let $D_b$ act as $b_i$ on the first index. Write
$$
 Ue_l=\sum_i c_i |i,i,l\rangle,\qquad
 Ve_l=\sum_i (c_i/d_i)|i,l,i\rangle.
$$
Direct multiplication of matrix units gives
$$
 A=2I-F,\qquad
 B=D_bF+4U D_C^{-1}U^*-2(UV^*+VU^*).
$$
The spans of $|i,i,l\rangle,|i,l,i\rangle$ with $l$ fixed are orthogonal, and each reduces both matrices. Outside their sum there is only the term $D_bF$, for which the assertion is immediate.

For the upper bound first suppose at least two $c_i$ are nonzero. The matrix $A-D_bF$ is strictly positive. On the $l$-th space the remaining correction to $A-B$ has at most one negative eigenvalue, since its form vanishes on the hyperplane perpendicular to $Ue_l$. Thus $A-B$ is strictly positive on that hyperplane. It also kills $Ue_l$, as is seen by summing its blocks against the coefficients of $C$. This proves $A-B\succeq0$. Continuity gives the rank-one case.

For the lower bound put $u_l=Ue_l$, $v_l=Ve_l$. Completing the square reduces $A+B\succeq0$ on this space to
$$
 d_l\langle v_l,(A+D_bF)^{-1}v_l\rangle\le1.
$$
The inverse is taken on blocks of size at most two, since $A+D_bF=2I-(I-D_b)F$. Writing $x_i=c_i^2$ gives the left side exactly as
$$
 \frac{x_l}{2}+(2-x_l)\sum_{i\ne l}\frac{x_i}{2(3-2x_i)}
 \ \le\ \frac{x_l+(2-x_l)(1-x_l)}2\ \le\ 1.
$$
This proves both order inequalities in every dimension.

For a product anchor and a tensor product of the maps, the two block matrices are the tensor products of the corresponding one-site matrices, after reordering tensor factors. The order interval is preserved because each $A^{-1/2}BA^{-1/2}$ is a Hermitian contraction. Compressing $A-B$ against coefficients of a single arbitrary matrix $X$ gives
$$
 \Lambda(X^*X)\succeq\Lambda(X^*C)\Lambda(C^*C)^{-1}\Lambda(C^*X).
$$
For invertible $C$ take $X=C^{-*}Y$ to obtain (1) with $D=C^*C$. If $D=\sum_j D_j$ is a sum of positive definite product matrices, set $Y_j=D_jD^{-1}Y$. Then $\sum_jY_j=Y$ and $\sum_jY_j^*D_j^{-1}Y_j=Y^*D^{-1}Y$. Sum the positive two-by-two output blocks for the $D_j,Y_j$ and take their Schur complement. Approximation by positive definite product summands covers every positive definite separable $D$.

## The unweighted test

A distinction already arises when the anchor is restricted to the identity. Put $\Psi_t(X)=(\operatorname{Tr}(X)I-tX)/(d-t)$ and form $A,B$ with $C=I$. For $0\le t<1$ let $F$ be as above, $Ue_l=\sum_i|i,i,l\rangle$ and $V=FU$. Then
$$
 A=(I-tF)/(d-t),\qquad
 B=\big(UU^*-t(VU^*+UV^*)+t^2F\big)/(d-t)^2 .
$$
On the orthogonal complement of $\operatorname{ran} U+\operatorname{ran} V$ the generalized eigenvalues are $t^2/((d-t)(1-t))$ and $-t^2/((d-t)(1+t))$ when the respective flip eigenspaces occur. On $\operatorname{span}(Ue_l,Ve_l)$ one has $BUe_l=AUe_l$, and the ratio of the determinants is $-t^2/(1-t^2)$, using $U^*U=dI$ and $U^*V=I$. In particular $-A\preceq B\preceq A$ both at $d=3,t=1/2$ and at $d=3,t=3/5$. All tensor powers at either parameter satisfy ordinary unital Schwarz. At the latter parameter the Choi matrix is already negative on a Schmidt-rank-two vector in one copy, since $1-2t<0$. The entangled anchors in (1) are the remaining issue for the endpoint.
