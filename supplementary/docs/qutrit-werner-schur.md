# A Schur complement for a prescribed local vector

Let $u=\sum_{i=0}^2|ii\rangle$, $W=2I-|u\rangle\langle u|$, and $R=2I-F$, where $F$ is the swap. Write $Y_n=W^{\otimes n}$ and $R_n=R^{\otimes n}$, grouping Alice's factors together. Thus $Y_n^{\Gamma_A}=R_n\succeq I$. The Werner endpoint conjecture asks for positivity of $Y_n$ on every space $L\otimes B^n$ with $\dim L=2$. [Dür, Cirac, Lewenstein and Bruß](https://arxiv.org/abs/quant-ph/9910022)

**Theorem.** Suppose that $L$ contains a nonzero vector $a$ which, after permutation of the sites, is a tensor product of arbitrary one- and two-qutrit vectors. Then $Y_n$ is positive semidefinite on $L\otimes B^n$, for every $n$. The second vector spanning $L$ is arbitrary. The pairing and the entanglement within each pair can be chosen independently. One can also include three-site factors locally equivalent to $|100\rangle+|010\rangle+|001\rangle$. The two-site assertions below use an exact polynomial certificate.

For $V_a v=a\otimes v$ set
$$
 D_a=V_a^*Y_nV_a,\qquad Q_a=Y_nV_aD_a^{-1}V_a^*Y_n,\qquad
 H_a=Q_a^{\Gamma_A},\qquad K_a=R_n^{-1/2}H_a R_n^{-1/2}.
$$
The identities $D_a=V_{\bar a}^*R_nV_{\bar a}\succeq\|a\|^2 I$ and $Q_a V_a=Y_n V_a$ follow directly by taking matrix elements. Replacing $a$ by a nonzero scalar multiple leaves $Q_a$ unchanged. For any $b$, the Schur complement of $D_a$ in the pullback of $Y_n$ along $(V_a,V_b)$ is $V_b^*(Y_n-Q_a)V_b$. In particular,
$$
 K_a\preceq I \quad\Longrightarrow\quad
 Y_n\big|_{\operatorname{span}(a,b)\otimes B^n}\succeq0
 \quad\text{for every }b.                                             \tag{1}
$$
Indeed, the Schur complement is the compression of $R_n-H_a$ along $V_{\bar b}$. For vectors on disjoint blocks one has $K_{a\otimes c}=K_a\otimes K_c$. Thus the two-sided interval $[-1,1]$ is preserved under arbitrary products of such blocks. Each local change of basis on Alice can be accompanied by its conjugate on Bob, so it suffices to work in Schmidt bases within the individual blocks.

## One site and its equality cases

Take $a=e_0$, let $U=e_0^\perp$, and write $P_U$ for its projection. Here
$$
 D_a=2I-|0\rangle\langle0|,\qquad
 Q_a=|v\rangle\langle v|+2|0\rangle\langle0|\otimes P_U,
 \qquad v=|00\rangle-|11\rangle-|22\rangle.
$$
The operator $R-H_a$ vanishes on $e_0\otimes B$ and equals $2(I-F_U)$ on $U\otimes B$, where $F_U$ interchanges two $U$ factors and vanishes on $U\otimes e_0$. Its kernel is $(e_0\otimes B)\oplus\operatorname{Sym}^2 U$. The eigenvalues of $K_a$ are $1$ and $-1/3$. For instance on $\operatorname{span}(|0i\rangle,|i0\rangle)$, $i>0$, the generalized eigenvalues of
$$
 H_a=\begin{pmatrix}2&-1\\-1&0\end{pmatrix},\qquad
 R=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}
$$
are $1,-1/3$. On $U\otimes U$ use $H_a=F_U$, and on $|00\rangle$ both operators equal one. The same argument in every local dimension gives all-copy positivity whenever $L$ contains a product vector.

There is also an equality criterion. Suppose $a=e_0^{\otimes n}$ and $a\otimes y+b\otimes v$ is a nonzero zero of the form, with $a,b$ independent. Then $v\ne0$ and $\bar b\otimes v\in\ker(R_n-H_a)$. This kernel is the tensor product of the one-site kernels just described: the only way a product of numbers in $\{1,-1/3\}$ equals one is that all equal one, and the congruence by $R_n^{1/2}$ also factors. At each site the two local supports of $\bar b$ and $v$ therefore have tensor product in $(e_0\otimes B)\oplus\operatorname{Sym}^2 U$. If the support of $\bar b$ projects nontrivially into $U$, the support of $v$ must be a line $\mathbb C c$ in $U$ and this projection of $\bar b$ must lie on the same line. Indeed two nonzero vectors have symmetric tensor product only when they are proportional. At every other site $b$ has support $\mathbb C e_0$. In particular Alice has local rank at most two at *every* site of such an equality. Conversely the stated kernel condition together with $y=-D_a^{-1}V_a^*Y_nV_bv$ gives equality by the same Schur complement.

## Two sites

For every two-qutrit vector $a\ne0$ the following sharp bounds hold:
$$
 -\tfrac{11}{9} I\preceq K_a\preceq I.                                \tag{2}
$$
For the maximally entangled pair $f=u/\sqrt3$ one has $-I\prec K_f\preceq I$. In particular one unrestricted two-site block may be accompanied by arbitrarily many single sites: a negative eigenvalue of that block times a negative product from the other sites has magnitude at most $11/27$. By continuity, tensors of any number of near-maximally-entangled pairs also satisfy (1), since (2) supplies the upper bound throughout the neighborhood.

For $a=|00\rangle+|11\rangle$, the eigenvalue $-11/9$ makes $K_{a\otimes a}$ have eigenvalue $121/81>1$. Thus the uncorrected sufficient condition already fails for two identical pairs. There is a positive correction which works for *every* two-site vector. Use ordered Schmidt bases $a=\sum_{i=0}^2 t_i|ii\rangle$, $t_0\ge t_1\ge t_2\ge0$, on Alice and the conjugate bases on Bob. Put
$$
 E=|01\rangle\langle01|_A\otimes|10\rangle\langle10|_B
   +|10\rangle\langle10|_A\otimes|01\rangle\langle01|_B,
 \qquad \widetilde Q_a=Q_a+\tfrac43 E .
$$
Both summands of $E$ vanish on $a\otimes B^2$, and $E^{\Gamma_A}=E$. The exact order bounds are
$$
                 -R_2\preceq H_a+\tfrac43E\preceq R_2.                    \tag{3}
$$
This proves the theorem for arbitrary products of pairs. In detail, take the tensor product $T$ of the positive completions $\widetilde Q_a$ on the blocks, using $Q_a$ itself on the single sites. Then $T$ agrees with $Y_n$ on the prescribed vector tensored with Bob's space. Moreover $R_n-T^{\Gamma_A}\succeq0$ by multiplication of the normalized spectral intervals. For $\psi=a\otimes y+b\otimes v$ this gives the simple identity
$$
 \langle\psi,Y_n\psi\rangle
  =\langle\psi,T\psi\rangle+
    \langle\bar b\otimes v,(R_n-T^{\Gamma_A})(\bar b\otimes v)\rangle\ \ge0 .
$$
Thus the second spanning vector can entangle all $n$ sites in any manner.

Here are details of the exact certificate. Write $a=\sum_i t_i|ii\rangle$, $t_0\ge t_1\ge t_2\ge0$, and put $s=\sum_i t_i^2$. On each $|ij\rangle$, $i\ne j$, $D_a$ has eigenvalue $d_{ij}=4s-2(t_i^2+t_j^2)$. On the three diagonal words it has matrix $G=\operatorname{diag}(4s-4t_i^2)+tt^T$. Thus $\Delta=\det G\prod_{i<j}d_{ij}$ is positive. Multiplying by $\Delta$ clears the denominator of $H_a$. Explicitly, put $C=Y_2 V_a$. For Alice words $i,j$ and Bob words $b,d$ the entry of $\Delta H_a$ is
$$
 (\Delta H_a)_{ib,jd}
    =\sum_{p,q} C_{jb,p}\,(\Delta D_a^{-1})_{pq}\,C_{id,q}.
$$
All entries are real. The two matrices respect the weights $e_{i_1}+e_{b_1}-e_{i_2}-e_{b_2}$. Each of their 19 weight spaces has dimension at most 15. For $R_2-H_a$, the nine vectors $a\otimes |b\rangle$ are in the kernel. On the quotient one can therefore delete the coordinates with Alice word $00$, since $t_0>0$.

For strictly ordered positive coefficients, scale $t$ to $(1+x+y,1+y,1)$ with $x,y>0$. In lexicographic word order all 72 leading principal minors of the reduced weight blocks of $\Delta(R_2-H_a)$ and all 81 of $\Delta(11R_2+9H_a)$ are nonzero polynomials with nonnegative integer coefficients. The [polynomial calculation](../../code/scripts/check_qutrit_schur.py) verifies the zero blocks, the kernel, and every coefficient, using fraction-free elimination with exact division. Sylvester's criterion gives the inequalities, and continuity gives all boundary cases. For (3) it checks all 72 and 81 leading minors again, now for $3\Delta(R_2-H_a)-4\Delta E$ on the quotient and $3\Delta(R_2+H_a)+4\Delta E$ on the full space. Adding the correction changes only two diagonal entries. At $t=(1,1,1)$ the calculation also gives positive leading minors for both uncorrected differences, with the upper difference restricted to the quotient. At $t=(1,1,0)$ it verifies a nonzero vector in the kernel of $11R_2+9H_a$, establishing sharpness. The upper endpoint is attained for every $a$ by the kernel identity.

The coefficient $4/3$ in (3) is optimal for these two product projectors. At $a=|00\rangle+|11\rangle$ take the unnormalized vector
$$
 z=7(|00,00\rangle+|11,11\rangle)+|00,11\rangle+|11,00\rangle
          +3(|01,10\rangle+|10,01\rangle),
$$
with Alice's word first. Direct evaluation gives $\langle z,(R_2+H_a)z\rangle=-24$ and $\langle z,Ez\rangle=18$. Thus $R_2+H_a+cE\succeq0$ for all Schmidt coefficients requires $c\ge4/3$.

For a maximally entangled matching the assertion is strict on every plane containing it. At $t=(1,1,1)$ the nullspace of $R_2-H_a$ is exactly $a\otimes B^2$, and $R_2+H_a$ is positive definite. Hence the only way to obtain eigenvalue one in a tensor product of the $K_a$ is to take the one-eigenspace in every factor. Undoing the congruence by $R_n^{1/2}$ gives $\ker(R_n-H_{a^{\otimes s}})=a^{\otimes s}\otimes B^{2s}$. For $b$ independent of $a^{\otimes s}$ the Schur complement in (1) is therefore strictly positive on every nonzero Bob vector. This also gives an open neighborhood of the matching ray, for each fixed length, on which the uncorrected certificate works for every second vector: under perturbation the eigenvalue one retains its known eigenspace of Bob's dimension, and the remaining spectrum has positive distance from both endpoints.

The strict conclusion also holds for an arbitrary product of full-Schmidt-rank qutrit pairs. Indeed at $x=y=0$ the two corrected tests in (3) are positive definite, after the same quotient for the upper test. Each of their leading minors therefore has positive constant term as a polynomial in $x,y$. Nonnegativity of all its other coefficients gives strict positivity for all $x,y\ge0$. Thus the corrected lower endpoint is strictly greater than $-1$ and the upper equality space is exactly $\bar a\otimes B^2$ before normalization. The tensor-product kernel argument applies to the corrected completions verbatim. In particular no equality vector can have a local Schmidt plane containing such a product of full-rank pairs.

These full-rank pair products have open neighborhoods of certified vectors in the *whole* Alice Hilbert space at fixed length. Write $T_0=Q_{a_0}+B_0$ for the tensor-product completion. For a nearby unit $a$, choose a unitary $U$ on Alice close to the identity with $Ua_0=a$, and set $B=(U\otimes I)B_0(U\otimes I)^*$. Then $B\succeq0$ and $BV_a=0$. Both order remainders for $Q_a+B$ vary continuously. The lower one stays positive definite. In the upper one the known kernel $\bar a\otimes B^n$ retains its dimension, so the gap above this kernel stays positive as well. No factorization assumption is needed on the perturbed vector. Each such vector consequently admits arbitrary tensor repetitions of its own.

For the maximally entangled pair the [Lean theorem](../../code/lean/NPTEnt/QutritWerner.lean) gives the unscaled $2s$-site positivity statement for every $s$ and every second Alice vector. Its [finite certificate](../../code/lean/NPTEnt/Certificate/QutritSinglet.lean) uses $a=u$ without normalization, for which $D_a=8I+|u\rangle\langle u|$. Hence $88D_a^{-1}=11I-|u\rangle\langle u|$, and all three required order tests reduce to integer matrices. The tensor-power and compression implications are included in the Lean proof.

### Larger local Hilbert spaces

The pair result also applies in arbitrary local dimension whenever each prescribed two-site factor has Schmidt rank at most three across its own two sites. Embed its Schmidt levels in the first three basis vectors. For the extra levels, independent phase rotations at each site leave $a$ fixed. After partial transpose they split $R_2,H_a$ according to the unordered multiset of external colors occurring on Alice and Bob at each site. At one site there are four possibilities: no external color, one, two identical, or two distinct. Each fixed sector uses at most two external colors per site, so dimensions up to five suffice. In the column formula an input letter can only be Bob's row letter or a Schmidt level. Thus unused external colors do not enter the inverse or the contractions.

The sector with no external color on either site is the qutrit calculation. On every other sector $E$ vanishes. For clarity, the diagonal eigenvalues there are still $4s-2(t_i^2+t_j^2)$, with $t_i=0$ on external levels. Swapping the two sites leaves nine external pattern pairs, split into 40 internal weight sectors. The option `--ambient` in the polynomial calculation tests both signs on these sectors, using exact Schur complements. Positive polynomial common factors can be cancelled at each step. The coefficient checks use $t=(1+x+y,1+y,1)$ as before, so continuity includes the smaller Schmidt ranks. This argument gives the all-copy conclusion in the larger spaces by the same product construction.

### Two copies and a matrix inequality

The two-copy Werner threshold was already proved in every local dimension in July 2026. The calculation below gives a separate exact verification in dimensions three and four. For three copies, Tomar gives a computer-assisted proof at the endpoint in every dimension. For four qutrit copies his bound extends to $\alpha=-0.4979$ in the convention $\rho\propto I+\alpha F$; the endpoint is $-1/2$. [Fu, Gao and Park](https://arxiv.org/abs/2607.21367) · [Song and Chen](https://arxiv.org/abs/2607.23416) · [Tomar, Theorems 1.1 and 1.4](https://hexagonmath.org/pdf/2611.00464v1)

**Corollary.** Let $d=3$ or $4$, let $u_d=\sum_{i=1}^d|ii\rangle$, and let $W_d=2I-|u_d\rangle\langle u_d|$. Then $W_d^{\otimes2}$ has nonnegative expectation on every vector of Schmidt rank at most two across Alice and Bob.

For $d=3$ every two-site Alice vector has internal Schmidt rank at most three. For $d=4$ identify Alice's two sites with the space of complex $4\times4$ matrices. Every plane $L=\operatorname{span}(M,N)$ contains a nonzero singular matrix, since the homogeneous quartic $\det(xM+yN)$ either vanishes identically or has a projective root over $\mathbb C$. Thus $L$ contains a vector of internal Schmidt rank at most three. The preceding exterior-sector argument gives the assertion on $L$ tensored with all of Bob's space. A line may be extended to a plane.

For qutrits alone the same determinant argument gives a shorter verification. Choose a singular member of the plane using its determinant cubic. Up to scale, every rank-two member has Schmidt coefficients $(1+x,1,0)$ with $x\ge0$. Thus only the upper estimate $R_2-H_a\succeq0$ on this one-parameter family is needed. The option `--two-qutrit-copies` computes $\det(zI+M(x))$ in each of the 19 sectors, where $M$ is the reduced block of $\Delta(R_2-H_a)$. Every monomial coefficient is nonnegative. The determinant is monic in $z$, so it has no positive real root for any $x\ge0$. Thus $M(x)$ has no negative eigenvalue. Continuity gives the equal-coefficient and rank-one limits.

An [independent verification](../../code/scripts/check_two_qutrit_copies.py) starts directly with the $81\times81$ matrix $Y_2$. It computes the full blocks of $[\det(D_a)Y_2-(Y_2 V_a)\operatorname{adj}(D_a)(Y_2 V_a)^*]^{\Gamma_A}$ without removing any kernel or using the formula for the inverse. Their entries have degree at most 18, since $D_a$ is a $9\times9$ matrix of degree two. Exact interpolation at $0,1,\ldots,18$ therefore determines every entry, including all off-block zeros. The characteristic recurrence on each full block again gives only nonnegative monomial coefficients.

There is a consequence involving only singular values. For traceless complex $4\times4$ matrices $A,B$, put $Z=I_4\otimes A+B\otimes I_4$. Then
$$
 \sigma_1(Z)^2+\sigma_2(Z)^2\le 2\big(\|A\|_F^2+\|B\|_F^2\big).
$$
Indeed, write $P=|u_4\rangle\langle u_4|/4$ and $P_-=P\otimes(I-P)+(I-P)\otimes P$. Then $W_4^{\otimes 2}=4(I-2P_-)$. The corollary bounds $\|P_-\psi\|^2$ by $1/2$ for every unit vector $\psi$ of Schmidt rank at most two. The vectorization of $Z$ belongs to the range of $P_-$, since $I_4$ vectorizes to $u_4$ and a traceless matrix vectorizes orthogonally to $u_4$. Its squared inner product with $\psi$ is at most $\|Z\|_F^2/2$. Maximizing over $\psi$ gives the sum of the largest two squared singular values. Finally $\|Z\|_F^2=4(\|A\|_F^2+\|B\|_F^2)$ by tracelessness. The constant is attained when $B=0$ and $A$ is a matrix unit off the diagonal.

## A three-site obstruction to this method

The upper estimate in (2) fails for $a=|100\rangle+|010\rangle+|001\rangle$. Let $e_i$ be the three binary words with one $1$, and $h_i$ their bitwise complements. Use the unnormalized vectors
$$
 p=\sum_i |h_i\rangle|e_i\rangle,\qquad q=\sum_{i\ne j}|h_i\rangle|e_j\rangle .
$$
The pullbacks to $(p,q)$ are
$$
 R_3:\ \begin{pmatrix}36&0\\0&12\end{pmatrix},\qquad
 H_a:\ \begin{pmatrix}4&4\\4&12\end{pmatrix}.
$$
In particular $p+5q$ has expectation $-8$ on $R_3-H_a$. The entries can be computed within binary words: $D_a$ preserves the subspace of binary Bob words, since its matrix elements conserve the positions of level $2$ for this $a$. For binary row labels $i,b$, the row of $Y_3 V_a$ also vanishes on nonbinary words. Thus an eight-dimensional rational inversion suffices. The vector $p+5q$ has Schmidt rank three, since in the two word bases its coefficient matrix has diagonal $1$ and off-diagonal $5$. A negative expectation for the Schur complement on a *product* vector would be required to disprove the original conjecture.

The obstruction can nevertheless be repaired. Let $P$ project onto binary words on both parties, and put $B=P(Y_3-Q_a)P$. This is positive. Indeed $PY_3P$ on the binary subspace is a tensor product of three positive matrices $2I-|u_2\rangle\langle u_2|$. The inverse of $D_a$ preserves binary Bob words, and the binary rows of $Y_3 V_a$ vanish on other input words. Hence $B$ is the Schur remainder of this positive compression. Also $B V_a=0$, since projecting $a\otimes v$ onto the binary space only projects $v$.

Set $\widetilde Q=Q_a+B$. It is positive and agrees with $Y_3$ on $a\otimes B^3$. Its partial transpose equals $R_3$ on binary words and $H_a$ on their orthogonal complement. For the latter claim, $R_3$ and $H_a$ both preserve the simultaneous weight spaces obtained by fixing the total occupancy of level $2$ at each site and the total number of $1$'s on both parties. These symmetries also follow directly from the independent phase rotations of level $2$ and the common phase rotation of level $1$. The [three-site calculation](../../code/scripts/check_qutrit_w_block.py) verifies the vanishing cross terms and verifies $R_3\pm H_a\succeq0$ on all 101 exterior blocks by exact integer elimination. It also evaluates the two matrices on $(p,q)$ above. Thus $-R_3\preceq\widetilde Q^{\Gamma_A}\preceq R_3$. This proves positivity on every local plane containing a tensor product of any number of these three-site vectors, and allows their use together with any other blocks having such a two-sided certificate.

The Schur argument rules out every rank-two local plane containing a single matching vector, even when its other vector is an arbitrary superposition of matchings. The [singlet reduction](qutrit-werner-reductions.md) allows planes containing no matching vector. The operator estimate (1) is sufficient, and the three-site example shows that proving it for every prescribed vector would be too strong. The arbitrary-pair and three-site results use the exact arithmetic certificates above. Their finite inequalities have no Lean formalization.

## Independent Werner parameters and separable noise

The same local-plane conclusion holds for $\bigotimes_{i=1}^n(c_iW+S_i)$, where $c_i\ge0$ and each $S_i$ is a separable positive operator on one Alice–Bob pair. Expand the product and write each selected $S_i$ as a positive sum of product projectors. The corresponding expectation of the remaining Werner factors is evaluated on the vector obtained by taking those local matrix elements of $a\otimes y+b\otimes v$. The prescribed Alice vector remains a product of one- and two-site factors. A three-site W factor, if present, either survives unchanged or leaves at most two sites. If the prescribed vector vanishes, only a product vector remains, on which the partial transpose of $R_m\succeq0$ is nonnegative. Every term in the expansion is therefore nonnegative.

In particular the parameters may differ from copy to copy throughout $0\le\lambda_i\le1/2$, since $I-\lambda_i|u\rangle\langle u|=\lambda_i W+(1-2\lambda_i)I$.

## The remaining completion problem

For a general $a$, the same approach asks for a positive operator $B$ with
$$
 B V_a=0,\qquad R_n-H_a-B^{\Gamma_A}\succeq0,\qquad
                    R_n+H_a+B^{\Gamma_A}\succeq0 .
$$
This parametrizes every positive completion agreeing with $Y_n$ on $a\otimes B^n$. Indeed if $T\succeq0$ and $TV_a=Y_nV_a$, then $T-Q_a=T^{1/2}(I-P)T^{1/2}$, where $P$ is the orthogonal projection onto $\operatorname{ran}(T^{1/2}V_a)$. For fixed $a$ these are linear matrix inequalities. A solution gives positivity for every plane containing $a$ and is preserved under taking block products by tensoring $Q_a+B$. Solving them for every $a$ at every length would prove the full endpoint conjecture. The two-site correction and the three-site binary compression provide solutions by different mechanisms.

One can also rule out this particular approach at a prescribed $a$ by looking for positive $U,V$ such that $(U-V)^{\Gamma_A}$ is positive on $a^\perp\otimes B^n$ and
$$
       \operatorname{Tr}\big[U(R_n-H_a)+V(R_n+H_a)\big]<0 .
$$
Indeed, for a feasible $B$ this trace is the sum of the traces of $U,V$ against the respective positive remainders and of $(U-V)^{\Gamma_A}$ against $B$. All three are nonnegative. A disproof of the Werner conjecture itself would require a negative Schur complement on an actual product vector.
