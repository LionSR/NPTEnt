# Local stability and error correction at the qutrit Werner endpoint

Write $u=\sum_{i=0}^2 |ii\rangle$, $W=2I-|u\rangle\langle u|$, and $Y_m=W^{\otimes m}$, with all Alice factors grouped together. The question of Dür, Cirac, Lewenstein and Bruß is whether $Y_m$ has nonnegative expectation on every vector of Schmidt rank at most two, for every $m$. Denote this assertion by $E_m$. The results below concern the geometry of a possible counterexample. [Dür et al., §VI](https://arxiv.org/pdf/quant-ph/9910022#page=6)

## The second variation at a one-copy equality

For spectator vectors $a,b$ of norm one, let $g(v,w)=\langle v,Y_m w\rangle$ and $g(v)=g(v,v)$. Suppress tensor signs in expressions such as $ab=a\otimes b$. Consider the zero of the $(m+1)$-copy form
$$
\psi_0=(|00\rangle+|11\rangle)\otimes ab.
$$
Every tangent vector to the rank-two variety at this point arises by differentiating
$$
\psi(t)=\sum_{i=0}^1
 \left(|i\rangle a+t\sum_p |p\rangle x_{pi}\right)
 \otimes\left(|i\rangle b+t\sum_q |q\rangle y_{qi}\right)
$$
for real $t$. For $p,q<2$ set $d_{pq}=x_{pq}b+a y_{qp}$ and put $R_m=Y_m^{\Gamma_B}=(2I-F)^{\otimes m}\succeq I$. The coefficient of $t$ in the expectation is zero. The coefficient of $t^2$ is
$$
g(d_{00}-d_{11})+2g(d_{01})+2g(d_{10})
 +2\sum_{i=0}^1\left\|R_m^{1/2}
    (x_{2i}\overline b-a\overline{y_{2i}})\right\|^2.                 \tag{1}
$$
Indeed, $W(|00\rangle+|11\rangle)=-2|22\rangle$. The first variation has no $22$ component. Its part in the $2\times2$ corner gives the first three terms of (1) by expanding $2\sum g(d_{pq})-g(d_{00}+d_{11})$. For the other terms use $g(ab,xy)=\langle a\overline y,R_m(x\overline b)\rangle$. This also accounts for the second-order $22$ component. The formula applies to the intrinsic second variation since the first derivative along every rank-two tangent vanishes.

Thus $E_m$ implies nonnegativity of every such second variation. Conversely, if these second variations are nonnegative for every $a,b$, then $E_m$ holds. Given $v=xb+ay$, take $d_{01}=v$ and all other variations zero. Every vector of Schmidt rank at most two admits such a representation. This converse identifies the obstruction to a direct induction from (1). Related Hessian reductions appear in [Mishra and Senthilkumar, §6](https://github.com/anshM123/werner-npt-research/blob/main/support-and-projector-notes/NOTES.md).

### A neighborhood theorem

**Proposition.** Assume $E_m$. For each $a,b$ the form on $m+1$ copies is nonnegative throughout a neighborhood of $\psi_0$ in the rank-two variety. Every zero in a sufficiently small neighborhood is supported on a common two-dimensional core plane on Alice and its conjugate on Bob. The spectator vectors $a,b$ may each be entangled across their $m$ sites.

Factor a nearby rank-two vector with local components $u_{pi},v_{qi}$, chosen near $\delta_{pi}a,\delta_{qi}b$ for $p,q<2$. Such factors vary smoothly in a local chart obtained by choosing a nonsingular two-by-two minor. Set $x_i=u_{2i}$, $y_i=v_{2i}$ and $Z_{pq}=\sum_i u_{pi}\otimes v_{qi}$. Rotate the core by $U\otimes\bar U$ so that
$$
 \langle a,x_i\rangle+\overline{\langle b,y_i\rangle}=0\qquad(i=0,1).             \tag{2}
$$
Indeed, an infinitesimal rotation of the reference plane toward its orthogonal complement changes $(x_i,y_i)$ by $(z_i a,\bar z_i b)$ for arbitrary complex $z_i$. The real derivative of the two constraints in these directions is $z\mapsto2z$. The implicit function theorem supplies the required rotation close to the identity. It leaves the expectation unchanged.

Write $H$ for the expectation with the third level deleted on both parties. The compressed one-copy operator $2I-|00+11\rangle\langle00+11|$ on the two-by-two corner is separable. For instance, it has positive partial transpose and the two-qubit PPT criterion applies. Thus $H\ge0$ by $E_m$, since each product contraction leaves a vector of Schmidt rank at most two. The full expectation is exactly $H+L+g(Z_{22})$, where
$$
 L=2\sum_{p<2}\big(g(Z_{p2})+g(Z_{2p})\big)
       -2\operatorname{Re}g(Z_{00}+Z_{11},Z_{22}).
$$
For fixed entries in the two original core levels, $L$ is a real quadratic form in $(x_i,y_i)$. At the reference values of those entries it equals the last sum of squares in (1). On the subspace (2) it is at least $2\sum_i(\|x_i\|^2+\|y_i\|^2)$. Indeed, $R_m\succeq I$, and the components of $x_i\overline b-a\overline{y_i}$ along $a\overline b$, $a^\perp\otimes\overline b$ and $a\otimes\overline b^\perp$ are orthogonal. In the first component the two scalar coefficients have opposite signs by (2). By continuity, the lower bound with coefficient $1$ persists when the original-level entries are sufficiently close. Finally $g(Z_{22})\ge0$ by $E_m$. This proves the assertion and shows that equality forces every $x_i,y_i$ in the rotated frame to vanish.

In particular, at a first failing copy number, negative vectors cannot converge to an equality state of the displayed product form. This conclusion controls perturbations of all orders, including directions on which the second variation vanishes.

## A counterexample could be encoded with linear erasure distance

A subspace of $N$ qutrits is called $t$-uniform here if the reduction of *every* unit vector in it to *every* set of at most $t$ qutrits is maximally mixed. By polarization, erasing those qutrits reveals no information about the encoded state.

**Proposition.** Suppose a rank-two coefficient matrix gives a negative expectation at some copy number $k$. For every $c<1/24$ with $c>0$, there are arbitrarily large $N$ with a negative rank-two coefficient matrix whose range and adjoint range belong to the same $\lfloor cN\rfloor$-uniform qutrit stabilizer code. If the original matrix is an orthogonal projector, the encoded matrix is also an orthogonal projector.

Use the Hilbert–Schmidt form
$$
b_k(X,Y)=\langle X,\mathcal M^{\otimes k}(Y)\rangle,\qquad
\mathcal M(Y)=Y-\tfrac12\operatorname{Tr}(Y)I,\qquad q_k(X)=b_k(X,X).
$$
Vectorization identifies $q_k$ with $2^{-k}$ times the expectation of $Y_k$. The eigenvalues of $\mathcal M$ on the scalar and traceless subspaces are $-1/2$ and $1$. In particular $|b_k(X,Y)|\le\|X\|_F\|Y\|_F$, and simultaneous conjugation by a product of local unitaries preserves $b_k$.

**The flag states.** Label the nine orthonormal two-qutrit Bell vectors $f_s$ by $s\in\mathbb F_9$, using an additive identification with the qutrit Weyl labels $\mathbb F_3^2$. Write $P_s=|f_s\rangle\langle f_s|$ and $T_{st}=|f_s\rangle\langle f_t|$. Their one-qutrit marginals are $I/3$, and the two partial traces of $T_{st}$ have squared Hilbert–Schmidt norm $1/3$. Expansion of $q_2$ gives, for $s\ne t$,
$$
 q_2(P_s)=11/12=:a,\quad b_2(P_s,P_t)=-1/12,\quad q_2(T_{st})=2/3.
$$
For a word $z$ of length $m$, put $f_z=\bigotimes_j f_{z_j}$. These three identities multiply across the pairs.

**The isometry.** Take nested linear codes $C_0\subset C\subset\mathbb F_9^m$ with $\dim(C/C_0)=k$. Index the $9^k$ product Weyl unitaries on the original $k$ qutrits by the cosets of $C_0$. For independent unit-modulus phases $\xi_z$, uniform on the circle, define
$$
 Vx=|C|^{-1/2}\sum_{z\in C}\xi_z U_{[z]}x\otimes f_z.
$$
Orthogonality of the flags makes $V$ an isometry for every choice of phases. If $t<d(C)$ and $\lfloor t/2\rfloor<d(C_0^\perp)$, its whole image is $t$-uniform. In fact, any set of $t$ observed qutrits misses both halves of at least one differing pair for every pair of distinct codewords. Hence all off-diagonal flags disappear on reduction. A half-observed Bell pair has marginal $I/3$. The labels of all fully observed pairs are jointly uniform in every coset, since fewer than $d(C_0^\perp)$ coordinates of $C_0$ are being read. Averaging their Bell projectors gives a maximally mixed state, independent of the coset. Finally the uniform Weyl average makes the original $k$ qutrits maximally mixed as well.

**Preserving the sign.** Fix $X$ and write $M=|C|$. Expand $q_{k+2m}(VXV^*)$ as a sum over four words. Phase averaging leaves only two pairings: two diagonal flag operators, or two copies of the same transition operator. The terms with all four words equal contribute $(a^m/M)q_k(X)$. For a pair differing in $w$ positions, the two other flag factors divided by $a^m$ are $(-1/11)^w$ and $(8/11)^w$, respectively. Consequently
$$
 \left|\frac M{a^m}\mathbb E_\xi q_{k+2m}(VXV^*)-q_k(X)\right|
 \le 2\|X\|_F^2\sum_{z\in C\setminus\{0\}}(8/11)^{\operatorname{wt}(z)}.       \tag{3}
$$
This comparison concerns a fixed $X$, which suffices to preserve a strictly negative sign for at least one choice of phases.

The same average is obtained using only quadratic phases. Regard $C$ as a vector space over $\mathbb F_3$, take a uniformly random polynomial $Q$ of degree at most two in its coordinates, and set $\xi_z=\exp(2\pi iQ(z)/3)$. A phase moment can survive only if its positive and negative pairs $x,y$ and $u,v$ have the same sum and the same sum of outer products. Subtracting the outer product of their common sum shows that $(x-y)(x-y)^T=(u-v)(u-v)^T$. Over $\mathbb F_3$ this gives $x-y=\pm(u-v)$, including the zero case. As $2$ is invertible, the unordered pairs coincide, giving precisely the two pairings used in (3).

With these phases $V$ is a Clifford encoding. In computational coordinates the uniform superposition of the linear space $C$ is prepared by Fourier transforms on its free coordinates and an invertible linear change of basis. Quadratic phases are diagonal Clifford gates. The linear function $z\mapsto[z]$ controls the powers of the single-qutrit Weyl operators using controlled shifts and controlled phases, both Clifford gates. Finally the two computational coordinates of each $\mathbb F_9$ symbol are taken to the Bell basis by a fixed Clifford unitary. These operations construct $V$ from a logical input and stabilizer ancillas, so its image is a stabilizer code.

**Choice of codes.** Choose $C$ uniformly among the $r$-dimensional subspaces for $r=\lfloor m/8\rfloor$, then choose $C_0$ uniformly of codimension $k$ in $C$. For $0<h<1$, let $H_9(h)=[-h\log h-(1-h)\log(1-h)+h\log 8]/\log 9$. The Hamming ball of relative radius $h<8/9$ has at most $9^{m H_9(h)}$ elements, by the binomial theorem applied with weight $h/[8(1-h)]$. Since a fixed nonzero word belongs to a random $r$-plane with probability $(9^r-1)/(9^m-1)$, the union bound and $H_9(1/12)<7/8$, $H_9(1/24)<1/8$ give
$$d(C)>m/12,\qquad d(C_0^\perp)>m/24$$
with probability tending to one. Here $C_0$ is marginally uniform of dimension $r-k$, and $k$ is fixed. The expectation of the sum in (3) is at most
$$
 9^r\left(\frac{1+8(8/11)}9\right)^m
 \le [9^{1/8}(25/33)]^m ,
$$
which tends to zero since $9\cdot25^8<33^8$. Thus codes exist satisfying the distance bounds and making (3) arbitrarily small. If $q_k(X)<0$, some phase choice has $q_{k+2m}(VXV^*)<0$. The image is $\lfloor m/12\rfloor$-uniform and $N=k+2m$, proving the proposition.

Together with the reduction from general negative witnesses to negative rank-two projectors at the cost of additional copies, this gives an equivalent target: nonnegativity on rank-two projectors supported on such uniform codes for all sufficiently large lengths (for any one fixed $0<c<1/24$). A general sign inequality on these codes is still needed. The coherent Weyl averaging and the use of Bell flags extend the balancing construction in [Mishra and Senthilkumar](https://github.com/anshM123/werner-npt-research/tree/main/real-balanced-reduction). These are mathematical derivations without a Lean formalization.

## It suffices to test collective unitary singlets

For $H=\mathbb C^3$, let
$$
 S_s=\operatorname{Inv}_{U(3)}\big(H^{\otimes s}\otimes\overline H^{\otimes s}\big).
$$
Use the standard bases to identify each factor with a physical qutrit. Vectorization identifies $S_s$ with the endomorphisms of $H^{\otimes s}$ commuting with $U^{\otimes s}$ for every $U\in U(3)$. By Schur–Weyl duality, these endomorphisms are spanned by permutations of the $s$ tensor factors.

**Proposition.** The assertions $E_n$ hold for all $n$ if and only if $q_{2s}(X)\ge0$ for every $s$ and every matrix $X$ of rank at most two whose range and adjoint range lie in $S_s$.

Here is a construction that transfers any strict violation to these subspaces. Write $e_0,e_1,e_2$ for the standard basis. Take the following eight ordered pairs $(a_j,b_j)$ of real orthogonal unit vectors:
$$
 (e_i,e_l)\quad(i\ne l),\qquad
 ((e_i+e_l)/\sqrt2,(e_i-e_l)/\sqrt2)\quad ((i,l)=(0,1),(1,2)).
$$
If $\langle a_j,U b_j\rangle=0$ for every $j$, the first six tests make $U$ diagonal, and the last two make its diagonal constant. A unitary fixing each of the rays $\mathbb C a_j$ is likewise scalar.

For $g,h,k,l\in U(3)$ put
$$
 B_j(g,h;k,l)=b_1(|g a_j\rangle\langle h b_j|,|k a_j\rangle\langle l b_j|),
 \qquad K=\prod_{j=1}^8 |B_j|^2 .
$$
The span of two rank-one matrices consists of matrices of rank at most two. On this span $b_1$ is positive semidefinite, by $|\operatorname{Tr}X|^2\le2\|X\|_F^2$. Consequently $|B_j|\le1$. If $K=1$, equality for both diagonal quadratic forms implies $\langle g a_j,h b_j\rangle=\langle k a_j,l b_j\rangle=0$ for all $j$. Hence $g,h$ differ by a scalar, as do $k,l$. The trace contributions to $B_j$ now vanish. Its modulus is $|\langle g a_j,k a_j\rangle\langle l b_j,h b_j\rangle|$, so $g,k$ also differ by a scalar. Conversely $K=1$ whenever the four group elements agree up to scalars.

Write $v_r=\bigotimes_{j=1}^8(a_j\otimes\overline{a_j})^{\otimes r}$ and define $w_r$ with $b_j$ in place of $a_j$. Adjoin a logical qutrit of type $H$ and a spectator of type $\bar H$ to these pairs, and let $P$ be the Haar projection onto the invariant subspace of the resulting balanced representation. With orthogonal real unit vectors $c,d$, define
$$
 A_rx=P(x\otimes c\otimes v_r),\qquad D_rx=P(x\otimes d\otimes w_r).
$$
For $L_r(X)=A_r X D_r^*$, expand $b_{16r+2}(L_r(X),L_r(Y))$ as four independent Haar integrals. Each conjugate flag produces the complex conjugate of its partner's $B_j$, since $\mathcal M$ commutes with complex conjugation. Thus the flag factor is exactly $K^r$. The remaining continuous factor is
$$
 b_1(gXh^*,kYl^*)\,
 b_1(|\bar g c\rangle\langle\bar h d|,|\bar k c\rangle\langle\bar l d|).
$$
Where $K=1$, the scalar phases of these two factors cancel, and the product equals $b_1(X,Y)$ because $c\perp d$. Let $\lambda_r=\int K^r>0$. The probability measures $K^r\,dg\,dh\,dk\,dl/\lambda_r$ concentrate on every neighborhood of $\{K=1\}$. Indeed, if the maximum of $K$ on the complement is $t<1$, then $K>(1+t)/2$ on an open set of positive Haar measure. This proves
$$
 \lambda_r^{-1}b_{16r+2}(L_r(X),L_r(Y))\longrightarrow b_1(X,Y).
$$
The convergence holds for all matrix units. Tensoring this identity $n$ times therefore gives convergence of the rescaled form on every fixed $n$-copy matrix. A strict negative value persists for all sufficiently large $r$. Left and right multiplication by $A_r^{\otimes n},(D_r^{\otimes n})^*$ preserves the rank bound, and both ranges are contained in $S_{n(8r+1)}$ after reordering the sites. This proves the proposition.

In particular, there is a formulation wholly within permutation algebras. Put $\mathcal A_s=\operatorname{span}\{P_\pi:\pi\in\mathfrak S_s\}$ on $H^{\otimes s}$. The all-copy conjecture is equivalent to
$$
 \operatorname{Tr}(T^*Y_s T Y_s)\ \ge\ 0,
 \qquad T=A_1\otimes B_1+A_2\otimes B_2,\qquad A_i,B_i\in\mathcal A_s .       \tag{4}
$$
Indeed, in the singlet formulation both local Schmidt vectors are vectorizations of permutation-algebra elements. The bipartite vector is therefore $\operatorname{vec}(T)$ when regrouped by the two sets of $s$ sites. The expectation on it is the left side of (4), since $Y_s$ is real symmetric. Linear combinations of permutations are allowed with arbitrary complex coefficients. Positivity for individual permutations alone would not settle (4).
