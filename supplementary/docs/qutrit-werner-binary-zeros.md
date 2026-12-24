# Two-level zeros of the qutrit Werner form

Let $u=\sum_{i=0}^2|ii\rangle$ and $Y_n=(2I-uu^*)^{\otimes n}$. Identify a bipartite vector with its coefficient matrix across Alice and Bob. Call a matrix binary if both parties use only levels $0,1$ at every site. The conclusions hold after independent local changes of basis together with the conjugate changes on Bob.

**Proposition.** Every nonzero binary zero of Schmidt rank at most two has rank exactly two and equal nonzero Schmidt coefficients. The second variation of the qutrit form at such a zero, on the full rank-two variety, is nonnegative for every $n$.

There is a local strengthening. The factorization below distinguishes a nonempty set of active sites and $m$ spectator sites. If the unrestricted $m$-copy endpoint holds, the form is nonnegative in a neighborhood of the zero on the *full* rank-two variety. In particular no hypothesis is needed if there are no spectators. At a first failing length, a negative sequence of normalized rank-two vectors cannot converge to any binary vector.

## The zero set inside the binary subspace

Change Bob's binary basis so that the coefficient matrix of the local vector $u$ becomes $J\oplus1$, where $J$ has entries $J_{01}=1$, $J_{10}=-1$ and zero diagonal. On two binary systems the Werner factor now equals $I+F$, where $F$ interchanges the qubits. It equals six times the unitary average of the projector on $z\otimes z$ over normalized qubit vectors $z$.

Write a rank-two matrix as $AB^T$ with each factor having two independent columns. Represent a binary column by its polynomial in $n$ two-component variables, multilinear and homogeneous of degree one in each component pair. In these coordinates testing against products of $z\otimes z$ gives the zero condition
$$
                         A_1 B_1+A_2 B_2=0.
$$
It is a polynomial identity by the product integral above. A rank-one zero is impossible because a product of two nonzero polynomials is nonzero. Divide $A_1,A_2$ by their greatest common divisor $G$ to obtain coprime $a_1,a_2$. Unique factorization gives $B_1=Ha_2$ and $B_2=-Ha_1$. Factors of a multihomogeneous polynomial are multihomogeneous, and a variable pair of degree one belongs to just one factor. Hence $G,H$ live on the same set of spectator sites, and $a_1,a_2$ live on its complement. In tensor notation the matrix, up to ordering of sites, is
$$
 (G H^T)\otimes(a_1 a_2^T-a_2 a_1^T).
$$
Conversely these are zeros. The active set is nonempty by independence. A rank-two complex skew-symmetric matrix has equal nonzero singular values, as one also sees by expressing $a_1,a_2$ in an orthonormal basis of their span. The spectator factor has rank one. This proves the claims about rank and singular values. The same proof applies after any subset of spectator *test vectors* $z\otimes z$ has been contracted, whenever the resulting matrix is nonzero.

## Excursions into the third level

Use a smooth full-rank factorization $AB^T$ near the given matrix. Purely binary variations have nonnegative second variation since their form is nonnegative and vanishes at the base point. For the other variations specify the nonempty set $S$ of sites at which the column of $A$ or $B$ occupies level $2$, and let $s=|S|$. There are no first derivatives in these variables at a binary point. At second order different sets $S$ decouple. Indeed the local factor preserves the difference between the level-$2$ occupations of Alice and Bob at each site. Two first variations with different charges are orthogonal for the form. A product of two exterior variations can pair with the binary base only when the sets of third levels agree.

On the remaining binary sites use the positive integral for $I+F$. For fixed values of its variables write $C=A'B'^T$ for the conditional binary base on $S$. The two exterior variations become rows $x^T,y^T$ of length two; the third level on every site of $S$ is fixed. The part of the quadratic variation for these values is
$$
 2^s\big(\|x^TB'^T\|^2+\|A'y\|^2\big)
   +2(-1)^s\operatorname{Re}\big(\langle C,J^{\otimes s}\rangle x^Ty\big).
 \tag{2}
$$
Here the matrix inner product is conjugate-linear in its first argument. On an exterior-binary pair the local operator is $2I$. Between a binary pair and two exterior levels it contracts the binary coefficient matrix against $-J$. These two observations give (2), including its sign.

If $C=0$, the last term vanishes. Otherwise $C$ is a binary zero, since its remaining polynomial vanishes identically. Its two singular values equal some $\lambda>0$. Therefore $|\langle C,J^{\otimes s}\rangle|\le\|C\|_1=2\lambda$. Also $B'^T C^+ A'=I_2$ by full column rank, where $C^+$ is the Moore–Penrose inverse. Consequently $\lambda |x^Ty|\le \|x^TB'^T\|\|A'y\|$. This proves nonnegativity of (2). For $s\ge2$ it even bounds (2) below by $(2^s-2)$ times the sum of the two squared norms.

## The transverse kernel and local positivity

Only directions leaving the binary spaces on at least one active site need be controlled. Whenever $S$ meets the active set, $C$ has rank two for generic spectator test vectors. Indeed if the two partial evaluations of $a_1,a_2$ on $S$ were generically proportional, their ratio as polynomials would belong to the rational function field in the variables outside $S$. Since they are coprime, both would then involve only those variables, contrary to their degree one on each active site. The nonzero spectator polynomials $G,H$ give nonzero partial evaluations generically as well. Thus when $s\ge2$ the integrated lower bound can vanish only when the exterior variations vanish identically, by polynomial uniqueness.

For $S=\{i\}$ an active singleton, $C=cJ$ with $c\ne0$ generically. Write the exterior row and column as $\ell C$ and $C h$ respectively. Both $\ell$ and $h$ are rational functions of the same test variables (take the conjugates of the components of the test vectors as polynomial variables). Formula (2) becomes
$$
  2|c|^2\big(\|\ell\|^2+\|h\|^2-2\operatorname{Re}(\ell J h)\big).
$$
Equality in the integral requires $Jh=\bar\ell^T$ on the nonsingular open set. A rational holomorphic function whose conjugate is also holomorphic is constant there, hence constant as a rational function. Normalized test vectors suffice because the graph coordinates $\ell,h$ are separately homogeneous of degree zero. These constant rows and columns are exactly the infinitesimal local basis rotations mixing the third level with the first two: a lower row $\ell$ on Alice induces the lower row $\bar\ell J$ on Bob in the rotated convention. Polynomial uniqueness gives equality of the corresponding original column variations. Thus these unitary directions are the entire transverse kernel.

For completeness, choose a chart for rank-two factorizations by fixing two independent rows in the binary part of the first factor. Use as free coordinates the entries having binary support on all active sites, including arbitrary spectator levels, and their exterior complement. The local rotations just described are independent at the base point and affect only the exterior coordinates to first order. The inverse function theorem allows their replacement by rotation parameters and a fixed linear complement in the exterior coordinates. On that complement the exterior Hessian is positive definite. It remains so in a neighborhood by continuity. At each point with binary active support the derivative in the exterior coordinates vanishes by the occupation differences, whether or not the spectator levels are binary. Taylor's formula now bounds the form below by its value with the exterior coordinates set to zero, plus a positive multiple of their squared norm. The rotations preserve the form. Finally, with the active sites binary, contract their separable factors $I+F$ against $z\otimes z$. The result averages unrestricted $m$-copy forms on vectors of Schmidt rank at most two. These are nonnegative by hypothesis (for $m=0$ this is a scalar square). This proves local positivity. At a first failing length $m<n$ so the hypothesis always holds.
