# A qutrit Werner interval at every length from seventeen onwards

Let $P=|\Phi_3\rangle\langle\Phi_3|$ be the normalized qutrit Bell projector and set $Q_n(t)=(I-3tP)^{\otimes n}$. Two-block positivity means nonnegative expectation on every vector of Schmidt rank at most two across the two parties.

**Theorem.** For every $n\ge17$, $Q_n(t_n)$ is strictly positive on nonzero vectors of Schmidt rank at most two, where
$$
                 t_n=\frac13+\frac{115}{166n}.
$$
Thus the Werner interval extends to $t_{17}=3167/8466$ at seventeen copies. The upper endpoint of this family tends to the PPT threshold $1/3$. The proof combines the five-copy inequality at $t=47/100$ with its scalar margin $1/250$, and the five-site Schmidt-number criterion on the zero and one Bell sectors.

For an invariant operator whose eigenvalue on exactly $j$ Bell outcomes is $a_j$, use the polynomial $\sum_j\binom nj a_j z^j$. Multiplication represents tensor products on disjoint sites followed by averaging over their positions. Coefficientwise dominance is ordinary positive-semidefinite dominance. The known five-copy two-block-positive test has polynomial
$$
 H(z)=(1-41z/100)^5-(1+z)^5/250
     =\sum_{k=0}^2 e_k z^{2k}-\sum_{k=0}^2 o_k z^{2k+1},\qquad
                    c=\frac{o_0}{e_0}=\frac{345}{166}.
$$
All six numbers $e_k,o_k$ are positive. A spectator on a single site with polynomial $1$ and one on two sites with polynomial $1+8z^2$ are positive and separable. For the latter, let each party hold the same real maximally entangled vector between its two local qutrits. Its probabilities of zero, one and two interparty Bell successes are $8/9,0,1/9$. Divide by the respective ranks and normalize the first eigenvalue to one. The single-site spectator is the isotropic twirl of orthogonal local vectors. Hence $H(z)\sum_{i=0}^{L}\gamma_i(1+8z^2)^i$ is two-block-positive for $L=\lfloor(n-5)/2\rfloor$ whenever all $\gamma_i\ge0$. [Tomar, Sections 3.1, 3.6 and 8](https://hexagonmath.org/pdf/2611.00464v1)

Put $A_j=\binom n{2j}(c/n)^{2j}$ and $D_j=\binom n{2j+1}(c/n)^{2j+1}$, with absent coefficients zero. The target polynomial is $(1-cz/n)^n$. We construct $B(y)=\sum_{j=0}^L b_j y^j$ with $b_0=1/e_0$. Choose three rational numbers $u_1,u_2,u_3$ between 3 and 8 and set
$$
      b_j=u_{\min(j,3)}A_{j+2}\quad(1\le j\le L),\qquad b_j=0
      \quad(j<0\text{ or }j>L).
$$
Whenever the relevant target coefficient is present, we require
$$
     E_j=A_j-\sum_{k=0}^2e_k b_{j-k}\ge0,\qquad
     O_j=\sum_{k=0}^2o_k b_{j-k}-D_j\ge0.
$$
Both expressions vanish at $j=0$. For $j\ge1$ they are strictly positive. Here is a short exact determination of the three constants. Set the four quantities $O_1/A_1,E_2/A_2,O_3/A_3,E_5/A_5$ equal to the same unknown $s$. This determines $(u_1,u_2,u_3,s)$ by a rational linear system of order four.

The accompanying integer and rational checker verifies the bounds on the $u$'s and strict positivity of the residuals with $1\le j<25$. It checks $17\le n\le52$ directly. For $n\ge53$ write $x=1/n$ and use
$$
 \frac{A_{j+l}}{A_j}=\frac{(2j)!c^{2l}}{(2j+2l)!}
          \prod_{i=2j}^{2j+2l-1}(1-ix),\qquad
 \frac{D_j}{A_j}=\frac{c(1-2jx)}{2j+1}.
$$
All the indicated coefficients are present. After multiplying rows $j=1,2$ by $e_0A_j>0$ to clear the $b_0/A_j$ term, Cramer's rule reduces every comparison to the sign of a polynomial $f(x)$. The checker verifies that $(53+y)^{\deg f}f(1/(53+y))$ has nonnegative coefficients and positive constant term in every case, including the common determinant with the chosen sign. This proves the comparisons simultaneously at every $n\ge53$.

For $j\ge25$ the even convolution divided by $A_j$ is at most
$$
 8\left(e_2+e_1\frac{50!c^2}{52!}+e_0\frac{50!c^4}{54!}\right)<1.
$$
For any odd coefficient still present, $j-2\le L$, so the odd convolution divided by $A_j$ is at least $3o_2>c/51\ge D_j/A_j$. These two simple comparisons are also checked exactly. Finally $(j+1)b_{j+1}\le 8b_j$: at zero use $u_1\le8$ and the bound for $A_3$, and subsequently use $u_{j+1}/u_j\le 8/3$ with the displayed ratio. Consequently the alternating binomial inversion
$$
          \gamma_i=\sum_{j=i}^L(-1)^{j-i}\binom ji b_j/8^j
$$
has decreasing term magnitudes and is nonnegative. This gives $B(y)=\sum_i\gamma_i(1+8y)^i$. We have proved two-block positivity and strict operator dominance on every sector with at least two Bell outcomes.

A putative Schmidt-rank-two zero therefore has probability $w$ of one success and $1-w$ of none. Its zero expectation forces $w/(1-w)=n/c$. Twirl locally, permute sites, and condition on the Bell complement at all but five sites. These effects are separable. The resulting state is $\Omega_5(p)$ on the zero and one sectors with $p/(1-p)=5/c$, hence $p=166/235>7/10$. Its Schmidt number is three by the five-site certificate, a contradiction. This proves strictness. The same theorem implies the whole interval below $t_n$ by adjoining orthogonal product spectators to obtain the shorter powers, then mixing each factor with the identity.

The [rational checker](../../code/scripts/check_qutrit_werner_paired_bound.py) uses only the Python standard library. The [five-site face bound](qutrit-werner-bell-face.md) proves the Schmidt-number assertion used in the last step even at the smaller parameter $20/29$.
