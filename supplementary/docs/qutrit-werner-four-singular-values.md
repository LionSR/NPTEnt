# Four-copy positivity for singular-value ratio at most one quarter

Let $P=|\Omega\rangle\langle\Omega|$, with $\Omega=(|00\rangle+|11\rangle+|22\rangle)/\sqrt3$. Put $Q(t)=(I-3tP)^{\otimes4}$, and let $q_t(X)$ be its quadratic form on the vectorization of $X$. Then
$$
 q_{1/2}(X)>0\quad\text{if } 0\ne X,\quad \operatorname{rank}X\le2,
 \quad s_2(X)\le s_1(X)/4.
$$
Here the left and right singular vectors may be chosen independently. The proof uses the four-copy lower bound $q_{t_0}(X)\ge\delta\|X\|_F^2$ for Schmidt rank at most two, with $t_0=4979/10000$ and $\delta=2294/10^8$. [Tomar, Sections 3 and 8](https://hexagonmath.org/pdf/2611.00464v1)

Write $x=uv^*,\ y=wz^*$ for the unit singular dyads, $u\perp w, v\perp z$, and put $r=1/4$. Identify matrices with their vectorizations. Let $P_k$ project onto exactly $k$ Bell hits and let $p_j$ be the probability of exactly $j$ antisymmetric local swaps on $u\otimes v$. Write
$$
 g_k=\|P_kx\|^2,\qquad v_k=\|P_ky\|^2,\qquad c_k=\Re\langle x,P_ky\rangle.
$$
Then $\sum v_k=1, \sum c_k=0, c_k^2\le g_kv_k$, and
$$
 g_k=\sum_jT_{kj}p_j,\quad T_{kj}=[X^k](2+X)^{4-j}(4-X)^j/81.
$$
The last identity follows by partial transposition. Set $D=\sum_j(3^j-1)p_j$, $O=p_1+p_3$, and $S=4p_2+8p_4$.

**A nearby product ray.** If $D\le3/10$, there is a product vector $e$ such that
$$
 E:=2-|\langle e,u\rangle|^2-|\langle e,v\rangle|^2
 \le U:=(5/4)O+(7/6)S.                                               \tag{1}
$$
To prove this, align the phase of $v$ for this calculation and write $u,v=\sqrt{1-\eta}\,t\pm\sqrt\eta\,h$, with $t,h$ orthonormal and $\eta\le1/2$. The odd probability is $O=2\eta(1-\eta)\le D/2\le3/20$. In particular $\eta<1/12$, $\eta\le 6O/11$. For a pure vector $s$ let $L_s=\sum_i(1-\operatorname{Tr}\rho_{s,i}^2)$. This equals the expectation of twice the number of antisymmetric swaps on $s\otimes s$. Only even counts occur. The even part of $u\otimes v$ is $(1-\eta)t\otimes t-\eta h\otimes h$. The triangle inequality in the weighted norm gives
$$
 (1-\eta)\sqrt{L_t}\le\sqrt S+\sqrt{8/3}\,\eta,
$$
using $L_h\le8/3$. Since $S\le D/2-O\le 3/20-O$, the right side is at most $\sqrt{3/20}$. Indeed the concave function $\sqrt{3/20-o}+(6/11)\sqrt{8/3}\,o$ is decreasing on $[0,3/20]$. Thus $L_t\le(12/11)^2(3/20)<9/50$.

Choose $e$ maximizing the overlap with $t$ over product vectors, and put $p=1-|\langle e,t\rangle|^2$. A product of top one-site eigenvectors first gives $p\le L_t<1/2$ by the union bound. At the maximizing $e$ all coefficients with exactly one excited site vanish by stationarity. If $b_i$ is the probability of an excitation at site $i$, the squared norm of the off-diagonal block of $\rho_{t,i}$ is at most $b_i(p-b_i)$, by Cauchy–Schwarz on excited spectators. The sum of the squared Hilbert–Schmidt norms of the diagonal blocks is bounded by $(1-b_i)^2+b_i^2$. Therefore $1-\operatorname{Tr}\rho_{t,i}^2\ge2(1-p)b_i$. Summing and using $\sum_i b_i\ge2p$ yields $4p(1-p)\le L_t$. In particular $2p\le 1-\sqrt{1-L_t}$.

The chosen $e$ gives $E\le2\eta+2(1-\eta)p$. Thus
$$
 E\le 2\eta+\frac{(\sqrt S+\sqrt{8/3}\eta)^2}
                       {(1-\eta)(1+\sqrt{1-L_t})}
 \le2\eta+\frac{29}{50}(2S+16\eta^2/3).
$$
Here the prefactor is at most $(12/11)/(1+\sqrt{41/50})<29/50$. Substituting $\eta\le6O/11, \eta^2\le O/22$ proves $1$.

**An inequality for spectral coherences.** Define $C_{kj}=[X^k](2+X)^{4-j}(-1+X)^j/81$, and choose any real $f_0,\ldots,f_4$. Set
$$
 M_j=\sum_k f_k C_{kj},\qquad m=\max_{j\ge1}|M_j|,\qquad
 H=\big(1+(|M_0|-m)_+\big)/2 .
$$
In the branch $D\le3/10$ one has
$$
 L_f:=m+HU+\tfrac12\sum_k f_k^2 v_k-\sum_k f_k c_k\ge0.              \tag{2}
$$
Indeed let $d=ee^*$ and write $x=\alpha d+x_\perp$, $\langle d,x_\perp\rangle=0$. Then $\|x_\perp\|^2\le E$. In local bases containing $e_i$, the matrix representing $\sum_k f_k P_kd$ is diagonal. On every word differing from $e$ at $j$ sites, its diagonal entry equals $M_j$. This follows by expanding the one-site matrix $ee^*+(X-1)I/3$. If $R_j$ projects onto the corresponding word space, $\sum_j|\langle w,R_j z\rangle|\le1$, while $|\langle w,R_0z\rangle|\le E/2$ by orthogonality of the two singular frames. Consequently the absolute contribution of $\alpha d$ to $\sum f_k c_k$ is at most $m+(|M_0|-m)_+E/2$. The remainder is bounded by $\sqrt{E\sum f_k^2v_k}\le(E+\sum f_k^2 v_k)/2$, which proves $2$.

**Two rational comparisons.** Put $a_k=(-1/2)^k, b_k=(-4937/10000)^k-\delta$. For the following table all terminating decimals denote exact rationals. In the branch $D\ge3/10$ put $f=(0,0,0,0,0)$.

| branch | $h$ | $\lambda$ | $\gamma$ | $\theta$ | $f$ |
|---|---|---|---|---|---|
| $D\le3/10$ | $0.29736$ | $0.81011$ | $0.02485$ | $0$ | $(-0.17456,1.04713,0.31290,0.58394,0.37973)$ |
| $D\ge3/10$ | $19/63$ | $122/149$ | $0$ | $109/10000$ | $0$ |

Subtract the following three nonnegative expressions from $q_{1/2}(x+ry)$: the near-endpoint test $\lambda\sum_k b_k(g_k+2h c_k+h^2v_k)$, the quantity $\gamma L_f$ in $2$, and the quantity $\theta(D-3/10)$, omitting terms with zero multiplier. Set
$$
 t_0'=\lambda h^2 b_0-r^2+\gamma f_0^2/2,\qquad
 u_0'=\lambda h b_0-r-\gamma f_0/2,
$$
and add $t_0'\sum v_k+2u_0'\sum c_k=t_0'$. The coefficient of $v_k$ is $L_k=r^2 a_k-\lambda h^2 b_k-\gamma f_k^2/2+t_0'$; half the coefficient of $c_k$ is $B_k=ra_k-\lambda h b_k+\gamma f_k/2+u_0'$. Both vanish at $k=0$. For the tabulated numbers $L_k>0$ for $1\le k\le4$, so $L_kv_k+2B_kc_k\ge-(B_k^2/L_k)g_k$. Set
$$
 d_0=a_0-\lambda b_0,\qquad d_k=a_k-\lambda b_k-B_k^2/L_k\quad(k\ge1).
$$
We obtain the lower bound $q_{1/2}(x+ry)\ge\sum_j A_jp_j$, where
$$
 A_j=\sum_kd_kT_{kj}-t_0'-\gamma(m+H U_j)-\theta(3^j-1-3/10),
 \qquad (U_j)=(0,5/4,14/3,5/4,28/3).
$$
In the displayed order the floors of $10^6 A_j$ are
$$
 (69,68,7666,286576,801857),\qquad
 (741,736,2698,14400,66923).
$$
They follow by rational substitution. This proves strict positivity at $r=1/4$.

For $0\le s<r$, direct expansion gives
$$
 q_{1/2}(x+sy)=(s/r)q_{1/2}(x+ry)
 +(1-s/r)\big(q_{1/2}(x)-rs q_{1/2}(y)\big).
$$
The first rank-one diagonal is at least $1/16$, by the swap representation. The second is at most one, by the norm of $Q(1/2)$. Thus the asserted strict inequality holds throughout the interval.

The [rational checker](../../code/scripts/check_qutrit_quarter.py) verifies the two rows using the Python standard library.
