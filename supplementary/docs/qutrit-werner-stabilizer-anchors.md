# Four-qutrit stabilizer anchors in the Werner endpoint inequality

Write $u=\sum_{j=0}^2|jj\rangle$, $Y=(2I-uu^*)^{\otimes4}$ and $R=Y^{\Gamma_A}$. For any nonzero vector $a$ on Alice let $V_a z=a\otimes z$, $D=V_a^*YV_a$, $Q=YV_aD^{-1}V_a^*Y$ and $H=Q^{\Gamma_A}$. One has $D\succeq\|a\|^2 I$. On every Alice plane through $a$, positivity of $R-H$ implies the endpoint inequality with arbitrary Bob vectors. Indeed $Y-Q$ vanishes on $a\otimes B$. The residual quadratic form on $a\otimes y+b\otimes z$ is just the expectation of $R-H$ on $\bar b\otimes z$, and $Q$ is positive.

For each four-qutrit pure stabilizer state $a$, the inequalities $-R\preceq H\preceq R$ hold. If $a$ has no isolated one-site tensor factor, the stronger bounds are
$$ R-H\succeq (I-P_{\bar a}\otimes I)/16,\qquad R+H\succeq I/16. $$
Here $P_{\bar a}$ is the orthogonal projection onto its ray. In particular the first inequalities persist for all sufficiently small arbitrary perturbations of each anchor without an isolated site: the upper matrix retains the exact kernel $\bar a\otimes B$ under perturbation. Tensor products of any number of certified anchors obey the same two-sided order (without the quantitative gaps). Indeed $R^{-1/2}HR^{-1/2}$ is a Hermitian contraction and these contractions tensor under products of anchors. This gives the endpoint inequality for an arbitrary second Alice vector and unrestricted Bob vectors. Independent local unitaries on the physical sites are allowed.

For the finite computation use a graph form of the stabilizer state. With $K=\mathbb F_3^4$, $D_0=|K|=81$, and a symmetric zero-diagonal matrix $G$ over $\mathbb F_3$, define
$$ s_i = D_0^{-1/2}\sum_{z\in K}\omega^{z^TGz/2+i\cdot z}|z\rangle,\qquad \omega=e^{2\pi i/3},\qquad a=s_0. $$
These vectors form an orthonormal basis. Every pure qutrit stabilizer state is equivalent under local Cliffords to a graph state. Vertex permutations, nonzero scaling at a vertex, and weighted local complementation preserve local Clifford equivalence up to permutation. The latter operation at $j$ adds $\lambda G_{ij}G_{jk}$ to $G_{ik}$ for distinct $i,k\ne j$. Direct enumeration of the 729 weighted labelled graphs gives seven orbits of sizes $1,12,80,48,12,456,120$. Completeness of these moves as orbit invariants is unnecessary because the enumeration covers every graph. See [Bahramgiri and Beigi, Graph States Under the Action of Local Clifford Group in Non-Binary Case](https://arxiv.org/abs/quant-ph/0610267).

Under vectorization $Y$ acts diagonally on the product Weyl operators $X^rZ^{Gr+\delta}$ with eigenvalue $f_\delta(r)=2^w(-1)^{4-w}$, where $w$ counts the sites with $(r_j,(Gr+\delta)_j)\ne(0,0)$. Indeed a local traceless Weyl has eigenvalue $2$, and $I$ has eigenvalue $-1$. Put
$$ L_\delta(k)=D_0^{-1}\sum_{r\in K} f_\delta(r)\omega^{k\cdot r}. $$
The Weyl $X^r Z^{Gr+\delta}$ sends $s_x$ to $s_{x+\delta}$ times a phase of the form $c(r,\delta)\omega^{-r\cdot x}$. Orthogonality of the Weyls now gives
$$ \langle s_k\otimes\bar s_j,Y(s_i\otimes\bar s_l)\rangle
      = {\bf1}_{k-j=i-l}L_{i-l}(l-j). $$
Write $c_{ip}=L_{-p}(-i)$ and $d_p=c_{0p}>0$. The column of $YV_a$ at $\bar s_p$ has coefficients $c_{ip}$ at $(i,i+p)$, and $D$ is diagonal with entries $d_p$. After partial transpose, $R$ and $H$ preserve the 81 subspaces with bases $\{\bar s_i\otimes\bar s_{h-i}:i\in K\}$, one for each $h\in K$. On such a subspace, with $p=h-i-k$, their matrices are
$$ R_h(i,k)=L_{-p}(i-k),\qquad H_h(i,k)=c_{kp}\overline{c_{ip}}/d_p. $$
The upper remainder annihilates its $i=0$ row and column. It suffices to remove that row and column for the upper gap test.

All entries are rational Eisenstein numbers. After clearing positive denominators, write a Hermitian matrix as $E+F\omega$ with integer matrices $E,F$. Its real quadratic form in the basis $1,\omega$ is, up to a positive scalar,
$$ \begin{pmatrix}2E-F&-E-F\\-E+2F&2E-F\end{pmatrix}. $$
For a real symmetric matrix $M$, nonnegativity of all coefficients of $\det(zI+M)$ is equivalent to positive semidefiniteness. These tests are exact. The arithmetic uses signed 64-bit arrays only for dot products over four sites and Fourier sums, and arbitrary integers after clearing denominators.

## Reproduction

Use Python 3.11 or later with NumPy and python-flint 0.9.0. Run `python3 scripts/check_four_site_stabilizer_anchors.py` from the repository root. The first three graph classes have an isolated site, and the other four are tested with gap $1/16$. The seven orbit sizes and the total number of labelled graphs are also checked. This certificate has no Lean formalization.
