# Positivity on matrix product boundary spaces

Let $W=2I-|u\rangle\langle u|$ on two qutrits, with $u=\sum_i|ii\rangle$, and let $Y_n=W^{\otimes n}$. For three two-by-two matrices $A_i$, let $\mathcal G_n(A)$ be the span of the four physical vectors whose word coefficients are the four entries of $A_{i_n}\cdots A_{i_1}$. This is the boundary space of an open matrix product chain with arbitrary end conditions.

**Theorem.** Suppose the three matrices span a hyperplane of $M_2(\mathbb C)$ whose Hilbert–Schmidt orthogonal complement is spanned by an invertible matrix. For all sufficiently large $n$, the compression of $Y_n$ to $\mathcal G_n(A)\otimes(\mathbb C^3)^{\otimes n}$ is separable across Alice and Bob. In particular it is positive on this entire space. Bob's vectors are arbitrary. For the spin-one AKLT tensor the compression is strictly positive for every $n\ge3$.

The length required in the first assertion can depend on the tensor. The finite AKLT assertion concerns positivity. The proof of eventual separability is independent of the finite computation below.

## Propagation from a fixed boundary

Put $V=\mathbb C^2$ and $B=\mathbb C^3$. In the standard bases, the Alice blocks of $W$ are $W_{ij}=2\delta_{ij}I_B-|i\rangle\langle j|$. Use the linear map
$$
 \mathcal F(Z)=\sum_{i,j} A_i Z A_j^*\otimes W_{ij}.
$$
Its Choi tensor has two virtual qubits, one at each end, and one physical Bob qutrit. Joining these tensors along the virtual indices gives the Choi tensor of the chain. Its entries are the matrix elements of $Y_n$ pulled back to the four boundary vectors, with the physical word coefficients complex conjugated. Replacing $A_i$ by $\bar A_i$ therefore gives the stated convention for $\mathcal G_n(A)$. The right-to-left construction uses the transposed matrices $A_i^T$. Transposition of a contracted boundary projector merely changes the choice of its unit vector. Positivity or separability of this pullback passes to the compression, by a local inverse on the range of the boundary map.

For a unit $x\in V$ let $D_x$ denote the two-by-three matrix with columns $A_i x$, and write $H_x=D_xD_x^*$. It is invertible. Otherwise $v^*A_i x=0$ for all $i$ and some nonzero $v$, putting the rank-one matrix $v x^*$ in the orthogonal complement of the hyperplane. For $P_x=|x\rangle\langle x|$,
$$
 \mathcal F(P_x)=2H_x\otimes I-|\operatorname{vec}(D_x)\rangle\langle\operatorname{vec}(D_x)|.
$$
There is a continuous representation, with normalized Haar measure on qubit rays,
$$
 \mathcal F(P_x)=\int P_y\otimes B(x,y)\,dy,\qquad
 B(x,y)\succeq0,\quad
 \ker B(x,y)=\mathbb C\,\overline{D_x^*H_x^{-1}y}.                      \tag{1}
$$
Here $B(x,y)$ has rank two. To see this, write $D_x=H_x^{1/2}U$ with $UU^*=I_2$. On $V\otimes\operatorname{ran}U^T$ the middle operator before applying $H_x^{1/2}$ is, in the isometric coordinates $U^T$, $2I-|u_2\rangle\langle u_2|$. For $J(t_0,t_1)=(-t_1,t_0)$ this equals $6\int P_t\otimes P_{Jt}\,dt$: the qubit second moment is the normalized projection onto the symmetric square, and $I\otimes J$ takes its orthogonal line to $\mathbb C u_2$. On the complementary Bob line the middle operator is $2I$. Thus the density before changing variables is
$$
 P_t\otimes\big(6U^TP_{Jt}\bar U+4P_{(\operatorname{ran}U^T)^\perp}\big).
$$
Apply $H_x^{1/2}$ on the virtual side and change rays by $y\propto H_x^{1/2}t$. The density changes by a strictly positive continuous scalar. Its kernel is $\mathbb C U^T\bar t$, as asserted.

## Two sites admit a strictly positive product contribution

For fixed unit $z$, the vectors $D_y^*H_y^{-1}z$ span $\mathbb C^3$ as $y$ varies. Here is an argument particular to a two-dimensional virtual space. If $c$ annihilates this span, put $A(c)=\sum_i c_i A_i$. Using $[v,w]=v_0w_1-v_1w_0$ and the linearity of the two-by-two adjugate, one obtains
$$
 0=z^*\operatorname{adj}(H_y) A(c)y
   =\sum_i\overline{[A_i y,z]}[A_i y,A(c)y].
$$
Equating the coefficients of $\bar y_0,\bar y_1$ gives $[C_j y,A(c)y]=0$ for all $y$, where $C_j=\sum_i\overline{[A_i e_j,z]}A_i$. The two $C_j$ are independent: a dependence would give a nonzero $v$ with every $A_i v$ proportional to $z$, contradicting surjectivity of $D_v$. Their span contains an invertible matrix. Indeed a two-dimensional space of singular two-by-two matrices has a common kernel or a common image, as is seen by taking the determinant of a pencil of two rank-one matrices. The orthogonal complement of such a space consists of singular matrices, whereas the invertible normal to our hyperplane is orthogonal to both $C_j$. If $C$ is an invertible combination, $C^{-1}A(c)$ preserves every ray and hence is scalar. A nonzero scalar would now force both $C_j$ proportional to $A(c)$ by the same argument with $A(c)$ invertible. Therefore $c=0$.

The density in (1) for a two-site block, with incoming ray $x$ and outgoing ray $z$, is
$$
 B_2(x,z)=\int B(x,y)\otimes B(y,z)\,dy .
$$
It is strictly positive. If a nonzero tensor $T$ were in its kernel, it would belong, for every $y$, to
$$
 k_y\otimes B+B\otimes l_y,
 \qquad k_y=\ker B(x,y),\quad l_y=\ker B(y,z).
$$
In particular $T$ has matrix rank at most two. At rank two, its second factor space must contain every $l_y$: a representation $k\otimes v+w\otimes l$ of rank two has second factor space $\operatorname{span}(v,l)$. This contradicts the spanning property just proved. At rank one, either its first factor lies on $k_y$ or its second factor lies on $l_y$. The first possibility holds for at most one ray $y$, because the map defining $k_y$ is injective on rays. Continuity and the spanning property exclude the second holding for all other $y$.

By compactness $B_2(x,z)\succeq\eta I$ uniformly in $x,z$ for some $\eta>0$. The reverse orientation has the same property since the transposed hyperplane also has an invertible normal. Let $J_2$ be the two-site Choi tensor and $D$ the identity on its three factors (left boundary, two physical Bob qutrits, right boundary). There exists $\epsilon>0$ such that $G=J_2-\epsilon D$, when contracted with any positive matrix on either boundary, is separable on the remaining boundary and the physical block. Indeed $I_V=2\int P_z\,dz$ and either two-site density remains positive after subtracting $2\epsilon I$. A single unmodified site has the same separability property by (1).

## From one positive contribution to a long chain

Choose $C$ large enough that $G+CD$ is fully separable on its three factors. Such a $C$ exists for every Hermitian $G$, since the identity is interior to the fully separable cone. For an elementary proof, in each factor take the basis projectors and the projectors onto $(e_i\pm e_j)/\sqrt2$ and $(e_i\pm i e_j)/\sqrt2$. They span the Hermitian matrices and sum to a scalar multiple of the identity. Their products give a spanning family with a strictly positive representation of $D$.

Write the chain as $m$ two-site blocks and at most one additional site. Expand each block as $G+\epsilon D$. Any term containing $D$ is separable on the outer boundaries and the physical blocks. Starting from the identity factors of $D$, contract toward each end. Each successive tensor takes a positive boundary factor to a separable operator, so the assertion follows by induction. The same reasoning applies with any fully separable middle tensor in place of $D$.

There is one term with only $G$ on the $m$ blocks. Group it with all terms having exactly one $D$. Their sum is the average over the $m$ positions of a chain containing $G+m\epsilon D$ at that position and $G$ elsewhere. For $m\epsilon\ge C$ this middle tensor is fully separable. All terms in the regrouped expression are therefore separable. This proves the theorem for sufficiently large $n$.

The proof also allows site-dependent tensors from a compact family satisfying the same hyperplane assumption. The two-site density depends continuously on the two tensors and the boundary rays. Its minimum eigenvalue is uniformly positive on the compact set, in both orientations, and the constant $C$ can likewise be chosen uniformly.

## The AKLT boundary space at every length from three onward

In a Cartesian physical basis the spin-one AKLT tensor has matrices proportional to the three Pauli matrices. After a change of physical basis by phases, use the real matrices $X^x Z^z$ indexed by the three nonzero labels $(x,z)\in\mathbb F_2^2$. A physical unitary on Alice can always be accompanied by its conjugate on Bob, who is unrestricted. The product of two such matrices with labels $p,i$ has label $p+i$ and sign $(-1)^{p_z i_x}$. Grouping the word amplitudes according to their total Pauli label gives four unnormalized, mutually orthogonal boundary vectors $f_p$ for every length at least two.

The integer Gram matrix of $Y_\ell$ on the vectors $f_p\otimes |b\rangle$, where $b$ is a Bob word, splits into four blocks. Their index is $p+\sum_j b_j$ in $\mathbb F_2^2$. To derive the entries, at a position with Bob letters $b,d$ the local factor with Alice letters $i,j$ is $2\delta_{ij}\delta_{bd}-\delta_{ib}\delta_{jd}$. For $b=d$ use $i=j$ with multiplier $2-\delta_{ib}$; for $b\ne d$ use $(i,j)=(b,d)$ with multiplier $-1$. In either case $i+j=b+d$. Multiply also by the two Pauli-product signs and sum over the intermediate labels. This determines all four blocks using only integers.

For $\ell=3,4,5$ each block $M$ satisfies $M>I$. The [exact finite calculation](../../code/scripts/check_qutrit_aklt.py) computes an integer triangular matrix $T$ for each block and checks strict diagonal dominance with positive diagonal of $65536^2(M-I)-TT^T$. The smallest integer dominance margins over the four blocks at the three lengths are respectively $4\,289\,360\,930$, $4\,256\,653\,926$, and $4\,057\,504\,312$. This calculation is an integer certificate, with no floating-point eigenvalue test.

Finally $\mathcal G_{r+s}\subset\mathcal G_r\otimes\mathcal G_s$ by multiplication of two-by-two matrices. Every $n\ge3$ is a sum of $3,4,5$. Positivity on the tensor product of the corresponding block spaces implies positivity on $\mathcal G_n$ with Bob unrestricted. In fact $\|f_p\|^2\le3^\ell$, so the compression is bounded below by $3^{-n}I$. Strict positivity of the three finite pullbacks also persists for site tensors sufficiently close to the AKLT tensor, uniformly in the full chain length by the same partition argument.

### A four-site end condition

There is a second way to pass from finite chains to arbitrary length. It also allows the tensors after the first four sites to be arbitrary two-by-two matrices. Let $J_n$ denote the pullback in the virtual matrix-entry basis and $J_{yy}$ its diagonal block at output qubit $y$. For the AKLT tensor the two finite assertions are
$$
 J_3\succ0,\qquad 2(J_4)_{00}-(J_4)_{11}\succ0 .
$$
To use integer coordinates, take the unitarily equivalent physical matrices $Z,\sqrt2 E_{01},\sqrt2 E_{10}$. Virtual similarity by $C=\operatorname{diag}(\sqrt2,1)$ gives $Z,2E_{01},E_{10}$. If $J'$ denotes this integer pullback, then $J'_{yy}=C_{yy}^2(C^{-1}\otimes I)J_{yy}(C^{-1}\otimes I)$. Hence the second assertion follows from $J'_{00}-J'_{11}\succeq I$. The [Lean calculation](../../code/lean/NPTEnt/Certificate/QutritAKLT.lean) proves this bound on the full $162$-dimensional matrix and $J'_3\succeq I$ on the full $108$-dimensional matrix. It checks the integer Gram remainders by diagonal dominance. The identification with the physical pullbacks and the extension in length are the following mathematical arguments.

Conjugation by a qubit unitary mixes the three traceless Pauli matrices by a unitary change of physical basis. These changes are accompanied by conjugate changes on Bob. Thus $3\langle e|J_4|e\rangle-\operatorname{Tr}_{\rm out}J_4\succ0$ for all six eigenvectors $e$ of the three Pauli matrices. The identity
$$
 J_4=\tfrac13\sum_e P_e\otimes
       (3\langle e|J_4|e\rangle-\operatorname{Tr}_{\rm out}J_4)
$$
follows by expansion in the qubit Pauli basis. In particular the output boundary qubit separates from the joint input-boundary and Bob system. The next site takes every positive qubit factor to a separable operator by (1). This property holds for *any* choice of its three two-by-two matrices: $D_x$ has rank at most two, and at rank one the output is a product of positive operators. Iterating proves positivity for every continuation of this four-site end.

Eight consecutive AKLT sites also suffice in the interior of an otherwise arbitrary chain of bond dimension two. Apply the preceding decomposition to the outer end of each of the two four-site halves, using the reversed chain on the left. For any choice of these two outer qubit rays the remaining tensors are positive on their respective inner qubits and Bob sites. Contracting the two inner indices is compression of their tensor product against a maximally entangled virtual vector, so the resulting Bob operator is positive. This gives a decomposition of $J_8$ into a product of two outer boundary projectors and a positive Bob operator. Both ends can now be continued by arbitrary site tensors using (1). These results concern the specified matrix product spaces; the Werner conjecture allows arbitrary local Schmidt vectors.

## An equivalent question about singlet pairings

On $2s$ sites let $m_M$ be the product of the normalized qutrit singlets $f=\sum_i|ii\rangle/\sqrt3$ on the edges of a perfect matching $M$. Here each bond pairs a fundamental and a conjugate representation, or equivalently a pair of real vector representations of $SO(3)$. The [singlet reduction](qutrit-werner-reductions.md) proves that the all-copy Werner conjecture is equivalent to its restriction to vectors whose local Schmidt vectors are linear combinations of the $m_M$. In fact it suffices to allow matchings across one fixed partition into $s+s$ sites: these are exactly the vectorizations of permutation operators in the reduction.

One may replace the matching span by the span of site permutations of a single periodic AKLT state at each length. Indeed its coefficients are $\operatorname{Tr}(\sigma_{i_1}\cdots\sigma_{i_{2s}})$ in a Cartesian basis. Place the two sites of each matching edge consecutively in the trace and sum over the two possible orders within every pair. Using $\sigma_i\sigma_j+\sigma_j\sigma_i=2\delta_{ij}I$, the sum is $2^{s+1}$ times the product of Kronecker deltas for the matching. Thus the permutation orbit spans all the required matching vectors. The converse implication for the all-copy statement is immediate since these are physical vectors.

**Proposition.** For any two perfect matchings $M,N$ on any even number of sites, $Y_{2s}$ compressed to $\operatorname{span}(m_M,m_N)$ on Alice is positive with Bob unrestricted. One may also take arbitrary tensor products of such two-dimensional spaces on disjoint groups of sites.

The two matchings form a disjoint union of alternating cycles; a shared edge is a cycle of length two. Write $K_{MN}=\langle m_M|Y_{2s}|m_N\rangle$ as an operator on Bob and $D_M=K_{MM}$. Positivity of the two-by-two block matrix amounts to $\|D_M^{-1/2}K_{MN}D_N^{-1/2}\|\le1$. All three operators factor over the alternating cycles. For a shared edge the normalized operator is the identity. On any edge of $M$, $D_M$ has factor
$$
 D_f=\tfrac83 I+|f\rangle\langle f|.
$$
This follows by expanding the two Werner factors on the normalized Bell vector. On a cycle of length $2L$ we therefore have $D_M,D_N\succeq(8/3)^L I$.

Let $R=2I-F$. In cyclic order around a nontrivial alternating cycle, contraction of the two matching vectors gives
$$
 K_{MN}=3^{-L}\operatorname{Tr}_v(W_{v1}R_{v2}W_{v3}R_{v4}\cdots W_{v,2L-1}R_{v,2L})
$$
up to reversing the orientation or exchanging the two matchings. Indeed the two virtual indices at a vertex are identified with its incident matching edges. Reading them successively uses the blocks $W_{ij}$ in one order and $W_{ji}$ in the next, and transposition on the virtual qutrit takes $W$ to $R$.

To bound this cycle, keep its first two and last two factors together. Writing $P=|u\rangle\langle u|$, the endpoint identities are
$$
 \operatorname{Tr}_v(W_{v1}R_{v2}^2W_{v1})=35I+16P_{12},\qquad
 \operatorname{Tr}_v(R_{v2}W_{v1}^2R_{v2})=40I+P_{12}.
$$
For example $R^2=5I-4F$, $W^2=4I-P$, and $\operatorname{Tr}_v(P_{v1}F_{v2})=P_{12}$. The norms of the displayed operators are $83$ and $43$. For operators $A,T,B$ on a tensor product, $\|\operatorname{Tr}_v(ATB)\|\le\|\operatorname{Tr}_v(AA^*)\|^{1/2}\|T\|\|\operatorname{Tr}_v(B^*B)\|^{1/2}$ by Cauchy–Schwarz in the direct sum over a basis of $v$. Since $\|W\|=2$, $\|R\|=3$, we get
$$
 \frac{\|K_{MN}\|}{(8/3)^L}
 \le \frac{\sqrt{83\cdot43}}{64}\left(\frac34\right)^{L-2}<1
 \qquad (L\ge2).
$$
This proves the proposition on each cycle and hence on their union. Tensor products of the positive compressions give the last assertion.

The [Schur complement argument](qutrit-werner-schur.md) in fact permits one of the two spanning vectors to be arbitrary if the other is a single matching. The unresolved case in this formulation is interference among general superpositions of matchings. A two-dimensional Schmidt space may require many matchings to describe its two spanning vectors.

### Superpositions of many pairings

For matchings across a fixed partition into two sets of $s$ sites, index the matchings by permutations $\pi\in\mathfrak S_s$. Write $c=\sqrt{83\cdot43}/64$ and $a=3/4$. Define $w(\pi)$ as a product over the cycles of $\pi$, with weight $1$ for a fixed point and $ca^{L-2}$ for a cycle of length $L\ge2$. The alternating-cycle estimate gives
$$
 \|D_\pi^{-1/2}K_{\pi\tau}D_\tau^{-1/2}\|\le w(\pi^{-1}\tau).
$$
For any set $\mathcal C$ of matchings such that
$$
 \max_{\pi\in\mathcal C}\ \sum_{\tau\in\mathcal C\setminus\{\pi\}}
                   w(\pi^{-1}\tau)<1,                                      \tag{2}
$$
the compression to the whole span of $\{m_\pi:\pi\in\mathcal C\}$ on Alice is strictly positive, with Bob unrestricted. Indeed, after normalizing by the diagonal blocks, bound each off-diagonal quadratic term by $w(\pi^{-1}\tau)(\|v_\pi\|^2+\|v_\tau\|^2)$. This also proves that the matching vectors in such a set are linearly independent.

In particular, for all sufficiently large $s$ there exist such sets of size at least $(4/3)^s/[16(s+1)]$. To see this, let $k(\pi)$ count all cycles, including fixed points. Each cycle contributes at most $2a^L$, so $w(\pi)\le a^s2^{k(\pi)}$. For a uniform permutation, $\mathbb E\,2^{k(\pi)}=s+1$: the left side counts, in expectation, subsets preserved by $\pi$, and the subsets of each fixed size contribute one. Choose $M=\lfloor (4/3)^s/[2(s+1)]\rfloor$ independent uniform permutations. The expected sum of all ordered off-diagonal weights is at most $M(M-1)(s+1)a^s<M/2$. In some realization, deleting all rows of total off-diagonal weight at least one therefore leaves more than $M/2$ permutations. The remainder has no repetitions and satisfies (2). For an explicit example, the powers of a cyclic shift on a prime number $s\ge11$ of sites satisfy (2), since all their nonidentity differences are single $s$-cycles and $(s-1)ca^{s-2}<1$.
