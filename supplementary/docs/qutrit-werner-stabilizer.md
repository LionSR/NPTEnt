# A qutrit stabilizer formulation of a possible Werner counterexample

Let $F$ be the swap and let $u=\sum_{j=0}^2|jj\rangle$. The qutrit Werner state $\rho=(2I-F)/15$ has partial transpose $(2I-|u\rangle\langle u|)/15$. It is distillable precisely if some tensor power of this partial transpose is negative on a vector of Schmidt rank at most two. The following sufficient condition for distillability involves a single-qutrit input state. [Dür, Cirac, Lewenstein and Bruß](https://arxiv.org/abs/quant-ph/9910022)

Write $A_0|j\rangle=|-j\rangle$ in $\mathbb F_3$, and put
$$
 |S\rangle=(|1\rangle-|2\rangle)/\sqrt2,\qquad
 \sigma=(2I-A_0)/5=(I+2|S\rangle\langle S|)/5 .
$$
Its fidelity with $S$ is $3/5$. There is a direct physical relation. The unitary permutation $|x,s\rangle\mapsto|s+x,s-x\rangle$ conjugates $A_0\otimes I$ to $F$, so it takes $\sigma\otimes I/3$ to $\rho$.

**Proposition.** If a qutrit stabilizer decoding and postselection takes $\sigma^{\otimes n}$ to a one-qutrit state $\tau$ with $\langle S|\tau|S\rangle>3/5$, then $\rho$ is $n$-copy distillable.

For $v\in\mathbb F_3^2$ let $D_v$ be the Weyl displacements, and put $A_v=D_v A_0D_v^*$. The discrete Wigner weights are $w_\eta(v)=\operatorname{Tr}(\eta A_v)/3$. The identities $\operatorname{Tr} A_v=1$ and $\operatorname{Tr}(A_v A_w)=3\delta_{vw}$ give
$$
 w_\sigma(v)=(2-3\mathbf1_{v=0})/15.
$$
Exactly the same numbers are the signed error weights of the linear map
$$
 \Phi(X)=\sum_v w_\sigma(v)D_v X D_v^*=(2\operatorname{Tr}(X)I-X)/5 .
$$
Indeed, the uniform Weyl average is completely depolarizing. The normalized Choi matrix of $\Phi$ is $\rho^\Gamma$.

To see that postselection respects this correspondence, decode by a Clifford unitary and read the computational coordinates of $n-1$ qutrits, retaining a specified outcome $q$. Clifford conjugation changes Wigner labels by an affine symplectic transformation. For a centered transformation with linear part $M$, the unnormalized output weights at a logical point $y$ are
$$
 t(y)=\sum_{p\in\mathbb F_3^{n-1}} w_\sigma^{\otimes n}\big(M^{-1}(q,p,y)\big).       \tag{1}
$$
The sum over the momenta follows from $\sum_p A_{(q,p)}=3|q\rangle\langle q|$ on each measured qutrit. A displacement simply shifts the outcome or logical point. For the map $\Phi^{\otimes n}$, conjugate the input and output by inverse Cliffords so that Weyl error labels undergo the same linear transformation. Initialize the $n-1$ ancillary inputs in $|0\rangle$, and project their outputs onto $|q\rangle$. Errors with position shift $q$ survive with all phases cancelling in the conjugation action. The induced map on the logical qutrit thus has precisely the error weights (1). An extra output displacement realizes any shift of the logical points. At the level of Choi matrices these are local linear filters on opposite parties.

Consequently the normalized filtered Choi matrix $J$ is Bell diagonal with weights $w_\tau(y)=t(y)/\sum_z t(z)$. Its eigenvalue at the normalized Bell vector $u/\sqrt3$ is
$$
 w=w_\tau(0)=(1-2\langle S|\tau|S\rangle)/3.
$$
Twirling $J$ by $\bar U\otimes U$ gives eigenvalue $w$ there and $(1-w)/8$ on its orthogonal complement. The normalized Schmidt-rank-two vector $(|00\rangle+|11\rangle)/\sqrt2$ has squared Bell overlap $2/3$, so its expectation is $(15w+1)/24$. This is negative when the fidelity exceeds $3/5$. Averaging and the local filters then give a Schmidt-rank-two violation on the original $n$ copies.

## A closed family for small stabilizer projections

Let $\mathcal P$ be the convex hull of the twelve pure qutrit stabilizer states and the nine translates $D_v\sigma D_v^*$. A stabilizer code projection from $j$ inputs to one output fixes the eigenvalues of $j-1$ independent commuting Weyl operators and identifies their joint eigenspace with one qutrit by a Clifford decoding.

**Proposition.** Every such projection on two or three inputs from $\mathcal P$ has normalized output in $\mathcal P$ whenever the branch has positive probability. The same holds for any tree of these operations, of arbitrary size.

It suffices to prove the assertion on vertices, since normalized postselection takes a mixture to a mixture of the nonzero branches with their updated probabilities. A centered Clifford fixes parity, so any single-qutrit Clifford permutes the nine translates of $\sigma$.

Start with two inputs. A one-site check simply retains the other input. For a two-site check, local Cliffords put its eigenspace in the form spanned by $|j,j+h\rangle$ for $j\in\mathbb F_3$. Decoding takes the entrywise product of the first input with the translated second input. A pure stabilizer input in the computational basis produces a computational basis output. Each of the other pure stabilizer inputs is flat in that basis with quadratic phases, so its entrywise action is proportional to a diagonal Clifford conjugation, up to translation. For two translates of $\sigma$, absorb the displacements into the outcome and output Clifford. The matrix to be multiplied with its translate is
$$
 5\sigma=\begin{pmatrix}1&0&0\\0&2&-1\\0&-1&2\end{pmatrix}.
$$
If $h\ne0$ the output is diagonal. If $h=0$ the normalized output has diagonal $(1,4,4)/9$ and entries $1/9$ in positions $(1,2),(2,1)$. This is a stabilizer mixture: assign weight $1/3$ to each of $|1\rangle,|2\rangle$ and weight $1/9$ to each of the three stabilizer vectors $(|0\rangle+\omega^t|1\rangle+\omega^t|2\rangle)/\sqrt3$, where $\omega=e^{2\pi i/3}$ and $t\in\mathbb F_3$.

For three inputs, any pure stabilizer input can first be contracted into the decoder. In detail, put that state in the computational basis. Among the two checks, choose generators so that at most one has a nonzero position shift on that input. If neither does, both descend to commuting checks on the other inputs. If one does, its three spectral-projector terms place the fixed input in three mutually orthogonal basis states, giving an isometry, up to normalization, from the space selected by the remaining check. This last isometry is Clifford on the surviving logical qutrit: logical Weyls extend by powers of the fixed site's diagonal Weyl to commute with the removed check. Thus contraction gives either a two-input stabilizer projection, or a stabilizer output when the remaining constraints have smaller image. Equivalently, projecting a pure stabilizer Choi vector on a stabilizer input gives a pure stabilizer Choi vector or zero, by the commuting Pauli measurement rule.

It remains to consider three translates of $\sigma$; the displacements can again be absorbed into the syndrome and logical frame. Let $L\subset(\mathbb F_3^2)^3$ be the two-dimensional isotropic space of checks. If a nonzero check has weight one or two, impose it first. A weight-two check replaces its two inputs by one by the preceding calculation, and the remaining check finishes the projection. A weight-one check consumes one input.

Otherwise each coordinate map $L\to\mathbb F_3^2$ is bijective, since a nonzero element in its kernel would have weight at most two. For a fixed syndrome the nine logical Wigner numerators are indexed by the nine translates $z+L$ in an affine translate of $L^\perp$; here orthogonality is symplectic. Up to a common factor they are
$$
 T_z=\sum_{a\in L}\prod_{j=1}^3 (2-3\mathbf1_{z_j+a_j=0}).
$$
For each $j$ the forbidden value occurs at a single $a_j'\in L$. Expanding the product gives a constant $36$, an additional $18$ for each coinciding pair of points $a_i',a_j'$, and a subtraction of $27$ if all three coincide. In particular $T_z\ge36$. For a given pair $i,j$, coincidence means that $z+L$ contains an error supported on the remaining physical qutrit. There is exactly one such error at a prescribed syndrome, since the restriction of the syndrome map to that site is bijective. Hence $\sum_z T_z\le9\cdot36+3\cdot18=378$.

The probability of each outcome in each of the four stabilizer bases is the sum of the three Wigner weights on its affine line. It is at least $108/378>1/4$. This implies that the output is a stabilizer mixture. Indeed, write $p_{b,j}$ for these twelve probabilities and choose numbers $0\le c_b\le\min_j p_{b,j}$ with $\sum_b c_b=1$. Assign the stabilizer projector $(b,j)$ the weight $p_{b,j}-c_b$. These weights sum to one, and mutual unbiasedness gives the prescribed probabilities in all four bases, which determine the state.

Every state of $\mathcal P$ has Strange-state fidelity at most $3/5$. More strongly, its Bell-diagonal operator with the same weights is nonnegative on all Schmidt-rank-two vectors. Stabilizer states have nonnegative Wigner weights, and a translate of $\sigma$ gives a local unitary conjugate of $\rho^\Gamma$. Thus the corresponding tree encodings cannot yield a Werner violation even when the other party's filter is arbitrary. To see this last assertion, compress the input side of the Choi matrix to the encoding. Each Weyl error takes its code to one orthogonal syndrome subspace on the output side. The compression is block diagonal in those subspaces, with the Bell weights (1) in each block. Projection to a syndrome subspace is local and preserves the Schmidt-rank bound.

The argument gives a sufficient condition for a counterexample and excludes the stated class of protocols. It leaves unrestricted stabilizer codes, as well as general Schmidt-rank-two witnesses, open. These derivations have no Lean formalization.
