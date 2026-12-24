# An eight-input stabilizer test at the qutrit Werner endpoint

The partial transpose of $\rho=(2I-F)/15$ is Bell diagonal with signed weights $w(0)=-1/15$ and $w(v)=2/15$ at the other eight points of $\mathbb F_3^2$. These are the discrete Wigner weights of the qutrit state $\sigma=(I+2|S\rangle\langle S|)/5$, where $S=(|1\rangle-|2\rangle)/\sqrt2$. A qutrit stabilizer code on Alice splits the compressed Werner operator into orthogonal syndrome blocks on Bob. The logical Bell weights in each block are precisely the postselected logical Wigner weights of the same stabilizer decoding on $\sigma^{\otimes n}$. In particular Bob's two test vectors may be completely arbitrary. [Derivation of the correspondence](qutrit-werner-stabilizer.md)

Consider the convex hull $\mathcal P$ of the twelve one-qutrit pure stabilizer states and the nine Weyl translates of $\sigma$. Every member yields a two-block-positive logical Bell operator. This follows from nonnegative weights for a stabilizer state and the one-copy Werner inequality for a translate of $\sigma$.

**Finite calculation.** Every projection of at most eight qutrits onto a single logical qutrit by a stabilizer code sends inputs from $\mathcal P$ into $\mathcal P$ on every branch of positive probability. Consequently arbitrary trees of these projections, with at most eight inputs and one output at each vertex, obey the endpoint inequality at every total length. In particular it holds for every two-dimensional Alice space inside any one-logical-qutrit stabilizer code of length at most eight, with arbitrary Bob. The calculation uses Danielsen's classification of qutrit stabilizer graph states and integer Fourier transforms. It has not been formalized in Lean. [Danielsen's classification](https://arxiv.org/abs/1106.2428) · [Graph database](https://www.codetables.de/larsed/nonbinary/)

It suffices to use identical $\sigma$ inputs and connected graphs. Indeed, displacements change only the syndrome and logical frame, and centered single-qutrit Cliffords fix $\sigma$ because they fix the origin's parity operator. A pure stabilizer input contracts a stabilizer Choi vector to a stabilizer Choi vector on fewer sites or to zero. If the output vertex then separates off, the output is a pure stabilizer state. Otherwise the remaining Choi vector, maximally entangled on the output site, describes a code of smaller length. A disconnected component without the output multiplies the branch by a scalar. Induction on the input count and convexity of unnormalized postselection therefore cover all of $\mathcal P$ and all trees stated above.

Here is the Fourier computation. Take an indecomposable graph on $n+1$ vertices and designate each vertex in turn as logical. Write $M$ for the adjacency matrix after deleting this vertex and $\beta$ for the nonzero column of edges incident to it. A graph-state phase-space stabilizer has pairs $(x,Gx)$. Its physical projection is the normalizer of the code and has coordinates
$$
                  (s,Ms+c\beta),\qquad s\in\mathbb F_3^n,\quad c\in\mathbb F_3.
$$
The check subgroup additionally requires $c=0$ and $\beta\cdot s=0$, since these conditions give the identity at the logical vertex. The single-site Fourier transform of the signed Bell distribution is one at zero and $-1/5$ everywhere else. Thus, up to a common positive normalization, the syndrome-resolved Bell weights are the Fourier transform on $\mathbb F_3^{n+1}$ of
$$
    (s,c)\longmapsto(-1)^k 5^{n-k},\qquad
    k=\#\{i:(s_i,(Ms+c\beta)_i)\ne(0,0)\}.
$$
This follows also by Fourier inversion on a coset: summing the physical signed error weights along a check coset keeps exactly the characters in the normalizer. A character labelled by $(a,b)$ has value $\omega^{a\cdot s+bc}$, where $\omega^3=1$ and $\omega\ne1$. Grouping characters with the same restriction to the check subgroup makes one array of nine at $(a+j\beta,b)$ as $j,b$ range over $\mathbb F_3$. These are linear coordinates on the logical affine plane. In particular its four parallel classes of affine lines are the four stabilizer measurement bases.

For each unnormalized array $t$, put $L_{b,j}$ equal to its sum on line $j$ in basis $b$. A sufficient and necessary test for a nonnegative multiple of a stabilizer mixture is
$$
              \sum_b \min_j L_{b,j}\ \ge\ \sum_v t(v),
              \qquad \sum_v t(v)\ge0 .
$$
Indeed choose constants $c_b\le\min_j L_{b,j}$ summing to the total mass and put weights $L_{b,j}-c_b$ on the twelve line states. Their sum gives precisely $t$ since each point is on four lines and each pair of different points is on exactly one. Conversely each line state obeys the inequality and the left side is concave. If the first test fails, choose a point $v$ of minimal weight and put $a=\max(0,-t(v))$. Subtract $a(2{\bf1}-3e_v)$ and test the remainder. Passing this test is an explicit positive decomposition in $\mathcal P$, since the subtracted direction is fifteen times the Wigner vector of a translate of $\sigma$.

| Inputs | Connected representatives | Logical blocks, counting all roots | Blocks requiring the second test |
|---:|---:|---:|---:|
| 1 | 1 | 2 | 2 |
| 2 | 1 | 9 | 0 |
| 3 | 3 | 108 | 4 |
| 4 | 5 | 675 | 0 |
| 5 | 21 | 10,206 | 12 |
| 6 | 73 | 124,173 | 120 |
| 7 | 659 | 3,843,288 | 490 |
| 8 | 17,589 | 346,204,287 | 4,572 |

All remainders pass. The [verifier](../../code/scripts/check_qutrit_stabilizer_codes.py) expects Danielsen's compressed table as its argument, checks its SHA-256 digest and the exact coverage at each length, and uses NumPy integer arrays. Fourier coefficients are represented in the basis $1,\omega$. Each intermediate scalar represents at most $3^{n+1}$ original summands of magnitude at most $5^n$. The final transforms, line sums and the subsequent subtractions fit in signed 64-bit integers for $n\le8$. The original classification table is available from its author's [database](https://www.codetables.de/larsed/nonbinary/).

## A test for codes of arbitrary length and dimension

Let $L$ be an isotropic check space of dimension $n-k$ and $N=L^\perp$ its symplectic orthogonal complement. Compression on Alice to its $3^k$-dimensional code removes all Weyl terms outside $N$. For $v\in N$ the restricted Weyl on Alice, tensored with its complex conjugate on Bob, gives a genuine representation of the additive group $N$, since the two phases cancel. Its character is zero away from the identity by the trace on Bob, and its dimension is $3^{n+k}=|N|$. Thus the compressed operator is positive precisely if the Fourier transform on $N$ of $(-1/5)^{\operatorname{wt}v}$ is pointwise nonnegative.

A stronger sufficient condition gives separability of the entire compression:
$$
                \sum_{v\in N\setminus\{0\}} 5^{-\operatorname{wt}v}\le1 .
$$
To see this, collect $v,-v$ in the Weyl expansion. For a product unitary $U=U_A\otimes U_B$, the operators $2I\pm(U+U^*)$ are positive and diagonal in a product basis. The weight bound provides the identity terms for exactly this decomposition, leaving a nonnegative multiple of the identity.

For a uniform random stabilizer code the expected sum is
$$
 \frac{3^{n+k}-1}{9^n-1}\big((13/5)^n-1\big).
$$
The finite symplectic group acts transitively on nonzero vectors, and there are eight nonzero letters per site. In particular below any fixed rate $k/n<\log_3(15/13)$ bounded away from that threshold, the probability of failing this sufficient test decays exponentially. The finite calculation above uses the signed Fourier coefficients even when this absolute weight bound fails.
