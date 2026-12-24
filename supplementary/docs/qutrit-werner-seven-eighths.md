# The Schmidt number of a randomly positioned qutrit pair

Let $P=|\Phi_3\rangle\langle\Phi_3|$, $\tau=I/9$, and
$$
 Z_n(p)=(1-p)\tau^{\otimes n}+\frac p n\sum_i P_i\otimes\tau_{\widehat i}.
$$
Schmidt number refers to the bipartition $A^n:B^n$. It is at most three by this decomposition. The question whether it is three at $p=7/8$ for all $n$ remains open here. By the [threshold identity](qutrit-werner-boundary.md), an affirmative answer would make the qutrit Werner state $(8I-3F)/63$ undistillable at every finite length, where $F$ exchanges Alice and Bob.

## A sufficient inequality at the exact parameter

Write $Q_n(t)=(I-3tP)^{\otimes n}$ and $a=1-t/3$. Directly,
$$
  \operatorname{Tr}(Q_n(t)Z_n(7/8))=a^{n-1}(1-8t/3).
$$
At $t=3/8$ this is exactly zero. Strict positivity of $Q_n(3/8)$ on every unit Schmidt-rank-at-most-two vector would therefore prove the desired Schmidt-number assertion at that length. Compactness then even permits subtracting a small multiple of the identity. The margin may depend on $n$. In terms of the joint spectral projections $\Pi_j$ for exactly $j$ Bell successes, the sufficient inequality is
$$
 \sum_{j\ \mathrm{even}}8^{-j}\|\Pi_j v\|^2
 >
 \sum_{j\ \mathrm{odd}}8^{-j}\|\Pi_j v\|^2 .
$$
Nonnegativity alone at the exact parameter allows decompositions supported on zeros.

An unconditional restriction on such decompositions holds for every $n$. In any putative decomposition of $Z_n(7/8)$ into unit vectors of Schmidt rank at most two, there must be components on which both single-qutrit marginals have rank three at no fewer than sixteen sites. Their total probability must be at least
$$
                \frac{13}{414}\left(\frac{2794}{3195}\right)^{n-1}.
$$
To see this take $t=401/1065>3/8$, for which the [fifteen-copy bound](qutrit-werner-boundary.md) proves two-block positivity through fifteen sites. If a local marginal of either party has rank at most two, compress to its support there. In the two-dimensional support the projected Bell vector has squared norm $2/3$, so the compression of $I-3tP$ is positive. Its partial transpose is positive by compression of $I-tF$. The $2\times3$ PPT criterion makes this factor separable. Contracting its product terms preserves Schmidt rank at most two. Iterating leaves at most fifteen unrestricted sites for each component outside the stated event, giving nonnegative expectation. On every component the expectation is at least $-(3t-1)$ by the spectrum of $Q_n(t)$. Its expectation on the mixture is $-(13/3195)(2794/3195)^{n-1}$, which proves the bound. A basis can be chosen separately for every site, party and component. [The $2\times3$ separability criterion](https://arxiv.org/abs/quant-ph/9605038)

## A finite improvement from the five-copy margin

Tomar's five-copy certificate at $t=47/100$ gives $Q_5(t)\succeq sI$ on Schmidt-rank-at-most-two expectations for $s=1/250$. This uses twice the difference between the reported slack and residual, since the coefficient matrix in that certificate has squared norm $1/2$. Applying $Q_5(t)-sI$ directly to the line $Z_5(p)$ gives
$$
 p_5\le b=\frac{a-s/a^4}{8t/3}
   =\frac{1026859476493}{1540529182456}<\frac23 ,
$$
where $p_5$ is the largest parameter of Schmidt number at most two. On $n-5$ discarded sites, project onto orthogonal local vectors to remove every Bell term there. The conditional odds on the retained sites are $5p/[n(1-p)]$. Consequently
$$
 \operatorname{SN}(Z_{18}(p))=3
 \quad\text{if}\quad p>\frac{18b}{18b+5(1-b)}
  =\frac{6161156858958}{7017273035563}<0.878 .
$$
At $7/8$ this proves the assertion through seventeen sites. At eighteen the retained parameter is $35/53<b$. Even replacing $s$ by the true largest scalar margin at $t=47/100$ in this particular test cannot succeed there. A rank-two Bell vector at one site and aligned product vectors at four sites give the upper bound $(1-2t)(1-t)^4<0.004735$ on that margin. The expectation against $Z_5(35/53)$ exceeds $0.00792$. [Tomar, Sections 3.1, 3.6 and 8](https://hexagonmath.org/pdf/2611.00464v1)

## Exact preparation by a completely PPT-preserving operation

For every $n\ge2$ a single maximally entangled qubit pair suffices to prepare $Z_n(1)$ by a completely PPT-preserving channel. The same holds for all $Z_n(p)$ by mixing with white noise. In particular, comparison with the entanglement of one qubit pair by this relaxation cannot certify Schmidt number three, even at $p=1$, where that Schmidt number is known. The output is NPT for $p>1/4$, since on the sector antisymmetric at every site the eigenvalue of $9^n Z_n(p)^\Gamma$ is $1-4p$. Thus a maximally entangled input of Schmidt rank two is minimal under these operations for $n\ge2$ and $p>1/4$.

It suffices to treat $n=2$. Write $R=Z_2(1)$, $P_2^{\rm qubit}=|\Phi_2\rangle\langle\Phi_2|$, and set
$$
 T=\frac1{72}(I-P)\otimes(I-P)+\frac19 P\otimes P.
$$
This is a positive trace-one state. Define a measure-and-prepare channel on the joint input qubits by
$$
 \Lambda(X)=\operatorname{Tr}(P_2^{\rm qubit}X)R+
               \operatorname{Tr}((I-P_2^{\rm qubit})X)T .
$$
For complete PPT preservation it suffices to check that $\Gamma_{\rm out}\Lambda\Gamma_{\rm in}$ is completely positive, where each transpose acts on Bob. Its Choi matrix splits according to the input swap eigenvalues, giving the two conditions $R^\Gamma+T^\Gamma\succeq0$ and $3T^\Gamma-R^\Gamma\succeq0$. Since $P^\Gamma=F/3$, the scaled output eigenvalues are as follows.

| Local swap signs | $81R^\Gamma$ | $81T^\Gamma$ |
|---|---:|---:|
| $+,+$ | $3$ | $3/2$ |
| $+,-$ or $-,+$ | $0$ | $0$ |
| $-,-$ | $-3$ | $3$ |

Both inequalities follow entry by entry. To obtain $Z_n(1)$, place the two output pairs at two distinct uniformly chosen sites and fill the rest with $\tau$. This latter step uses only shared randomness and local operations. The Bell measurement in $\Lambda$ is global. Complete PPT preservation does not imply that this channel is separable.

## Marginals of a single separable state

At $p=7/8$, for every $n$, there exists a state separable across $A^n:B^n$ whose marginals agree *exactly and simultaneously* with those of $Z_n(7/8)$ on every subset of at most $\lfloor n/256\rfloor$ qutrit pairs. The separable state can itself be chosen as a mixture of products of single-pair separable states. Thus even a witness with arbitrary signed coefficients on all these subsets cannot certify entanglement from those data.

Let $S_+$ and $S_-$ be the isotropic twirls of aligned and orthogonal product projectors. Their Bell fidelities are $1/3$ and $0$. The state $(1-x)\tau+xP$ is their affine mixture with coefficient $(1+8x)/3$ on $S_+$. Write $\mu$ for the product Bernoulli law on $n$ signs, with plus probability $1/3$, let $K$ count the plus signs and write $S_e=\bigotimes_i S_{e_i}$. Differentiating the tensor product at $x=0$ gives the exact identity
$$
 Z_n(7/8)=\mathbb E_\mu\left[\frac{21K-5n}{2n}S_e\right].                 \tag{1}
$$
The signed weight has unit mass. Its negative mass $\epsilon_n$ is at most $(5/2)\exp[-nD(5/21\|1/3)]$, by the binomial lower-tail bound, with natural logarithms in the binary relative entropy $D$. Normalizing the positive part produces a separable state at trace-norm distance at most $2\epsilon_n$. The same exponential approximation holds at any fixed $1/4<p\le1$, replacing the coefficient in (1) by $1-4p+12pK/n$ and using the threshold $(4p-1)/(12p)$ in the tail bound. In particular exponential proximity also holds at the known Schmidt-number-three point $p=1$.

For exact agreement of low-order marginals it suffices to replace the signed weights in (1) by an ordinary probability law with the same expectations of all multilinear polynomials of degree at most $r$. By finite-dimensional separation it suffices that the signed functional be nonnegative on every such polynomial $f$ nonnegative on the Boolean cube. Normalize $\mathbb E_\mu f=1$ and denote the resulting probability law $f\mu$ by $\nu$. We must show $\mathbb E_\nu K/n\ge5/21$.

Expand $f$ in the orthonormal product basis generated by $\chi_i=(\mathbf 1_{e_i=+}-1/3)/\sqrt{2/9}$. Its coefficient at $J$ has absolute value at most $(\sqrt2)^{|J|}$ because it equals $\mathbb E_\nu\prod_{i\in J}\chi_i$. For $0<z<1$ it follows that
$$
 \mathbb E_\nu z^K\le
 \left(\frac{2+z}{3}\right)^n
 \sum_{j=0}^r{n\choose j}
       \left(\frac{2(1-z)}{2+z}\right)^j .
$$
Indeed the ratio of the one-coordinate expectations $\mathbb E_\mu(\chi_i z^{\mathbf1_{e_i=+}})/\mathbb E_\mu z^{\mathbf1_{e_i=+}}$ is $\sqrt2(z-1)/(2+z)$. Take $z=5/8$. The sum is bounded by $64^r(1+1/224)^n$, by inserting $(1/64)^j$ in every term. If $256r\le n$ then
$$
 \mathbb E_\nu z^K\le
 \big[(7/8)64^{1/256}(225/224)\big]^n
 < z^{5n/21}.
$$
The strict inequality is the rational comparison $(1575/1792)^{5376}64^{21}<(5/8)^{1280}$. Jensen's inequality now gives $\mathbb E_\nu K/n>5/21$. Separation supplies the claimed probability law. Each matrix element of a marginal of $S_e$ on at most $r$ sites is a polynomial of degree at most $r$, proving simultaneous agreement.
