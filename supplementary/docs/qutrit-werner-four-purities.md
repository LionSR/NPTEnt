# Four qutrits and low-order replica tests

Let $u=\sum_{i=0}^2|ii\rangle$, $P=uu^*/3$, and
$Y_n(t)=(I-3tP)^{\otimes n}$. Write
$q_n(X)=\langle\operatorname{vec}X,Y_n(1/2)\operatorname{vec}X\rangle$, with unnormalized vectorization. A rank-two projection refers to a Hermitian orthogonal projection on the space of $n$ qutrits.

## Four-copy identity

Let $E$ be a rank-two projection on four qutrits and put $\rho=E/2$. In a product qutrit Weyl basis, with identity included once per site and phases omitted, set
$$
 A_j=\sum_{\mathrm{wt}(D)=j}|\operatorname{Tr}(\rho D)|^2,\qquad
 B_j=\frac12\sum_{\mathrm{wt}(D)=j}\operatorname{Tr}(E D E D^*).
$$
Then
$$
 \frac12 q_4(E)=\frac18-\frac14 A_1+\frac1{18}(B_2-A_2).\tag{1}
$$
In fact, $A_0=1$, $\sum A_j=81/2$ by Parseval, and for $0\le i\le4$,
$$
 B_i=\frac{2}{81}\sum_{j=0}^4 A_j[z^i](1+8z)^{4-j}(1-z)^j .
$$
To see the last identity, expand $\rho$ in the Weyl basis and conjugate by all Weyls of a given weight. Conjugation by the eight nonidentity one-site Weyls contributes the character sum $8$ on the identity and $-1$ on every nonidentity Weyl. Finally $q_4(E)/2=(2/81)\sum_j(-1/2)^{4-j}A_j$, since the map $X\mapsto X-\operatorname{Tr}(X)I/2$ has eigenvalues $-1/2$ and $1$ on the scalar and traceless matrices. These three identities give (1).

Each summand of $B_2-A_2$ equals $\|EDE-\operatorname{Tr}(\rho D)E\|_F^2/2$. Also $A_1=\sum_{i=1}^4(3\operatorname{Tr}(\rho_i^2)-1)$, where $\rho_i$ is the one-site marginal. Consequently $q_4(E)\ge0$ whenever
$$
 \sum_{i=1}^4\operatorname{Tr}(\rho_i^2)\le\tfrac32 .
$$
In particular $q_4(E)\ge1/4$ when all four marginals equal $I/3$. This statement concerns projectors at length four. Reduction from arbitrary Schmidt rank two to projectors can require additional copies. For the remaining four-copy projectors, (1) asks for the lower bound $B_2-A_2\ge(9/2)A_1-9/4$.

## Positive matrices of rank at most two

For any positive $X$ of trace one and rank at most two, let $a_j=\sum_{\mathrm{wt}(D)=j}|\operatorname{Tr}(XD)|^2$ and $b_j=\sum_{\mathrm{wt}(D)=j}\operatorname{Tr}(XD XD^*)$. Keeping the two independent quadratic quantities $\operatorname{Tr}X^2$ and $(\operatorname{Tr}X)^2$ in the preceding Weyl calculation gives
$$
 q_4(X)=\frac23\operatorname{Tr}X^2-\frac{13}{48}
            -\frac{a_1}{8}+\frac{2b_2-a_2}{36}.
$$
The weight-two term $2b_2-a_2$ is nonnegative since $X^{1/2}D X^{1/2}$ has rank at most two, and $|\operatorname{Tr}H|^2\le2\|H\|_F^2$ for every such matrix $H$. Using $a_1=3\sum_i\operatorname{Tr}X_i^2-4$ yields the sufficient condition
$$
 \sum_i\operatorname{Tr}X_i^2 \le \frac{16}{9}\operatorname{Tr}X^2+\frac{11}{18}.
$$
Here $X$ is the coefficient matrix of the tested vector $\operatorname{vec}X$. The endpoint conjecture also includes coefficient matrices that are not positive.

## An exact obstruction to the two-replica moment test

Purify $E/2$ by a qubit $R$, writing the purification as $v$. On two identical replicas let $F_R,F_i$ swap the reference qubits and the respective qutrits. The projector form for $E/2$ is the expectation in $v^{\otimes2}$ of
$$
 G_n(t)=F_R\prod_{i=1}^n(I-tF_i).
$$
This follows by expanding in subsets, since the reference swap turns the purity of a retained subset into the purity of its physical complement. In particular if $p_j$ denotes the probability of precisely $j$ antisymmetric physical swap outcomes on $v^{\otimes2}$, the reference swap sign equals $(-1)^j$ by simultaneous exchange of the full replicas. Its mean is $1/2$, the reference purity, so $p_1+p_3=1/4$. Thus
$$
   q_4(E)=\frac14\sum_{j=0}^4(-3)^j p_j
         =2(p_2+10p_4-3p_3).
$$
The last equality uses the reference purity and $\sum_jp_j=1$.

Construct a two-replica density $\Omega$ on four physical qutrit sites with one reference qubit. Choose an integer $j=0,\ldots,4$ with probabilities
$$
 (p_0,p_1,p_2,p_3,p_4)=(1/2,1/12,1/4,1/6,0)
$$
and a uniform subset $S\subseteq[4]$ of size $j$. At each site of $S$ use the normalized antisymmetric projector on the two copies. At every other physical site use the normalized symmetric projector. Use the reference projector with swap sign $(-1)^j$. Take the tensor product for these choices and then average. This density is supported on the global symmetric subspace. Its reference marginal is $I/4$, since the odd probability is $1/4$.

Let $\Gamma$ transpose the second entire replica. The operator $\Omega^\Gamma$ is positive. To verify this, decompose each site into its normalized Bell projector and its orthogonal complement. For a swap sector of sign $s\in\{-1,1\}$ in dimension $d$, the transposed sector has Bell mass $s/d$ and complementary mass $1-s/d$. Accordingly the generating polynomial for the physical Bell count, conditional on the previous choice $j$, is $(2+z)^{4-j}(4-z)^j/81$. Multiply by $(-1)^j/2$ for the reference Bell sector or $1-(-1)^j/2$ for its complement, then average over $j$. The resulting masses are as follows.

|Reference sector|0 physical Bells|1|2|3|4|
|---|---:|---:|---:|---:|---:|
|Bell|0|13/81|2/27|1/108|1/162|
|Complement|16/27|1/9|0|5/108|0|

Permutation symmetry makes the weights within each row and column equal on the individual patterns, and local isotropic invariance makes the density scalar in each pattern. Thus the signs displayed prove positivity. Nevertheless
$$
 \operatorname{Tr}(\Omega G_4(t))=\sum_{j=0}^4 p_j(-1)^j(1-t)^{4-j}(1+t)^j .
$$
This is $-1/8$ at $t=1/2$, and $-155/4096$ at $t=3/8$. Such an operator cannot be a convex combination of actual doubled purifications with maximally mixed reference if the four-copy conjecture holds. It rules out a proof based only on the stated two-replica tests.
