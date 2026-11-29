# Distillability of a randomly positioned entangled qutrit pair

Let $P$ be the normalized maximally entangled qutrit projector, let $\tau=I/9$, and set
$$
 Z_n(p)=(1-p)\tau^{\otimes n}
    +\frac pn\sum_{i=1}^n P_i\otimes\tau_{\widehat i}.
$$
Let $F_i$ exchange Alice and Bob at the $i$th site and transpose Bob throughout. Then
$$
 W_n=9^n Z_n(7/8)^\Gamma=\frac18 I+\frac{21}{8n}\sum_{i=1}^n F_i .
$$
The joint antisymmetric sector has eigenvalue $-5/2$, so the state is NPT for every $n$.

**Proposition.** A single copy of $Z_n(7/8)$ is distillable for $n\le20$ and is undistillable for $n\ge612$. More generally let
$$
 D=\frac5{21}\log\frac{20}{21}+\frac{16}{21}\log\frac{64}{63}>0 .
$$
For $n\ge2500$, the state is $m$-copy undistillable whenever
$$
           80m e^{-nD}\le 1 .
$$
In particular, the number of copies proved undistillable grows at least exponentially in the internal length $n$. This concerns tensor powers of $Z_n(7/8)$ itself. Its Schmidt number at $n=18$ and the all-copy qutrit Werner conjecture remain undetermined by this argument.

**Proof.** For $0\le t\le1/3$, the maximum expectation of $(I-tF)^{\otimes n}$ on unit product vectors across $A^n:B^n$ equals one. Indeed the map with Choi matrix $I-tF$ is $\Phi_t(X)=\operatorname{Tr}(X)I-tX^{\mathsf T}$, and $\Phi_t(X)\preceq \operatorname{Tr}(X)I$ for $X\succeq0$. It is entanglement breaking. At $t=1/3$ its normalized Choi matrix is the Werner twirl of a pair of orthogonal vectors, and interpolation with $I$ gives the other parameters. To verify the tensor assertion, write $\Phi_t(X)=\sum_j R_j\operatorname{Tr}(M_jX)$ with $R_j,M_j\succeq0$. If a positive map $\Psi$ satisfies $\Psi(Y)\preceq\operatorname{Tr}(Y)I$ on positive $Y$, then for $X\succeq0$,
$$
    (\Phi_t\otimes\Psi)(X)\preceq
    \Phi_t(\operatorname{Tr}_2 X)\otimes I
       \preceq \operatorname{Tr}(X)I .
$$
The first inequality follows by applying the bound for $\Psi$ to each positive conditional operator obtained by testing $M_j$. Induction proves the upper bound. Orthogonal local product vectors attain equality at every site.

For a positive operator $G$ with product-vector expectations at most $L$, the Schmidt decomposition and the triangle inequality after applying $G^{1/2}$ bound its unit Schmidt-rank-$r$ expectations by $rL$. Consequently, for a unit vector of Schmidt rank at most two and $0<s\le\operatorname{arctanh}(1/3)$,
$$
  \exp\!\left(-s\left\langle\sum_iF_i\right\rangle\right)
  \le \left\langle e^{-s\sum_i F_i}\right\rangle
  \le 2(\cosh s)^n .
$$
The first inequality is Jensen's inequality in the spectral measure of the sum, and the second uses $e^{-sF_i}=\cosh(s)(I-\tanh(s)F_i)$. Taking $s=1/21$ and using $\log\cosh s\le s^2/2$ gives $\langle \sum_i F_i\rangle\ge -n/21$ whenever $n\ge 2\cdot21^2\log2$, proving the upper threshold. One antisymmetric qubit pair and orthogonal local spectator vectors at every other site have total swap expectation $-1$. This proves distillability for $n<21$.

For the assertion on many copies consider the separable positive effects
$$
         E_+=\frac{I+F}{4},\qquad E_-=\frac{3I-F}{4}.
$$
They sum to $I$. Their separability follows by Werner twirling aligned and orthogonal product vectors, respectively. For a string $e\in\{+,-\}^n$, put $K(e)=\#\{i:e_i=+\}$ and $E_e=\bigotimes_i E_{e_i}$. The operator identity
$$
      W_n=\sum_e\left(-\frac52+\frac{21K(e)}{2n}\right)E_e=A-B
$$
defines positive separable operators $A,B$ by splitting the scalar coefficient into its positive and negative parts. The identity follows by summing the effects at every site except one.

On every unit Schmidt-rank-two test vector the effects $E_e$ determine a probability law. Its generating function satisfies
$$
   \mathbb E e^{-sK}\le 2\left(\frac{3+e^{-s}}4\right)^n
               \qquad(s>0),
$$
because $E_-+e^{-s}E_+$ is $(3+e^{-s})/4$ times $I-tF$, with $t=(1-e^{-s})/(3+e^{-s})\le1/3$. Markov's inequality and optimization in $s$ yield $\Pr(K/n\le5/21)\le 2e^{-nD}$, where $D=D_{\rm Ber}(5/21\|1/4)$ is as above. The negative coefficient is bounded by $5/2$, hence $\langle B\rangle\le5 e^{-nD}$. Taking $s=1/42$ in the preceding swap estimate gives $\langle W_n\rangle\ge1/16$ for $n\ge2\cdot42^2\log2$, in particular for $n\ge2500$. It follows that
$$
                \langle B\rangle\le \epsilon\langle A\rangle,
                \qquad \epsilon=80 e^{-nD}.
$$

For any unit Schmidt-rank-two vector on $m$ copies, denote by $b_S$ the expectation of the tensor product with $B$ on $S\subseteq[m]$ and $A$ elsewhere. The spectators decompose into positive sums of product projectors since $A,B$ are separable. Contracting a Schmidt-rank-two vector against each product leaves a vector of rank at most two. Therefore $0\le b_S\le\epsilon b_{S\setminus\{i\}}$ for every $i\in S$. For $u_j=\sum_{|S|=j} b_S$, summing these bounds over all choices of $S$ and $i\in S$ gives
$$
 (j+1)u_{j+1}\le(m-j)\epsilon u_j.
$$
When $m\epsilon\le1$ every odd term in $\sum_{j=0}^m(-1)^j u_j$ is bounded by its preceding even term. This proves the proposition.

The single-copy argument also bounds the Schmidt rank required to see the negative partial transpose. In the exponential moment estimate above, replace $2$ by the rank $r$ and take $s=\operatorname{arctanh}(1/21)$. Then $\langle W_n\rangle\ge0$ whenever
$$
 \log r\le n\left(\frac{11}{21}\log\frac{22}{21}
                          +\frac{10}{21}\log\frac{20}{21}\right).
$$
Thus the partial transpose has a negative eigenvalue for every $n$, while the least Schmidt rank of a vector with negative expectation grows at least exponentially with $n$.
