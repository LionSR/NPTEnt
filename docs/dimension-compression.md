# A finite-copy obstruction to three-dimensional compression

Let $\rho=(399I-100F)/5984$ on $\mathbb C^4\otimes\mathbb C^4$. No separable
operation on at most **249 copies** of $\rho$ can produce an NPT state with a
three-dimensional local space. This includes postselection on an outcome of
positive probability. The number 249 is a lower bound on the number of copies
that such a construction would require.

Write $P=|\Phi_4\rangle\langle\Phi_4|$ for the unit maximally entangled
projector. Up to a positive scalar, $\rho^\Gamma$ is
$W=(I-P)-P/399$. Set
$$
 A=I-P,\qquad B=(I+4P)/16,\qquad r=4/499.
$$
Both $A$ and $B$ are separable positive operators. Indeed they are proportional
to the $U\otimes\bar U$ averages of the product projectors on $e_0\otimes e_1$
and $e_0\otimes e_0$, respectively. Direct substitution gives
$$
 A-rB=(1-r/16)W,\qquad A-B=(15/16)(I-4P/3).
$$
The operator $A-B$ is nonnegative on vectors of Schmidt rank at most three.
Its tensor square has the same property by the rank-three partial-trace
inequality of Fraser, Huber, Pozsgay and Vona. In detail, with
$u=\sum_{i=0}^3|ii\rangle$, the expectation of
$(I-|u\rangle\langle u|/3)^{\otimes2}$ on the vectorization of $X$ is
$$
 \|X\|_F^2-\tfrac13\bigl(\|\operatorname{Tr}_1 X\|_F^2+
 \|\operatorname{Tr}_2 X\|_F^2\bigr)+\tfrac19|\operatorname{Tr}X|^2
 \ge0\quad (\operatorname{rank}X\le3).
$$
Tensoring either of these operators with a separable positive operator
preserves the rank-three inequality. This follows by contracting a test
vector with a product bra in a separable decomposition.
[Fraser et al., Theorem A](https://arxiv.org/html/2607.24309v1#S3)

## A polynomial identity for tensor powers

Let $1\le m\le n$, $0\le r\le1$ and $nr\le m$. Put
$t_j=[z^j](1-rz)^n/(1-z)^m$. Then
$$
 (1-rz)^n=(1-z)^m\sum_{j=0}^{n-m}t_jz^j+
 \sum_{h=0}^{m-1}\binom nh(1-r)^{n-h}z^{n-h}(1-z)^h.
$$
The two sides agree through degree $n-m$ at zero. At $z=1$, divide by
$z^n$ and set $s=(1-z)/z$. The second sum is precisely the Taylor polynomial
of $(1-r+s)^n$ through degree $m-1$ in $s$. The difference is a polynomial
of degree at most $n$ with $n+1$ zeros counted with multiplicity, proving
the identity. All its displayed coefficients are nonnegative, since
$$
 \log\frac{(1-rz)^n}{(1-z)^m}
   =\sum_{k\ge1}\frac{m-nr^k}{k}z^k
$$
has nonnegative coefficients and zero constant term.

Homogenize the identity to degree $n$ and evaluate it in the symmetric
tensor algebra on $A,B$. Thus $z^j$ stands for the average of all placements
of $j$ factors $B$ among $n-j$ factors $A$. Each term contains at most
$m$ factors $A-B$, tensored with separable factors. If $(A-B)^{\otimes h}$
is nonnegative on vectors of Schmidt rank at most $k$ for every
$1\le h\le m$, then $(A-rB)^{\otimes n}$ has the same property.

For the four-dimensional state take $n=249$, $m=2$ and $r=4/499$.
The inequality $249r=996/499<2$ gives the asserted rank-three positivity.
The same holds for fewer copies by adjoining product vectors with strictly
positive expectation on $W$.

Finally, the adjoint product Kraus maps of a separable operation, conjugated
on the transposed party, pull any negative output test vector back to a sum
of input expectations. If one output party has dimension three, each pulled-back
vector has Schmidt rank at most three. Every summand is therefore nonnegative,
which proves the assertion.

## A restriction on the local Schmidt spaces at every copy number

Let $V=\mathbb C^4$, $u=\sum_i|ii\rangle$ and $W_q=I-q uu^*$ with
$q=100/399$, so $\rho^\Gamma$ is proportional to $W_q$. For a subspace
$S\subset V$ with orthogonal projector $P_S$, the vector $(P_S\otimes I)u$
has squared norm $\dim S$. The compression of $W_q$ to $S\otimes V$ is
therefore at least $(1-q\dim S)I$. In particular, for any $S_1,\ldots,S_n$
of dimension at most three the compression of $W_q^{\otimes n}$ to
$(\bigotimes_s S_s)\otimes V^{\otimes n}$ is at least $(33/133)^n I$.
The compression factors as a tensor product of positive one-copy compressions.

It follows that a negative rank-three test vector cannot have its local
Schmidt space on Alice's side spanned by three products over the copies,
since the three factors at each site would span a suitable $S_s$. This argument
allows arbitrary vectors on Bob's side, and it applies equally with the
parties interchanged.

In fact, a negative rank-three test vector must have **at least 250 copies
on which both one-site reduced states have rank four**. To see this, let
$s=\dim S\le3$ and split Bob's space as $\bar S\oplus\bar S^\perp$.
On $S\otimes\bar S$ the compression is $(1-qs)I+qs(I-P)$, where $P$ is
the unit maximally entangled projector there. For $s\ge2$, $I-P$ is
proportional to the $U\otimes\bar U$ average of the product projector on
$a\otimes\bar b$ for orthonormal $a,b\in S$. It vanishes for $s=1$.
The other summand is the identity
on $S\otimes\bar S^\perp$. Hence the compression is separable whenever
either party has local support of dimension at most three. Compress each
such site to the support of the test vector. The remaining $m$ sites
contribute $W_q^{\otimes m}$. If $m\le249$, its rank-three positivity
survives tensoring with all the separable factors, giving a contradiction.

The statement also holds for products over groups of at most 249 copies.
Partition the copies into such groups. On each group, rank-three positivity
proved above implies positivity on $S\otimes V^{\otimes m}$ whenever $S$
has dimension at most three and the group has $m$ copies. Tensoring these
compressions proves the assertion, even when the three group vectors on
Alice's side are entangled within each group.

## Three-dimensional states at a prescribed copy number

Let $n\ge2$, now take $P=|\Phi_3\rangle\langle\Phi_3|$,
$A=I-P$ and $B=(I+3P)/9$. Both $A$ and $B$ are separable, and $A-B$
is proportional to $I-3P/2$. The one- and two-copy rank-two inequalities
hold at this endpoint. The identity with $m=2$ and $r=2/n$ therefore gives
a qutrit state undistillable from at most $n$ copies,
$$
 \sigma_n=\frac{(9n-2)I-(3n+2)F}{72n-24},\qquad
 \lambda_{\min}(\sigma_n^\Gamma)=-\frac1{9n-3}.
$$
Indeed $\sigma_n^\Gamma$ is proportional to $A-rB$. Its negative
eigenvalue tends to zero as $n$ increases. Existence of NPT qutrit
states for each prescribed finite copy count was already known.
[Two-copy inequality](https://arxiv.org/html/2607.24309v1#S3)
[Dür, Cirac, Lewenstein and Bruß](https://arxiv.org/abs/quant-ph/9910022)

Using the three-copy endpoint inequality gives the larger interval
$-(n+1)/(3n-1)\le\alpha<-1/3$ for $n\ge3$. At its left endpoint
the state is $((3n-1)I-(n+1)F)/(24n-12)$ and the negative eigenvalue is
$-1/(6n-3)$. This follows by taking $m=3$, $r=3/n$ in the same identity.
Both intervals shrink to the PPT boundary. A different construction, using
two equivalent symmetric-power summands, gives a fixed qutrit NPT state with
an all-copy Choi certificate. [Qutrit certificate](qutrit-flag-certificate.md)
[Three-copy endpoint inequality](https://www.mefyi.com/papers/werner-states-copies/)

The five-copy bound at $\alpha=-47/100$ gives, for $n\ge5$,
$$
 -\frac{147n+205}{441n-205}\le\alpha<-\frac13.
$$
Indeed $A-(41/49)B$ is proportional to the partial transpose at that
five-copy parameter. Apply the identity with $m=5$, $r=5/n$ and with
$B$ replaced by $(41/49)B$. An interval of admissible NPT parameters
follows by local depolarization. This refinement uses the five-copy
inequality of Tomar.
[Five-copy qutrit bound](https://www.mefyi.com/papers/werner-states-copies/)
