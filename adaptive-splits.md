# Optimizing the split after reducing the fraction

This is a proposed proof about rational approximations to [Erdős Problem 68](https://www.erdosproblems.com/68). Only the finite-field count used below has been formalized in Lean. Throughout, logarithms are natural.

## Result

Let $S=\sum_{n\ge2}1/(n!-1)$, $F(n)=\log(n!)$, $T=F(N)$, $k_n=\lfloor T/F(n)\rfloor$. For $2\le m\le 2\sqrt N$ form
$$
 H_m=\sum_{2\le n<m}\frac1{n!-1},\qquad
 G_{N,m}=\sum_{m\le n\le N}\sum_{j=1}^{k_n}\frac1{(n!)^j},
 \qquad A_{N,m}=H_m+G_{N,m}.
$$
Write $P_m,U_{N,m},Q_{N,m}$ for the positive reduced denominators of these three rational numbers, respectively. Put
$$
 L_{N,m}=\operatorname{lcm}_{m\le n\le N}(n!)^{k_n},\qquad
 B_{N,m}=\operatorname{lcm}(P_m,L_{N,m}).
$$

**Proposition.** Even if $m$ is chosen separately for every $N$ to give the smallest reduced denominator, we have
$$
 \min_{2\le m\le 2\sqrt N}\frac{\log Q_{N,m}}{T}
 \longrightarrow 1+\log 2\qquad\text{in natural density}. \tag{1}
$$
In fact the dyadic mean of the absolute difference from this constant tends to zero. Since $-\log(S-A_{N,m})=T+O(\log N)$ uniformly by [geometric comparison](truncations.md#size-and-common-denominator), the same conclusions hold for
$$
 \min_{2\le m\le 2\sqrt N}\frac{\log(Q_{N,m}(S-A_{N,m}))}{T}
 \quad\text{with limit }\log 2.
$$
This allows the minimizing index to depend on the exact cancellation in the sums.

We prove the stronger uniform estimate, for each fixed $0<a<1/2$,
$$
 \frac1X\sum_{X\le N<2X}\ \max_{N^a\le m\le 2\sqrt N}
 \frac{\log(L_{N,m}/U_{N,m})+\log(B_{N,m}/Q_{N,m})}{T}
 \longrightarrow 0. \tag{2}
$$
Every maximum and minimum here runs over integers. Both logarithms in (2) are nonnegative. One cannot infer (2) just by applying a theorem for a fixed choice $m=\lfloor N^\alpha\rfloor$ at each exponent separately.

## An elementary distribution estimate

We give details of the exponential sum bound used below. Write $e(t)=\exp(2\pi i t)$. Suppose $0<\delta<1$ and $C>1$ are fixed. On an interval contained in $[V,2V]$, suppose a smooth real phase $f$ satisfies, for $1\le j\le 2\lceil C\rceil+4$,
$$
 |f^{(j)}(x)|\asymp_j D V^{-j},\qquad V^\delta\le D\le V^C,
$$
with fixed comparison constants. Then
$$
 \left|\sum_n e(f(n))\right|\ll V^{1-\rho} \tag{3}
$$
for some $\rho>0$ depending only on the fixed data. The sum is over integers in the interval.

Here is a differencing proof. If $D\le V^{1/2}$, the increments $f(n+1)-f(n)$ are monotone, of constant sign and absolute size $\asymp D/V<1/2$. A telescoping sum gives $O(1+V/D)$, by writing each term except the last as
$$
 \frac{e(f(n+1))-e(f(n))}{e(f(n+1)-f(n))-1}.
$$
The reciprocal denominator is $O(V/D)$ and has total variation $O(V/D)$, by integrating its derivative on that range of increments.

For the differencing step let $H=\lfloor V^{1/4}\rfloor$. For any sequence $z_n$ supported in an interval of length at most $V$ and bounded by one,
$$
 \left|\sum z_n\right|^2
 \ll V^2/H+\frac V H\sum_{1\le h<H}\left|\sum_n z_{n+h}\overline{z_n}\right|.
$$
Indeed, average $H$ translates, use Cauchy–Schwarz, and expand. The terms $h<V^{1/8}$ contribute $O(V^{2-1/8})$. For the others the new phase $f(x+h)-f(x)$ satisfies the derivative estimates with one fewer derivative and new parameter $D'=Dh/V$, by integration and the constant signs of the derivatives.

For clarity, we use the following stopping rule to avoid a new parameter that is too small. Apply this differencing step only when $D>V^{9/8}$. Then $D'\ge V^{1/4}$ and $D'\le D V^{-3/4}$. For $V^{1/2}<D\le V^{9/8}$, use the same inequality with
$$
 H=\lfloor V^{5/4}/D\rfloor.
$$
Here $V^{1/8}/2\le H\le V^{3/4}$. Dropping $h<H V^{-1/16}$ by the trivial estimate costs $O(V^{2-1/16})$. Every remaining $D'$ lies between $V^{3/16}/2$ and $V^{1/4}$, so the first-derivative estimate applies. Iteration a bounded number of times proves (3).

We need this consequence. Fix $0<\epsilon<a/4$, let $Y=\log X$, and suppose
$$
 X\le N<2X,\qquad N^a\le m\le 2\sqrt N,\qquad
 X^\epsilon\le P\le m X^{-\epsilon}.
$$
For any fixed $C_0>0$, all but $o(P/Y)$ primes $p\in[P,2P)$ have both properties
$$
 m\bmod p>C_0 p/Y,\qquad
 [m,m+pY^3]\ \text{contains no multiple of }p^2. \tag{4}
$$
This is uniform in $m,N,P$.

To check the first property, fix a squarefree integer $D_0$. Primes in this interval are coprime to $D_0$ when $X$ is large. For integers $1\le h\le Y^2$ and $d\mid D_0$, the sum of $e(hm/n)$ over $P\le n<2P$ with $d\mid n$ has size $O_{D_0}(P^{1-\rho})$ for some $\rho>0$. Indeed put $n=du$ in (3) and take $V=P/d$ and $D=hm/P$. The required power bounds follow from the range of $P$. Inclusion-exclusion gives the same estimate over the integers coprime to $D_0$.

For $J=\lfloor Y/(4(C_0+1))\rfloor$ the nonnegative function
$$
 \frac1{J^2}\left|\sum_{j=0}^{J-1}e(jt)\right|^2
$$
is bounded below by an absolute positive constant for $\|t\|\le C_0/Y$, by the sine formula. Here $\|t\|$ denotes distance to the nearest integer. Its constant coefficient is $1/J$, and its Fourier coefficients are nonnegative with sum one. Summing at $t=m/n$ over the coprime integers bounds the number failing the first property by
$$
 O_{C_0}\left(\frac{P}{Y}\frac{\varphi(D_0)}{D_0}\right)+O_{D_0,C_0}(P^{1-\rho}).
$$
Take the limit superior relative to $P/Y$, then take $D_0$ to be a product of more and more of the smallest primes. The first coefficient tends to zero by the divergence of the sum of prime reciprocals.

For $P\le m^{2/5}$, failure of the second property gives $\|m/p^2\|\le Y^3/P=o(Y^{-2})$. Use the same nonnegative function with $J=\lfloor Y^2\rfloor$ and sum over all integers in the interval, applying (3) to $hm/n^2$ with $D=hm/P^2$. The lower bound $m/P^2\ge P^{1/2}$ suffices. This gives $O(P/Y^2+P^{1-\rho})=o(P/Y)$. For $P>m^{2/5}$ a failure means $m\le j p^2\le m+2P Y^3$ for some $1\le j\ll m/P^2+1$. For each $j$ the interval for $p$ has length $O(Y^3)$ by the difference of two squares. This gives $O((m/P^2+1)Y^3)=o(P/Y)$ and proves (4).

## Primes below the split, uniformly in the choice of split

Write $v(n)=v_p(n!)$, $e_p=\max_{m\le n\le N} k_n v(n)$ and $a_p=v_p(P_m)$. The contribution of a prime to the loss in (2) is at most $2e_p\log p/T$. In fact when $a_p>e_p$ the denominator of $H_m+G_{N,m}$ keeps its full exponent $a_p$, and when $a_p<e_p$ both losses vanish if $G_{N,m}$ keeps its full exponent $e_p$. For $m\ge N^a$ we have
$$
 e_p\log p/T\ll_a \log p/(p Y)
$$
by $v(n)\le n/(p-1)$ and $F(n)/n\ge\log n-1$.

Consider $X^\epsilon\le p\le m X^{-\epsilon}$. For such primes
$$
 a_p\le p,\qquad e_p\ge k_m v(m)\gg_a X/p>p
$$
for large $X$. The first inequality holds because a multiple of $p$ among $n!-1$ requires $n<p$. The second uses $v(m)=m/(p-1)+O_\epsilon(1)$ and $m\le 2\sqrt N$. Thus it is enough to check $G_{N,m}$.

Except for the primes excluded in (4), we claim the maximum begins at $s=p\lceil m/p\rceil$ and is attained at most at $s,s+1$. Here and below $C_0$ in (4) is chosen sufficiently large in terms of $a$. By summing the estimates for exceptional primes over dyadic ranges, their total normalized weight is $o(1)$, uniformly at each $N,m$. Indeed each range contributes $o(1/Y)$ and there are $O(Y)$ ranges.

We supply the details of the claim. Put $J=T/F(m)\asymp_a X/m$. For $n\ge m+pY^3$, monotonicity of $F(n)/n$ and comparison at $\lceil m+pY^3\rceil$ give
$$
 F(n)/n-F(m)/m\gg pY^3/m,
 \qquad v(m)-v(n)F(m)/F(n)\gg Y^2 .
$$
For the first inequality use $F(t)/t=\log t-1+O((\log t)/t)$. For the second use $v(m)=m/(p-1)+O_\epsilon(1)$ and $v(n)\le n/(p-1)$. The resulting gain after multiplying by $J$ exceeds the floor loss $v(m)\ll_a J/p$. Thus every maximizing index is in $[m,m+pY^3)$.

On this interval the valuation increases by one at each multiple of $p$ by (4). In particular $s>m$ and
$$
 v(s)-v(m)F(s)/F(m)
 =1-\frac{s-m}{p-1}\left(1+\frac1{\log m}+O_\epsilon(Y^{-2}+p/m)\right)\gg_a 1/Y .
$$
Indeed $s-m\le p(1-C_0/Y)$, so $C_0=10/a$ suffices for large $X$. The expansion follows by summing $\log(m+i)=\log m+O(p/m)$ and using the estimates for $F(m)$ and $v(m)$. For every further multiple $n=s+bp$ inside the interval,
$$
 v(s)F(n)/F(s)-v(n)=
 \frac{bp}{p-1}\left(1+\frac1{\log s}+O_\epsilon(Y^{-2}+pY^3/m)\right)-b\gg b/Y
 \quad (b\ge1)
$$
by the same calculation at $s$. Both strict comparisons survive rounding because $T/F(n)\asymp_a J$ and the relevant floor losses are $O_a(J/p)$. Between consecutive multiples $v(n)$ is constant and $k_n$ is nonincreasing.

Finally the unrounded exponent decreases by more than $1/2$ at each step from $s$ through $s+2$. Indeed for $t=s,s+1$,
$$
 \frac{T\log(t+1)}{F(t)F(t+1)}
 =\frac{N(\log N-1)}{t^2}
   \frac{\log t}{(\log t-1)^2}\left(1+O_a(1/t)\right).
$$
The main expression decreases with $t$ for large $t$. Using $t\le 2\sqrt N(1+O(X^{-\epsilon}))$ gives the lower bound
$$
 \frac12\left(1+\frac{3-2\log 2}{\log N}+O((\log N)^{-2})\right)>\frac12.
$$
This proves the claim. If there are two maximizing indices, their terms with power $k_s$ have the same normalized residue modulo $p$ since $s+1\equiv1\pmod p$. As $p>2$ this cannot give cancellation. Thus all primes under consideration outside (4)'s exceptional set retain their full exponent.

## Primes above the split

For $m<p\le X^{1-\epsilon}$ with $p\ge X^\epsilon$, the proof for [large primes](truncations.md#large-primes) applies independently of $m$. In particular $e_p=k_p$. The terms attaining this exponent have power $k_p$ at indices starting at $p$ and ending strictly before $2p$. If $p<X^{1/2-\epsilon}$ only the index $p$ attains it and $a_p\le p<k_p$. There is no loss.

For $X^{1/2+\epsilon}\le p\le X^{1-\epsilon}$ all the allowed splits have $m<p$. For each such prime, the [finite-field count](lean/AuditCancellation.lean) gives $o(X)$ choices of $N$ at which $G_{N,m}$ loses any exponent, uniformly in $p$. This exceptional set is identical for all the splits because every summand with $n<p$ has denominator prime to $p$. For completeness, with $K=X/p$, $R=p^2/X$, the last maximizing index is $p+r$ with $r\ll R$ and $k_p\asymp K$. Cancellation requires
$$
 \sum_{i=0}^r(i!)^{-k_p}=0\pmod p.
$$
This holds for $o(KR)$ pairs uniformly since both sides of the rectangle tend to infinity and $R=o(p)$. Each pair determines $F(N)$ to an interval of length $k_p\log(p+r+1)$ and hence permits $O(K)$ indices $N$. The mean sum of normalized weights over these exceptions is $o(1)$ by $\sum 1/p=O(1)$ in this range.

There is one more possibility. For some choice of $m$, the initial sum could have $a_p=k_p$. We bound this even over the union of **all** choices. Let $M=\lfloor 2\sqrt{2X}\rfloor$, and let $E_p$ be the set of positive exponents $k$ attained by $v_p(P_m)$ for $2\le m\le M$ and satisfying $k\ge cX/p$, with $c>0$ small enough to include all possible $k_p$. The first occurrence of each value of $k$ requires a new term $1/(n!-1)$ with
$$
 v_p(n!-1)\ge k.
$$
Indeed, a term of strictly smaller exponent cannot raise a lower exponent to $k$ or lower a higher one to $k$. Distinct values for a fixed prime have different first occurrences. Therefore
$$
 \sum_p |E_p|\ll_\epsilon
 \frac{\sum_{n\le M,\ n\ge2}\log(n!-1)}{X^\epsilon Y}
 \ll_\epsilon X^{1-\epsilon}, \tag{5}
$$
where $p$ runs just over the indicated large primes. We used $X/p\ge X^\epsilon$ and $\log p>Y/2$. For a fixed $p,k$ the condition $k_p=k$ permits $O(p)$ indices $N$, with normalized weight $O(1/p)$ each. Thus the mean loss from the union of all such coincidences is $O_\epsilon(X^{-\epsilon})$ by (5).

## Taking the minimum

For every $N$ and $N^a\le m\le 2\sqrt N$ the only ranges omitted above are $p<X^\epsilon$, $m X^{-\epsilon}<p\le m$, $X^{1/2-\epsilon}\le p<X^{1/2+\epsilon}$ and $p>X^{1-\epsilon}$. By the [prime sum estimates](truncations.md#size-and-common-denominator), the sum of their normalized weights is $O_a(\epsilon+1/Y)$, uniformly even though the second range moves. All the other estimates either hold uniformly for each $m$ or bound the union of exceptional primes over all $m$ for a given $N$. This proves (2) by letting $\epsilon$ decrease to zero.

Uniformly for these $m$, the argument for the [common denominator](moving-split.md#preparation) gives
$$
 \frac{\log L_{N,m}}T=1+\log\frac{\log N}{\log m}+O_a(1/Y).
$$
Indeed the lower bound uses $k_m F(m)$ for primes through $m$ and $k_p\log p$ beyond $m$, and the upper bound uses $v_p(n!)\le n/(p-1)$. Since $B_{N,m}\ge L_{N,m}$, this gives the lower bound in (1) in mean, apart from the splits with $m<N^a$.

Choose $a=1/16$ for these last splits. For $N^a<p\le\sqrt N$ the unique maximizing index is $p$ independently of $m<N^a$, and $k_p>p\ge a_p$ for all large $N$. The prime sums give
$$
 \frac{\log Q_{N,m}}T\ge
 \sum_{N^a<p\le\sqrt N}\left(\frac1p-\frac{\log p}T\right)
 =\log 8+o(1)>1+\log 2.
$$
Finally $m=\lfloor\sqrt N/\log N\rfloor$ gives the upper bound $1+\log 2+o(1)$ at every cutoff, since $\log P_m\le\sum_{n<m} F(n)=o(T)$. This proves the claimed mean absolute convergence of the minimum. Markov's inequality and dyadic summation give natural density.

The conclusion leaves open exceptional subsequences of cutoffs and other forms of approximation. The bound at every cutoff for the particular split $\lfloor\sqrt N/\log N\rfloor$ is treated [separately](small-primes.md).
