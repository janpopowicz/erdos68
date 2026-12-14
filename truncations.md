# Reduced denominators for geometric truncations of the Erdős series

This note studies an obstacle to one approach to [Erdős Problem 68](https://erdosproblems.ai/problems/68). It leaves the irrationality question open.

## Statement

Write $F(u)=\log(u!)$, with natural logarithms. Fix $0<\alpha\le 1/2$ and $B\ge 1$. For a sufficiently large integer $N$, set
$$
 T=F(N),\qquad m=\left\lfloor\frac{N^\alpha}{(\log N)^B}\right\rfloor,
 \qquad k_n=\left\lfloor\frac{T}{F(n)}\right\rfloor\quad (2\le n\le N).
$$
Keep the first terms of the series exactly. For each later term keep the geometric terms whose denominators are at most $N!$. This gives
$$
 S=\sum_{n\ge2}\frac{1}{n!-1},\qquad
 A_N=\sum_{2\le n<m}\frac{1}{n!-1}
       +\underbrace{\sum_{m\le n\le N}\sum_{j=1}^{k_n}(n!)^{-j}}_{G_N},
 \qquad Q_N=\operatorname{den}(A_N),
$$
where $\operatorname{den}$ denotes the positive denominator after reduction.

**Proposition.** As $N\to\infty$,
$$
 -\log(S-A_N)=(1+o(1))T,\qquad
 \log Q_N\le (1+\log(1/\alpha)+o(1))T.
$$
The matching estimate
$$
 \frac{\log Q_N}{T}\longrightarrow 1+\log(1/\alpha)
$$
holds in natural density. That is, for each fixed tolerance, the proportion of indices violating it tends to zero.

For $\alpha=1/2$ this implies
$$
 Q_N(S-A_N)=(N!)^{\log 2+o(1)}
 \quad\text{in density}.
$$
In particular, the scaled error grows on a density-one set even after reduction of the entire fraction. The weaker conclusion
$$
 Q_N(S-A_N)\to+\infty
$$
holds along the **full sequence** for all the parameters in the statement. In particular one cannot prove irrationality by finding a subsequence of small positive errors after clearing these denominators. For $\alpha<1/2$ or $B>30$ the proof below is elementary. The [supplement on small primes](small-primes.md) covers the remaining square-root splits, including $\alpha=1/2$ and $B=1$, using two standard theorems about primes in progressions.

All arguments in these two notes are proposed proofs. They have not been independently reviewed or verified in Lean. The separate Lean proof concerns finite denominator exclusions for $S$.

## Size and common denominator

For $m\le n\le N$ the omitted geometric terms sum to
$(n!)^{-k_n-1}/(1-1/n!)<2/N!$. For $n>N$ their sum over all such $n$ lies between $1/(N+1)!$ and $2/(N\cdot N!)$, by geometric comparison. This proves the error estimate.

The first sum in $A_N$ has denominator of logarithm at most
$\sum_{n<m} F(n)=O(m^2\log m)=o(T)$. For rationals $x,y$,
$$
 |\log\operatorname{den}(x+y)-\log\operatorname{den}(x)|
 \le \log\operatorname{den}(y),
$$
by applying the product bound for denominators twice. Hence it suffices to study $G_N$.

For a prime $p$ put $v(n)=v_p(n!)$ and $e_p=\max_{m\le n\le N} k_n v(n)$.
By counting multiples of prime powers,
$$
 v(n)=\frac{n}{p-1}+O\!\left(1+\frac{\log n}{\log p}\right),
 \qquad v(n)\le\frac{n}{p-1}.
$$
Using $F(n)=n(\log n-1)+O(\log n)$ and $F(n)\ge n(\log n-1)$, we get
$$
 e_p\le\frac{T}{(p-1)(\log\max(m,p)-1)}\qquad (p\le N).
$$
The elementary estimates used below are
$$
 \sum_{p\le y}\frac{\log p}{p-1}=\log y+O(1),\qquad
 \sum_{u<p\le y}\frac1p=\log\frac{\log y}{\log u}+O(1/\log u)
 \quad (y\ge u\ge 3).
$$
For completeness, the primes in $(h,2h]$ divide $\binom{2h}{h}\le 4^h$, giving $\sum_{p\le y}\log p=O(y)$ by summing on dyadic intervals and hence $\pi(y)=O(y/\log y)$. Expanding $\log(\lfloor y\rfloor!)$ using the preceding valuation estimate now gives the first formula with total error $O(y)$ before division by $\lfloor y\rfloor$. Replacing $p-1$ by $p$ costs $O(1)$ in the first formula, and partial summation gives the second.

Summing $e_p\log p$ separately for $p\le m$ and $m<p\le N$ gives at most $(1+o(1))T$ and $(\log(1/\alpha)+o(1))T$, respectively. This proves the upper bound. The rest of the proof concerns cancellation.

## A finite-field counting lemma

If $K,R\to\infty$ with $R<p$, then uniformly over primes $p$,
$$
 \#\left\{1\le k\le K,\ 0\le r\le R:
    \sum_{i=0}^r (i!)^{-k}=0\ \text{in }\mathbb F_p\right\}=o(KR). \tag{1}
$$
Here and below endpoints of counts can be rounded down.

We use the following elementary observation. Given $d\ge 1$ and $\eta>0$, a sum
$f(k)=\sum_{i=1}^d c_i a_i^k$ over any field with all $a_i,c_i\ne0$ can vanish for at least $\eta K$ integers in $[1,K]$, for sufficiently large $K$, only if some $a_i/a_j$ with $i\ne j$ has multiplicative order bounded in terms of $d,\eta$. For $d=1$ there are no zeros. In the induction step, among successive zeros at most $K/H$ gaps can exceed $H=\lceil4/\eta\rceil$. Thus one $h\le H$ occurs for at least $\eta K/(2H)$ pairs. At the first members of these pairs,
$$
 f(k+h)-a_1^h f(k)=\sum_{i=2}^d c_i(a_i^h-a_1^h)a_i^k=0.
$$
A coefficient vanishing gives the desired order bound directly. Otherwise use induction with density $\eta/(2H)$.

If (1) fails for some fixed positive density, order the zero positions $r$ in each row $k$. The same short-gap argument, summing over rows, gives a bounded $d\ge1$ for which a positive proportion of pairs $(k,r)$ have zeros at both $r$ and $r+d$. Indeed at most $K$ last positions and at most $KR/H$ gaps longer than $H$ are lost. By averaging, a positive proportion of $r$'s then have a positive proportion of $k$'s satisfying
$$
 \sum_{i=1}^d ((r+i)!)^{-k}=0.
$$
The observation forces, for each such $r$, an equation
$$
 \left(\prod_{t=i+1}^j(r+t)\right)^h=1\pmod p
 \qquad(1\le i<j\le d)
$$
with bounded $h$. Only boundedly many $r$'s can work, by the root bound for a nonzero polynomial over a field and $R<p$. This contradicts $R\to\infty$ and proves (1).

## Large primes

Work on $X\le N<2X$. Fix $0<\epsilon<1/4$. All error estimates in the following ranges are uniform for these fixed parameters.

Suppose $m<p\le X^{1-\epsilon}$. For $n\ge2p$,
$$
 k_n v(n)\le \frac{T}{(p-1)(\log(2p)-1)} < k_p.
$$
Indeed, the difference between $T/F(p)$ and the displayed upper bound is $\gg X/(p\log X)$, which tends uniformly to infinity. For $p\le n<2p$, $v(n)=1$. Thus $e_p=k_p$ and the terms attaining it have exponent $j=k_p$ and indices $p,p+1,\ldots,p+r$, where $p+r$ is the largest index with $k_{p+r}=k_p$.
Upon multiplying $G_N$ by $p^{k_p}$ and reducing modulo $p$, precisely these terms contribute. Their sum is
$$
 ((p-1)!)^{-k_p}\sum_{i=0}^r (i!)^{-k_p}\pmod p.
$$
Here reduction of a rational with denominator prime to $p$ uses the inverse of that denominator modulo $p$.

If $p\le X^{1/2-\epsilon}$, we have $r=0$, since
$T/F(p)-T/F(p+1)\gg X/p^2$. No cancellation occurs.

If $p\ge X^{1/2+\epsilon}$, put $K=X/p$, $R=p^2/X$. Both tend uniformly to infinity, and $k_p\asymp K$. We have $r\ll R$ because
$$
 k_p\,r\log p\le k_p(F(p+r)-F(p))\le T-k_pF(p)<F(p).
$$
For each pair $(k_p,r)=(k,r)$, the admissible $N$'s satisfy
$$
 k F(p+r)\le F(N)< k F(p+r+1).
$$
There are $O(K)$ such $N$'s by the step size of $F$ on this interval of indices. By (1), applied with constant multiples of $K,R$ and using $R=o(p)$, there are $o(KR)$ exceptional pairs. Thus for each such prime at most $o(K^2R)=o(X)$ indices lose any denominator exponent. At all remaining indices the contribution to $\log\operatorname{den}(G_N)/T$ is
$$
 \frac{k_p\log p}{T}=\frac{1+o(1)}{p}.
$$

## Small primes at every cutoff

We prove a uniform estimate. Write $L=\log m$ and $J=T/F(m)$. We have $J\gg mL^2$ since $m\le\sqrt N/\log N$. For all sufficiently large $N$ the primes $L^{30}<p\le m$ at which the maximum $e_p$ is attained at two or more indices satisfy
$$
 \sum_{p\text{ with a tie in this range}}\frac{\log p}{p}=O(1). \tag{2}
$$
A tie is a necessary condition for loss of any denominator exponent. At a unique maximizing index $n$, only the term with $j=k_n$ can attain the maximal exponent, which is positive in this range.

### Locating a tie for $L^{30}<p\le m^{3/5}$

All maxima occur between $m$ and $m+pL^3$. In fact, for $n\ge m+pL^3$, monotonicity of $F(n)/n$ and the factorial estimate give
$$
 F(n)/n-F(m)/m\ge \log(1+pL^3/m)-O(L/m)\gg pL^3/m.
$$
As $F(n)/n\le\log N=O_\alpha(L)$, this implies
$$
 v(m)-v(n)F(m)/F(n)
 \ge \frac{m}{p-1}\left(1-\frac{F(m)/m}{F(n)/n}\right)-O(L)
 \gg L^2.
$$
Multiplication by $J$ more than absorbs the possible loss $v(m)$ from taking the floor at $m$. Also $k_n$ strictly decreases for $m\le n\le 3m$, since
$$
 \frac{T}{F(n)}-\frac{T}{F(n+1)}
 =\frac{T\log(n+1)}{F(n)F(n+1)}\gg X/m^2\to\infty.
$$
Consequently each maximizing index is either $m$ or a multiple of $p$.

Suppose that $s<t$ are two maximizing indices. Write $u=v(s)$ and $a=v(t)-u$. From $uk_s=(u+a)k_t$ we obtain
$$
 a= u\frac{F(t)-F(s)}{F(s)}+O(u/J)
   = \frac{(t-s)z}{p-1}
      +O\left(\frac{pL^6}{m}+\frac{1}{pL^2}\right),
 \qquad z=\frac{mL}{F(m)}. \tag{3}
$$
Indeed, $u=m/(p-1)+O(L^3)$, $F(s)/F(m)=1+O(pL^3/m)$, and $F(t)-F(s)=(t-s)(L+O(pL^3/m))$. The first equality uses $k_s,k_t\asymp J$. In particular $1\le a\ll L^3$.

### Two multiples of $p$

If $s,t$ are multiples, put $b=(t-s)/p$. For $p\le m^{2/5}$, (3) gives
$$
 \frac ab-z=\frac{z}{p-1}+O\left(\frac{pL^6}{m}+\frac{1}{pL^2}\right)
 =\frac{1+o(1)}p.
$$
In particular every such fraction lies within $O(L^{-30})$ of the same number $z$. Two distinct fractions with denominators at most $L^3$ are separated by at least $L^{-6}$. Thus the fraction is the same for all these primes and, if there are any, they lie in one interval $[P,2P]$ for large $N$. Their total weight in (2) is bounded.

For $m^{2/5}<p\le m^{3/5}$, there must be a multiple of $p^2$ in $(s,t]$. Otherwise $a=b$, contrary to (3) because $z-1\sim1/L$. In a dyadic range $P\le p<2P$, this requires
$$
 m\le h p^2\le m+2P L^3
$$
for some integer $1\le h\ll m/P^2+1$. For each $h$ the interval of possible $p$ has length $O(L^3)$ by the difference of two squares. Hence these primes have total weight
$O((m/P^2+1)L^4/P)$ per range, giving $o(1)$ after summation.

### The left endpoint

It remains to consider $s=m$ with $t$ a multiple of $p$. In a dyadic range $P\le p<2P$, put $W=\min(P,m/P)$. Equation (3) implies
$$
 \left\|\frac mp+\frac a z\right\|
 \ll L^6/W,
$$
where $\|\cdot\|$ is distance to the nearest integer. Indeed, solve (3) for $(t-m)/p$ and use $a\ll L^3$. For each fixed $a$, by the pigeonhole principle there are integers $d,c$ with $1\le d\le\sqrt W$ and $|da/z-c|\le 2/\sqrt W$. Multiplying the last distance bound by $d$ now shows that $p$ divides an integer
$$
 dm+w,\qquad |w|\ll P L^6/\sqrt W.
$$
The same $d$ works for every such prime for this $a$ and dyadic range. These integers are positive for large $m$, since $P\le m^{3/5}$, and each has $O(L)$ prime factors. There are $O(L^3)$ possible $a$'s. The total weight per range is therefore
$$
 O\left(\frac{L^5}{P}+\frac{L^{11}}{\sqrt W}\right).
$$
Here $W\gg L^{30}$, so even summing over $O(L)$ ranges gives $o(1)$.

### Primes $m^{3/5}<p\le m$

Write $s=p\lceil m/p\rceil$. Then $s\le 2m<p^2$. The only possible maximizers are $s$ and $m$. Before $s$, and from $s$ through $s+p-1$, this follows from strict decrease of $k_n$ and constancy of $v(n)$ on each separate interval. For $s+p\le n<p^2$, use $v(n)\le n/p$ and $v(s)=s/p$ to get
$$
 v(s)-v(n)F(s)/F(n)\ge
 \frac sp\left(1-\frac{F(s)/s}{F(s+p)/(s+p)}\right)\gg 1/L
$$
since $\log(1+p/s)\gg p/s$ dominates $O(L/s)$. For $n\ge p^2$, the bound $F(n)/n\ge (6/5)L-1$ and $v(n)\le n/(p-1)$ give a lower bound $\gg s/p$ for the same difference. Again $T/F(s)\asymp J$ more than absorbs rounding.

A tie with $m<s$ would give $j k_m=(j+1)k_{(j+1)p}$, where $j=\lfloor m/p\rfloor$. For each $j\le m^{2/5}$ at most one prime works, by strict decrease of $k_n$ up to $2m$. These primes contribute $O(m^{-1/5}L)$ to (2), completing its proof.

### Consequences of the uniform estimate

Each prime with a unique maximizer in the range of (2) contributes at least $k_m v_p(m!)\log p$ to $\log\operatorname{den}(G_N)$. Summed over **all** primes $p\le m$ these lower-bound expressions total $k_m F(m)\ge T-F(m)$. Dropping tied primes in the range and all $p\le L^{30}$ costs at most
$$
 k_m m\left(30\log L+O(1)\right)
$$
by (2) and the elementary prime estimates. Thus the primes up through $m$ contribute at least $1-(30\log L+O(1))/L$ after normalization by $T$.

For every $m<p\le\sqrt N$, the maximum is uniquely at $p$. Indeed the estimate for $n\ge2p$ in the large-prime argument holds uniformly here as well. Moreover
$$
 T/F(p)-T/F(p+1)\ge \frac{N(\log N-1)}{p(p+1)\log p}>1.
$$
These primes each contribute at least $1/p-(\log p)/T$ to the normalized logarithm. Accounting also for the first sum in $A_N$, whose logarithmic denominator divided by $T$ is $O(1/L^2)$, gives for **all** sufficiently large $N$
$$
 \frac{\log Q_N}T
 \ge 1+\log\frac{\log N}{2\log m}
       -\frac{30\log L+O(1)}{L}. \tag{4}
$$

## Assembly

For $\alpha<1/2$, the extra logarithm in (4) tends to $\log(1/(2\alpha))>0$. For $\alpha=1/2$ and $B>30$ it is $(B+o(1))\log L/L$. In both cases, the lower bound for $\log Q_N-T$ grows faster than $\log N$. Since $-\log(S-A_N)=T+O(\log N)$, the scaled error tends to infinity.

For $\alpha=1/2$ the [supplement](small-primes.md) proves that the coefficient $30$ in (4) can be replaced by $1-10^{-4}$. This gives divergence along the full sequence for every $B\ge1$.

For the matching estimate in density, add just the primes from $X^{1/2+\epsilon}$ through $X^{1-\epsilon}$ to the bounds giving (4). These exceed $\sqrt N$ throughout the dyadic interval for large $X$. The weight lost on the exceptional indices for each such prime is at most $O(1/p)$, with $o(X)$ exceptional indices uniformly per prime. Since $\sum 1/p$ in this range is bounded, the average loss is $o(1)$. Markov's inequality shows that for each fixed positive tolerance the proportion with larger loss tends to zero.

The additional weight tends to $\log((1-\epsilon)/(1/2+\epsilon))$ up to an error tending to zero in density. Sending $\epsilon\downarrow0$ supplies the missing $\log 2$. Together with the upper bound this gives the stated convergence on dyadic intervals, and summing dyadically proves natural density on the full sequence.
