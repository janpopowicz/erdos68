# How changing the split affects the reduced denominator

This note concerns a family of rational approximations to [Erdős Problem 68](https://www.erdosproblems.com/68). It is a proposed proof. The result is a restriction on approximations, and does not determine the arithmetic nature of the limit.

## Statement

Fix $0<\alpha<1$. For large $N$ put $F(n)=\log(n!)$, $T=F(N)$, $m=\lfloor N^\alpha\rfloor$, and $k_n=\lfloor T/F(n)\rfloor$ for $2\le n\le N$. Put
$$
 H=\sum_{2\le n<m}\frac{1}{n!-1},\qquad
 G=\sum_{m\le n\le N}\sum_{j=1}^{k_n}(n!)^{-j},\qquad
 A=H+G,\qquad Q=\operatorname{den} A.
$$
Write $P=\operatorname{den} H$, $U=\operatorname{den} G$ and
$$
 L=\operatorname{lcm}_{m\le n\le N}(n!)^{k_n},\qquad B=\operatorname{lcm}(P,L).
$$
All denominators are reduced, except that $L$ is the common denominator before adding the geometric terms.

**Proposition.** The following nonnegative losses approach zero in mean:
$$
 \frac1X\sum_{X\le N<2X}
 \left(\frac{\log(L/U)}T+\frac{\log(B/Q)}T\right)\longrightarrow 0. \tag{A}
$$
In particular, in natural density,
$$
 \frac{\log U}{T}\longrightarrow 1+\log(1/\alpha),
 \qquad \frac{\log Q}{T}\ge 1+\log(1/\alpha)-o(1). \tag{B}
$$
The second assertion means that for any fixed positive tolerance the proportion below the stated constant minus that tolerance tends to zero. The first limit holds also for $L$ along the full sequence. We do not assume any upper bound on the size of the reduced denominator of the initial sum $H$.

The full series $S$ satisfies $-\log(S-A)=T+O(\log N)$ by the geometric comparison in the [main note](truncations.md). Thus for every fixed $0<c<\log(1/\alpha)$ we have
$$
 Q(S-A)>(N!)^c
$$
on a set of natural density one. This includes splits with $\alpha>1/2$, for which the cost of the exact initial sum cannot be discarded by the elementary product estimate. The statement concerns each fixed $\alpha$ separately. It allows exceptional subsequences.

## Preparation

For each prime put $v(n)=v_p(n!)$, $e_p=\max_{m\le n\le N} k_n v(n)$ and $a_p=v_p(P)$. Thus $v_p(L)=e_p$. If a prime contributes to either loss in (A), its contribution to the sum of the two logarithms is at most $2e_p\log p$. Indeed if $a_p>e_p$, the denominator of $H+G$ retains precisely $p^{a_p}$ at $p$. Also, if $G$ retains $p^{e_p}$ and $a_p\ne e_p$, there is no loss in either term.

Work with $X\le N<2X$, and put
$$
 M=X^\alpha,\quad J=X/M,\quad W=M^2/X,\quad Y=\log X.
$$
Here $m\asymp M$ and $k_m\asymp J$. We use the estimates for factorials, valuations and prime sums proved in the [main note](truncations.md). In particular
$$
 \frac{e_p\log p}{T}\ll_\alpha\frac{\log p}{pY}\qquad(p\le 2X).
$$
Fix a sufficiently small $\epsilon>0$. We omit primes whose exponent $(\log p)/Y$ lies within $\epsilon$ of any of $0,1,\alpha,1/2,2\alpha-1$, and all $p>X^{1-\epsilon}$. The normalized weight omitted is $O_\alpha(\epsilon)+O_\alpha(1/Y)$. In the remaining ranges it suffices to show, uniformly for each retained prime, that only $o(X)$ indices suffer any loss. Summation over primes and then $\epsilon\downarrow0$ will prove (A).

For later reference the common denominator satisfies
$$
 \log L/T\longrightarrow 1+\log(1/\alpha).
$$
The upper bound is the one from the main note, which works for any $0<\alpha<1$. For the lower bound the primes through $m$ contribute at least $k_m F(m)\ge T-F(m)$. The primes $m<p\le N$ contribute at least $k_p\log p\ge T/p-\log p$ each. The prime sums give the claim.

## A variant of the finite-field lemma

The [Lean audit](lean/AuditCancellation.lean) checks this variant including the constant and the number of changes. The other steps in this note are outside the formal proof.

Write $Z(k,r)=\sum_{i=0}^r(i!)^{-k}$ in $\mathbb F_p$ for $0\le r<p$. Suppose that in a rectangle of $K$ consecutive exponents and $R$ consecutive positions, the target values $c(k,r)$ are constant on successive subintervals of each row. Let $C$ be the total number of changes inside the rows. For $D^3\le K$ and $D^{3D+7}\le R$ with $D\ge1$, the number of solutions of
$$
 Z(k,r)=c(k,r)
$$
is at most $5KR/D+C$. To see this, in each constant subinterval the solutions without a preceding solution in that same subinterval within distance $D$ number at most its length divided by $D$ plus one. The total is at most $KR/D+K+C$. Every other solution supplies an equation from two equal prefix sums at distance $d\le D$. The determinant count in [lemma (1)](truncations.md#a-finite-field-counting-lemma) applies unchanged to these equations. In particular there are $o(KR)$ solutions whenever $K,R\to\infty$ and $C=o(KR)$.

## Primes below the split

For the retained $p\le M X^{-\epsilon}$ the integer $a_p$ is independent of $N$. Terms of $H$ with $n\ge p$ are integral at $p$, meaning that their reduced denominators are prime to $p$. They do not change the exponent of $p$ in the denominator of the sum. Uniformly for these primes, the lower bound $k_m v(m)$ and the upper bound from the main note give
$$
 e_p=(1+o(1))\frac{N}{\alpha(p-1)}. \tag{C}
$$
Indeed $v(m)=m/(p-1)+O_\epsilon(1)$ and the floor loss in $k_m$ is relatively $O(1/J)$. Since $a_p$ is fixed, (C) allows $a_p=e_p$ for at most $o(X)$ indices. It remains to prove that $G$ usually retains the full exponent.

Write $n_k$ for the largest integer $n\le N$ with $k F(n)\le F(N)$ for $k\ge1$. When $k\asymp J$ and $n_k\asymp M$, a specified pair $(k,n_k)$ permits $O(J)$ values of $N$. This follows from
$$
 kF(n_k)\le F(N)<kF(n_k+1)
$$
since the right interval has length $O(JY)$ and $F(N)$ has step size $\asymp Y$.

### When $p\le W X^{-\epsilon}$

This range occurs only for $\alpha>1/2$. Let $k=k_m$, $u=n_k$. Then
$$
 0\le u-m\ll W,
$$
by $k(F(u)-F(m))< F(m)$ and $F(u)-F(m)\ge(u-m)\log m$. We claim that no $n>u$ can maximize $k_n v(n)$. For $h=k_n<k$ and $n_h$ defined above,
$$
 F(n_h)-F(u)\ge T/(k-1)-T/k-\log(n_h+1)\gg WY,
$$
so $n_h-u\gg W$. The increasing function $F(n)/n$ satisfies
$$
 F(n_h)/n_h-F(u)/u\gg W/M.
$$
This follows by comparing at $u+cW$ using $F(n)/n=\log n-1+O((\log n)/n)$ and $W\gg X^\epsilon$. Hence
$$
 k v(u)-h v(n_h)
 \ge \frac{T}{p-1}\left(\frac{u}{F(u)}-\frac{n_h}{F(n_h)}\right)-O_\epsilon(J)
 \gg \frac{M}{pY}-O_\epsilon(J)>0. \tag{D}
$$
Here $T/F(u)-k\ll J/M$ follows from the definition of $u$. The main term dominates because $M/J=W\ge p X^\epsilon$. This proves the claim by monotonicity of $v$ within a constant exponent.

Put $s=p\lfloor u/p\rfloor$, $r=u-s$. Apart from $o(X)$ indices, $s\ge m$. To justify this and the counting below, define for $X\le x\le2X$
$$
 g(x)=x^{1-\alpha}\frac{\log x-1}{\alpha\log x-1}.
$$
Direct differentiation gives $g'(x)\asymp 1/M$ for large $X$, and $T/F(m)=g(N)+O(1/W)$ by the factorial estimate and $m=\lfloor N^\alpha\rfloor$. If $s<m$ then $u-m<p$, so $0\le T/F(m)-k\ll p/W$ by using $T<kF(u+1)$. Thus $|g(N)-k|\ll p/W$. There are $O(J)$ possible $k$ and $O(1+Mp/W)$ indices per $k$, proving the assertion.

When $s\ge m$, the maximizing terms of $G$ have power $k$ and indices $s,\ldots,s+r$. Multiplying by $p^{e_p}$ and reducing modulo $p$ gives $Z(k,r)$ times a nonzero factor. Indeed $(s+i)!/s!\equiv i!\pmod p$ for $0\le i<p$. The possible $k$ occupy an interval of length $O(J)$ and $0\le r<p$. For each $k$, we have $|g(N)-k|=O(1)$, so $N$ lies in an interval of length $O(M)$, the corresponding $m$ range has length $O(W)$, and $u$ also ranges over an interval of length $O(W)$. For fixed $k,r$ there are $O(W/p)$ possible $u$ and therefore $O(JW/p)=O(M/p)$ possible $N$. By (1) there are $o(Jp)$ zero pairs, which accounts for $o(X)$ indices.

### When $W X^\epsilon\le p\le M X^{-\epsilon}$

First omit indices for which $[m,m+pY^3]$ contains a multiple of $p^2$, or $m\bmod p\le p/\sqrt Y$. The numbers of possible $m$ removed are respectively
$$
 O((M/p^2+1)(pY^3+1)),\qquad O((M/p+1)(p/\sqrt Y+1)),
$$
both $o(M)$. Each $m$ occurs for $O(X/M)$ indices. All estimates here and below are uniform for the retained primes.

Every maximizing $n$ lies in $[m,m+pY^3)$. Indeed for $n\ge m+pY^3$, monotonicity of $F(n)/n$ and comparison at $\lceil m+pY^3\rceil$ give
$$
 F(n)/n-F(m)/m\gg pY^3/M.
$$
Since $v(m)=m/(p-1)+O_\epsilon(1)$ and $v(n)\le n/(p-1)$, it follows that
$$
 v(m)-v(n)F(m)/F(n)\gg Y^2.
$$
After multiplication by $T/F(m)\asymp J$ this beats the possible floor loss $v(m)\ll M/p=o(J)$.

Put $s=p\lceil m/p\rceil$. By the exclusions, $s>m$ and $v(s)=v(m)+1$. For $m\le n<s$ the maximum is no greater than $k_m v(m)$. Using the sum of the $s-m$ new logarithms gives
$$
 v(s)-v(m)F(s)/F(m)
 =1-\frac{s-m}{p-1}\left(1+O_\epsilon(1/Y+p/M)\right)\gg 1/\sqrt Y.
$$
Here $s-m\le p-p/\sqrt Y$. The gain after multiplication by $T/F(s)$ exceeds the floor loss $v(s)\ll M/p\ll JX^{-\epsilon}$. Thus $k_s v(s)> k_m v(m)$.

For every further multiple $n=s+bp$ inside the localized interval, $b\ge1$, we have $v(n)=v(s)+b$ and
$$
 v(s)F(n)/F(s)-v(n)=
 \frac{bp}{p-1}\left(1+\frac1{\log s}
   +O_\epsilon(Y^{-2}+pY^3/M)\right)-b\gg b/Y.
$$
This follows by expanding $F(n)-F(s)=bp(\log s+O(pY^3/M))$ and using $F(s)/s=\log s-1+O(Y/M)$. Again the gain beats the floor loss. Between consecutive multiples of $p$, $v$ is constant and $k_n$ is nonincreasing.

Consequently $e_p=k v(s)$ with $k=k_s$. We have $0\le n_k-s\ll W$ as before, and $W=o(p)$. The maximizing terms have precisely power $k$ at indices $s,\ldots,n_k$. Their sum after normalization is a unit times $Z(k,r)$ with $r=n_k-s$. If $\alpha<1/2$ then $r=0$ for large $X$. If $\alpha=1/2$, we have $s\sim\sqrt N$ and
$$
 T/F(s)-T/F(s+1)=\frac{T\log(s+1)}{F(s)F(s+1)}\longrightarrow 2.
$$
Again $r=0$ and $Z(k,0)=1$.

For $\alpha>1/2$ we have $W\to\infty$. With $s$ fixed, the possible $m$ range over at most $p$ consecutive integers, so $N$ lies in an interval of length $O(Xp/M)$ and $k=\lfloor F(N)/F(s)\rfloor$ lies in one of length $O(p/W)$. The pairs $(k,r)$ thus fit in a rectangle with sides $\asymp p/W$ and $\asymp W$, both tending to infinity. By the finite-field lemma the number with $Z(k,r)=0$ is $o(p)$. Each pair for that $s$ allows $O(J)$ indices since it specifies $(k,n_k)$. There are $O(M/p)$ choices of $s$, so the number of exceptions is $o(X)$.

## Primes above the split

Let $M X^\epsilon\le p\le X^{1-\epsilon}$. Set $K=X/p$, $R=p^2/X$. Then $p>m$ for large $X$. For $n\ge 2p$,
$$
 k_n v(n)\le\frac{T}{(p-1)(\log(2p)-1)} < k_p.
$$
For the strict inequality use $F(p)/p=\log p-1+O(Y/p)$. The difference between $T/F(p)$ and the displayed upper bound is $\gg K/Y\to\infty$. For $p\le n<2p$ the valuation is one. Thus $e_p=k=k_p\asymp K$, $n_k=p+r$ with $0\le r\ll R=o(p)$, and
$$
 p^k G\equiv u_k Z(k,r)\pmod p,\qquad
 u_k=((p-1)!)^{-k}\ne0.
$$
For $p\le X^{1/2-\epsilon}$, $r=0$ and $G$ retains its full exponent. The only possible loss then requires $a_p=k$. For each of the $O(M)$ possible $m$, $a_p$ is fixed, and a specified $k$ permits only $O(p)$ indices by the step size of $F(N)$. This gives $O(Mp)=o(X)$ indices because $M<p$ and $p^2\le X^{1-2\epsilon}$.

Suppose now that $p\ge X^{1/2+\epsilon}$. The pairs $(k,r)$ fit in a rectangle of side lengths $\asymp K$ and $\asymp R$ tending to infinity. A specified pair permits $O(K)$ indices by
$$
 kF(p+r)\le T<kF(p+r+1).
$$
The loss for $G$ requires $Z(k,r)=0$, which occurs in $o(KR)$ cells by the finite-field lemma. If $G$ has its full exponent, a loss for $H+G$ requires both $a_p=k$ and
$$
 Z(k,r)=c(k,m),\qquad
 c(k,m)=
 \begin{cases}
 -u_k^{-1}(p^k H\bmod p)&a_p=k,\\
 0&a_p\ne k .
 \end{cases}
$$
This is where changes in the exact initial sum matter.

In each cell $(k,r)$ for which such a loss occurs choose one witnessing $N$. In lexicographic order of the occupied cells these witnesses increase strictly, since $k_p$ is nondecreasing and $n_k$ is nondecreasing within each fixed $k$. Their $m$ values are therefore nondecreasing, with total increase $O(M)$. In each row assign the target $c(k,m)$ at the witnesses and fill the intervening gaps by keeping the preceding target, using the first for any initial gap. Use a constant on empty rows. The number of changes *within* rows is at most the total increase in $m$, hence $O(M)=o(p)=o(KR)$. The variant of the lemma now bounds these cells by $o(KR)$ as well. Since $KR=p$ and each cell allows $O(K)$ indices, this accounts for $o(X)$ indices.

## Conclusion

The uniform bounds outside the omitted prime ranges give $o(1)$ in the mean in (A) for each fixed $\epsilon$, in addition to the omitted weight $O_\alpha(\epsilon)+o(1)$. Letting $\epsilon$ tend to zero proves (A). The limit for $L$ and the inequality $B\ge L$ give (B) by Markov's inequality and dyadic summation.

The argument for (A) uses only that $H$ depends on $m$ and that increments after $m>p$ have denominator prime to $p$. In particular the proof controls cancellation even if $P$ is very large. It does not bound the extra factor $B/L$ from above, and says nothing about rational approximations outside this family.
