# Removing the exceptional cutoffs at the square-root split

This is a proposed proof, subject to further review. It supplements [the main note](truncations.md). It concerns cancellation in specific rational approximations to the series. It makes no rationality assumption on the limit.

Use the notation of the main note, in particular $F(n)=\log(n!)$, $T=F(N)$, $k_n=\lfloor T/F(n)\rfloor$, $L=\log m$. Suppose
$$
 m=\left\lfloor \frac{\sqrt N}{(\log N)^B}\right\rfloor,\qquad B\ge1\quad\text{fixed}.
$$
Call a prime $p\le m$ **tied** if the maximum of $k_n v_p(n!)$ over $m\le n\le N$ occurs at two or more indices.

**Claim.** There is an absolute $c>0$ such that, for all sufficiently large $N$,
$$
 \sum_{\substack{p\le L^{30}\\p\text{ tied}}}\frac{\log p}{p}
 \le (1-c)\log L. \tag{5}
$$
This is where one needs a strict saving. The contribution from the primes between $m$ and $\sqrt N$ in the main note allows a loss of $(B+o(1))\log L$ in this sum. At $B=1$ the coefficient $1$ alone would be inconclusive.

## A fact about primes in one interval

Let $P\to\infty$ and $y=\log P$. For every integer $1\le A\le P^{10}$, at least $P/(20y)$ of the primes $p\in[P,2P)$ satisfy
$$
 \gcd(p-1,A)\le y^{1/2}. \tag{6}
$$

Here we use the [Siegel–Walfisz theorem, in the form of Lemma 2.6 here](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/6B2287DA5C0E21824226536C45516473/S0008414X25000136a.pdf/multiplicative-structure-of-shifted-multiplicative-subgroups-and-its-applications-to-diophantine-tuples.pdf#page=10) and the [Brun–Titchmarsh inequality, Theorem 3.9](https://personal.science.psu.edu/rcv4/personal/Publications/MNTI/07.0_pp_76_107_Principles_and_first_examples_of_sieve_methods.pdf#page=15). Both appear in Montgomery and Vaughan, *Multiplicative Number Theory I*, Corollary 11.21 and Theorem 3.9.

Choose $p$ uniformly among the primes in the interval. Put $z=y^{1/4}$, let $E$ be the event that no prime $\ell\in(z,y^2]$ divides $p-1$, and put
$$
 U=\sum_{\ell\le z}v_\ell(p-1)\log\ell
$$
with $\ell$ always prime. We will use
$$
 \Pr(E)=\tfrac18+o(1),\qquad
 \mathbb E[U\,1_E]=(\tfrac1{32}+o(1))\log y. \tag{7}
$$
Indeed, the sum of $1/(\ell-1)$ over $z<\ell\le y^2$ tends to $\log 8$ and the sum of their squares tends to zero. For every fixed $j$, the sum of the probabilities that $j$ distinct such primes all divide $p-1$, taken over unordered sets, tends to $(\log 8)^j/j!$. This follows by Siegel–Walfisz for moduli up to $y^{2j}$, with an error smaller than any fixed negative power of $y$ even after summation. The $j$th elementary symmetric sum has the claimed limit by expanding the $j$th power and discarding repeated indices. The two Bonferroni inequalities followed by increasing the fixed truncation order give the first part of (7).

For the second part first truncate the sum over powers $\ell^a\mid p-1$ in $U$ at $\ell^a\le y^4$. For each $\ell\le z$ the tail has expected contribution at most
$$
 O\left(y\log\ell\sum_{a:\ell^a>y^4}\ell^{-a}\right)
 =O(y^{-3}\log\ell)
$$
by counting multiples among all integers, using $\pi(2P)-\pi(P)\asymp P/y$. The total error is $o(1)$. Now use the same Bonferroni inequalities with the nonnegative truncated weight. Siegel–Walfisz applies with moduli at most $y^{2j+4}$. Coprimality separates the extra factor, which is
$$
 \sum_{\substack{\ell\le z,\,a\ge1\\\ell^a\le y^4}}
     \frac{\log\ell}{\varphi(\ell^a)}
   =\log z+O(1).
$$
Here terms with $a\ge2$ contribute $O(1)$. Dividing by $\log y$ and increasing the fixed truncation order proves (7).

By Markov's inequality at least a proportion $1/16-o(1)$ have $E$ and $U\le(\log y)/2$. The integer $A$ has $O(y/\log y)$ prime factors larger than $y^2$. The probability of any of these dividing $p-1$ is $O(1/\log y)$ by counting multiples among all integers. The remaining primes satisfy (6), as required.

## Relations forced by a tie

Write $s_p(n)$ for the sum of the base-$p$ digits of $n$ and
$$
 M_p(n)=(p-1)v_p(n!)=n-s_p(n).
$$
The equality follows by expanding the sum of the floors $\lfloor n/p^i\rfloor$. Throughout this section $p\le L^{30}$. The constants may depend on $B$. Here $J=T/F(m)\asymp m L^{2B}$. By the localization argument in the main note, which works also for $2\le p\le L^{30}$, every maximizing index lies in $[m,m+pL^3]$. That argument uses only an $O(L)$ remainder in Legendre's formula. On this interval, for $u\le w$,
$$
 M_p(u)\left(\frac{k_u}{k_w}-1\right)
   =(w-u)\frac{L}{L-1}+O(L^{-2}). \tag{8}
$$
In fact the floor errors on the left are $O(m/J)$. We have $F(u)=m(L-1)+O(L^{35})$, $M_p(u)=m+O(L^{34})$ and $F(w)-F(u)=(w-u)(L+O(L^{33}/m))$. All remaining errors are bounded by a fixed power of $L$ divided by $m$.

If $w$ maximizes $M_p(n)k_n$, comparison with any $m\le u\le w$ gives
$$
 \frac{w-u}{L-1}\le s_p(u)-s_p(w)+O(L^{-2}). \tag{9}
$$
In particular $w-m\ll pL^2/\log p$. Also $p^{v_p(w)}>w-m$. Otherwise subtracting $p^{v_p(w)}$ from $w$ gives an admissible $u$ with digit sum one smaller, contradicting (9).

Suppose now that $s<t$ both maximize, and put $h=t-s$ and $D=s_p(s)-s_p(t)$. For this pair (9) holds with equality up to the stated error. Thus
$$
 D\ge1,\qquad |h-(L-1)D|\ll 1/L,\qquad (p-1)\mid h+D. \tag{10}
$$
The last condition follows from $h+D=M_p(t)-M_p(s)$.

There is one rational number $\lambda$ common to **all** the tied pairs for **all** these primes, provided there is a tie. Namely,
$$
 \lambda=\frac{k_t}{M_p(s)}=\frac{k_s}{M_p(t)}
        =\frac{k_s-k_t}{h+D}.
$$
The equalities follow by cross multiplication. Each such value differs from $J/m$ by $O_B(L^{C_B}/m)$ for a fixed $C_B$, since $t-m$ and $s_p(s)$ are bounded by fixed powers of $L$. But its reduced denominator is at most $h+D\le L^{35}$. Two distinct values would be at distance at least $L^{-70}$.

Let $p_0$ be the smallest tied prime in this range. If there are none there is nothing to prove. The same number
$$
 H=\frac{k_m}{\lambda}-m=t-m-s_p(t)+\frac{k_m-k_s}{\lambda} \tag{11}
$$
works at every tie. Since $(k_m-k_s)/\lambda\ll s-m+1$ by (8), using $p_0$ in (11) gives $|H|\ll p_0 L^2$. For any tied prime it follows that
$$
 t-m\le H+s_p(t)\ll p_0 L^2+pL/\log p. \tag{12}
$$

## Restricting the range of primes

First suppose $p\ge p_0 L(\log L)^2$ is tied, still with $p\le L^{30}$. By (10) and (12), $t-m\ll pL/\log p=o(p^2)$ and $D\ll p/\log p=o(p)$. In particular $p$ divides $t$. If $p$ divides $s$ as well, write $h=pj$ with $1\le j=o(p)$. Then $(p-1)\mid D+j$ is impossible. Every maximizing index strictly greater than $m$ is a multiple of $p$ by (9). Thus $s=m$, and we may write
$$
 m=pu+r,\quad 0<r<p,\qquad t=p(u+j),\quad 1\le j=o(p).
$$
Counting powers of $p$ in $(m,t]$ gives $v_p(t!)-v_p(m!)=j+e$, where $e\ge0$ counts powers beyond the first. Since $h=pj-r$, this gives $D=r-j+(p-1)e$. Hence $e=0$. If $j>1$, comparison of $t$ with $u'=p(u+1)$ contradicts (9), since $s_p(u')-s_p(t)=-(j-1)$. Thus $j=1$ and $h+D=p-1$.

It follows from (10) that $|p-1-LD|\ll 1/L$. In any dyadic interval $[P,2P)$ this allows $O(1+P/L)$ integers $p$, since each $D$ gives at most one. These primes have total weight $o(1)$ over the entire range under consideration. All remaining tied primes lie in
$$
 [p_0,\ \min(L^{30},\,p_0 L(\log L)^2)] . \tag{13}
$$
This interval has total prime weight at most $\log L+O(\log\log L)$ by the estimate in the main note. If $p_0>L^{29.1}$ the bound is already $0.9\log L+O(1)$. Otherwise we will save a fixed proportion in the smaller interval
$$
 [p_0 L^{0.7},p_0 L^{0.8}]. \tag{14}
$$

## Alignment of ties inside (14)

Take any dyadic interval $[P,2P)$ contained in (14) and again put $y=\log P$, so $y\asymp\log L$. For each tied prime in this interval fix one pair $s<t$. From (10) and (12),
$$
 D\ll P L^{0.3},\qquad
 |D-D_*|\ll P,\qquad D_*:=H/(L-1). \tag{15}
$$
When $s=m$ we have the sharper bound $|D-D_*|\ll P/y$ directly from (10) and (11).

To prove the middle estimate for $s>m$, let $b'=v_p(s)$. By (9), $p^{b'}>s-m$ and $p^{v_p(t)}>t-m\ge h$, so $v_p(h)=b'$. Since $h\ll pL^2/\log p$ and $p\ge L^{0.7}$, we have $b'=O(1)$. The number $m$ belongs to the block $[s-p^{b'},s)$. Its top digits are those of $s/p^{b'}-1$, whose digit sum is $s_p(s)-1$ because $p\nmid s/p^{b'}$. The bottom $b'$ digits contribute at most $(p-1)b'$. Thus $s_p(m)-s_p(s)\ll p$, and (9) gives $s-m\ll p L$. Now (10) and (11) give (15).

We show that at least $P/(40y)$ primes of the interval are untied. Suppose there are at least $P/(2y)$ tied primes, as otherwise this follows by the prime number theorem. For each distinct $D$ in their chosen pairs, put $V(D)=h+D$. This is the unique nearest integer to $L D$ by (10), and $p-1$ divides it. As $1\le V(D)\le L^{35}$, each $D$ can account for at most $L^{o(1)}$ different $p$ by the divisor bound. For clarity, $\tau(n)\ll_\epsilon n^\epsilon$ follows by bounding $a+1\le q^{\epsilon a}$ for every exponent $a\ge1$ at sufficiently large primes $q$, and using a constant factor for each smaller prime. We therefore have at least $P L^{-0.02}$ distinct integers $D$ in an interval of length $O(P)$.

There are two such integers with difference $1\le b\ll L^{0.02}$. Let $a$ be the corresponding difference of the $V$'s and put $\delta=b L-a$, so $|\delta|\ll1/L$. In fact
$$
 |\delta|\ll b L^{-0.98}/P. \tag{16}
$$
For $\delta\ne0$, partition the interval of possible $D$ into classes modulo $b$. On each, the fractional parts of $LD$ have step $\delta$ modulo $1$. Lifting the progression to the line, it meets $O(1+(P/b)|\delta|)$ intervals of radius $O(1/L)$ around integers. Each such interval contains at most $O(1+1/(L|\delta|))$ points. The resulting total upper bound
$$
 O\left(b+P/L+b/(L|\delta|)\right)
$$
must be at least $P L^{-0.02}$, proving (16). If $\delta=0$, (16) holds immediately.

For every $D$ in the chosen pairs, (15) and (16) imply
$$
 |b V(D)-a D|\ll b/L+D|\delta|=o(1).
$$
Thus $V(D)=a D/b$ exactly. Reduce $a/b$ to lowest terms, keeping the same letters. In particular $1\le a\le P^{10}$, $a>b$ and each $D=b u$ with a positive integer $u$. We have
$$
 h=(a-b)u,\qquad (p-1)\mid au. \tag{17}
$$

## The saving in (14)

Restrict now to the primes with $g=\gcd(p-1,a)\le y^{1/2}$, numbering at least $P/(20y)$ by (6). Discard the $O(1)$ primes dividing $a-b$ in this interval. If a remaining prime is tied with $s>m$, then $p\mid h$ and hence $p\mid u$. But $(p-1)/g$ also divides $u$, giving
$$
 D\ge u\ge p(p-1)/g\gg P^2/y^{1/2}.
$$
This contradicts $D\ll P L^{0.3}$ since $P\ge L^{0.7}$.

A tie with $s=m$ implies for some integer $j\ge1$
$$
 D=b(p-1)j/g,\qquad |D-D_*|\ll P/y.
$$
Write $Y=D_*/P$. If such a tie occurs then $Y\gg b/g$, $Y\ll L^{0.3}$ and $j\asymp Yg/b$. For fixed $g,j$ the primes are confined to an interval of length at most $C P/(Y y)$ and satisfy $p\equiv1\pmod g$. We may enlarge to this length when applying Brun–Titchmarsh. Since $\log(P/(Y y g))\gg y$, the number of such primes is
$$
 \ll \frac{P}{Y y^2\varphi(g)}.
$$
Summing first over $j$, then over $g$, gives
$$
 \ll \frac{P}{b y^2}\sum_{g\le\sqrt y}\frac{g}{\varphi(g)}
   =o(P/y).
$$
Even $\varphi(g)\gg\sqrt g$, obtained prime power by prime power, suffices. If there are no such ties the bound is automatic.

This leaves at least $P/(40y)$ untied primes, as asserted. Each dyadic interval inside (14) therefore saves at least $1/80$ in the sum of $(\log p)/p$. We can use $0.1(\log L)/\log 2+O(1)$ disjoint dyadic intervals there. Subtracting these savings from the bound for (13) proves (5), for example with $c=10^{-4}$.

## Consequence for the reduced fraction

Combine (5) with (2) in the main note. Replacing $p$ in the weight by $p-1$ changes the sum by $O(1)$. The denominator loss from tied primes up through $m$ is at most
$$
 k_m m\big((1-c)\log L+O(1)\big).
$$
Consequently the lower bound (4) in the main note holds at this split with $30$ replaced by $1-c$. Since $B\ge1$ this gives
$$
 \log\big(Q_N(S-A_N)\big)\ge (c+o(1))\,T\frac{\log L}{L}
$$
for all sufficiently large $N$. The full constant $\log 2$ for the normalized logarithm of this product is still established only in density.
