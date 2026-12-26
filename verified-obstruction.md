# An infinite bound checked in Lean

Let $S=\sum_{n\ge2}1/(n!-1)$. For integers $2\le m\le N$ write $F(n)=\log(n!)$, $k_n=\lfloor F(N)/F(n)\rfloor$, and
$$
 A=\sum_{2\le n<m}\frac1{n!-1}+
    \sum_{m\le n\le N}\sum_{j=1}^{k_n}\frac1{(n!)^j},
 \qquad Q=\operatorname{den}(A).
$$
Here $Q$ is the denominator of the reduced fraction. The maximum power in each row is calculated in Lean by the integer logarithm, so rounding a floating point number is never needed.

## What was proved

The [literal Lean statement](lean/AuditObstruction.lean) and [proof](lean/Obstruction.lean) give
$$
 Q(S-A)>(N!)^{1/25}\quad\text{if }N\ge3^{2400}\text{ and }m^6\le N. \tag{1}
$$
This enormous threshold simplifies the inequalities. There was no attempt to minimize it. For any fixed split, or any choice $m=m(N)$ with $m(N)^d\le N$ eventually for every fixed positive integer $d$, the Lean proof also gives
$$
 \frac{Q(S-A)}{(N!)^k}\longrightarrow+\infty
 \quad\text{for every fixed integer }k\ge0. \tag{2}
$$

If $S=a/q$ were rational, then $qQ(S-A)$ would be a strictly positive integer. An irrationality strategy would be to make $Q(S-A)$ tend to zero along a subsequence. These results rule out that strategy in the stated ranges. They do not contradict rationality.

## Proof outline

**1. Exact prime exponents.** Let $p$ be a prime with $\max(m,32)\le p$ and $p^2\le N$. The main arithmetic fact is
$$
 v_p(Q)=k_p. \tag{3}
$$
To see this, write $n=pu+r$, $0\le r<p$. Legendre's formula gives $v_p(n!)=u+t$, $t=v_p(u!)\le u/(p-1)$. Comparing the entries in blocks of $p$ factors gives
$$
 (pu)!\ge(p!)^u(u!)^p
$$
because $pi+j\ge(i+1)j$ for $1\le j\le p$. For $u\ge2$,
$$
 (p+1)^{u+(p+1)t}\le(p+1)^{6(u-1)}
 \le2^{p(u-1)}\le(u!)^p.
$$
Here $(p+1)^6\le 2^p$ for $p\ge32$ by induction. Since $p!\le(p+1)^p$, these bounds yield
$$
 ((p+1)!)^{v_p(n!)}\le n!\qquad(n>p),
$$
including $u=1$ by inspection. Consequently $k_n v_p(n!)\le k_{p+1}$ whenever $n>p$. Also $k_p\ge p$ because $N!\ge(p^2)!\ge(p!)^p$. It follows that
$$
 ((p+1)!)^{k_p}\ge (p!)^{k_p+1}>N!,
$$
so $k_{p+1}<k_p$. Before the split, each $n!-1$ is less than $p^p$. Thus among all individual denominators exactly one has the largest exponent of $p$, namely the term $(p!)^{-k_p}$. This proves (3). The details are in [Factorial.lean](lean/Obstruction/Factorial.lean) and [Denominator.lean](lean/Obstruction/Denominator.lean).

**2. A prime sum without asymptotic error terms.** Put $W(n)=\sum_{p\le n}\log p/(p-1)$ over primes. For $n\ge1$ we have
$$
 \log n-1\le W(n)\le\log n+10.
$$
Indeed, the sum of the base-$p$ digits of $n$ is at most $(p-1)(1+\lfloor\log_p n\rfloor)$. Legendre's formula gives
$$
 F(n)\le nW(n)\le F(n)+\theta(n)+\psi(n)
$$
where $\theta,\psi$ are the two Chebyshev functions. Use $n(\log n-1)\le F(n)\le n\log n$ and the bounds $\theta(n)\le n\log 4$, $\psi(n)\le n(\log 4+4)$ from Mathlib. For a prime $p$,
$$
 p(W(p)-W(p-1))=\log p+\frac{\log p}{p-1}\le W(p-1)+3.
$$
It follows from $\log(1+t)\le t$ that $\log(W(p)+3)-\log(W(p-1)+3)\le1/p$. The difference at a composite integer is zero. Telescoping gives
$$
 \sum_{M<p\le H}\frac1p\ge \log\frac{\log H+2}{\log M+13}.
$$
See [Weighted.lean](lean/Obstruction/Weighted.lean) and [Reciprocals.lean](lean/Obstruction/Reciprocals.lean).

**3. The reduced denominator.** Combining (3) and $k_p\log p\ge F(N)/p-\log p$, we obtain
$$
 \log Q\ge F(N)\log\frac{\log H+2}{\log M+13}-H\log 4
 \qquad(\max(m,32)\le M\le H,\ H^2\le N). \tag{4}
$$
Take $M=\max(m,3^{400})$ and $H=M^3$ under the hypotheses of (1). Then $\log M\ge400$ and the logarithm in (4) is at least $\log 3-13/400>1.06$. Since $F(N)\ge399N$, (4) gives $\log Q\ge1.05 F(N)$. The [general inequality](lean/Obstruction/Lower.lean) and [numerical constants](lean/Obstruction/Sixth.lean) both have Lean proofs.

**4. Comparison with the infinite sum.** Direct geometric summation gives
$$
 \frac1{(N+1)!}<S-A\le\frac{2N+4}{N!}.
$$
The lower bound comes from the first entirely omitted row. The [formal proof](lean/Obstruction/Error.lean) includes convergence of the tails via [Series.lean](lean/Erdos68/Series.lean). Since $\log(N+1)\le N\le F(N)/399$, this proves (1). To obtain (2) use $H=M^d$ in (4), taking $d$ so large that $\log(d/2)\ge k+3$. The [final module](lean/Obstruction.lean) proves the limit.

## Scope of verification

Run the [replay script](lean/verify-obstruction.sh) from the Lean project. The [log](lean/obstruction.log) includes the axiom audit and the kernel recheck of all eight modules. This proof is independent of the large finite computation. The stronger conclusions in the [main note](truncations.md) and [adaptive split argument](adaptive-splits.md) have additional steps outside Lean.
