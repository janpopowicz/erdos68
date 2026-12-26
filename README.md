# Erdős Problem 68

I could not settle the irrationality of
$$
 S=\sum_{n\ge2}\frac1{n!-1}=1.253498755699953471643360937905798940369232208332013417063834\ldots
$$
The [problem page](https://www.erdosproblems.com/68) lists the question as open. For previous work on finite exclusions and partial-sum denominators, see the [aiXiv index for Problem 68](https://aixiv.online/problems/erdos-68) and [Will Cook's article on integer linear forms](https://wcook04.github.io/practical-formal-verification/maths/papers/erdos-68-factorial-denominator-irrationality.html).

## Partial results

1. **Finite exclusion.** If $S=a/q$ for integers $a,q$ with $q>0$, the [Lean proof](lean/README.md) gives
   $$
   q>10^{3\,000\,000},\qquad
   \frac{q}{\gcd(q,1\,000\,000!)}>10^{220\,000}.
   $$
   The second inequality bounds the reduced denominator of $1\,000\,000!\, S$. Large denominators remain possible. The [Lean audit](lean/Audit.lean) checks the statement for the real infinite sum. The C++ computation below provides a separate, faster check with different final witnesses.
2. **An infinite bound checked in Lean.** Keep the terms before $m$ exact and replace each later term by the sum of its geometric powers $(n!)^{-j}$ with $(n!)^j\le N!$. For this approximation $A$ and its reduced denominator $Q$, [Lean proves](lean/AuditObstruction.lean)
   $$
   Q(S-A)>(N!)^{1/25}\qquad(m^6\le N,\ N\ge3^{2400}).
   $$
   For any fixed split the product grows faster than every fixed power of $N!$. The [proof outline](verified-obstruction.md) explains why prime powers survive cancellation. This rules out a particular small-tail argument for irrationality.
3. **Choosing the best split.** The [adaptive split argument](adaptive-splits.md) gives
   $$
   \min_{2\le m\le 2\sqrt N}\frac{\log Q}{\log(N!)}\longrightarrow 1+\log 2
   \quad\text{in natural density}.
   $$
   Here $m$ can depend on $N$ and the exact reduction of the fractions. The [main note](truncations.md) gives quantitative estimates at particular splits. For $m=\lfloor\sqrt N/\log N\rfloor$ the [small-prime argument](small-primes.md) further gives $Q(S-A)\to\infty$ at every sufficiently large cutoff. For any fixed $0<\alpha<1$ and $m=\lfloor N^\alpha\rfloor$, the [moving split argument](moving-split.md) gives the lower bound $1+\log(1/\alpha)-o(1)$ in density for the normalized logarithm. The full asymptotic arguments in these notes have not been formally verified or independently reviewed.

## Counting cancellation modulo primes

A separate [Lean theorem](lean/Cancellation.lean) applies to all primes. In any rectangle of $K$ consecutive nonnegative exponents $k$ and $R$ consecutive indices $0\le r<p$, the number of pairs with
$$
  \sum_{i=0}^r ((i!)^{-1})^k=0 \pmod p
$$
is at most $5KR/D$ for each integer $D\ge1$ satisfying $D^3\le K$ and $D^{3D+7}\le R$. In particular the fraction goes to zero uniformly as $K,R\to\infty$. The same estimate holds for an arbitrary target $c(k,r)$ in place of zero if one adds the number of changes of target between consecutive positions in the same row. The [application](truncations.md#a-rate-for-the-convergence-in-density) gives a mean absolute error of order at most $(\log\log X)^2/\log X$ for the normalized logarithm on $X\le N<2X$. This asymptotic deduction uses additional estimates outside Lean.

## Relation to prior work

The [forum discussion](https://www.erdosproblems.com/forum/thread/68#post-8969) studies the least common multiple of the ordinary denominators $n!-1$. [Yi Yu's December 3 preprint](https://aixiv.online/abs/2612.01509) studies large primes in the reduced denominators of the ordinary partial sums. The notes here treat a different family of rational approximations built from the known geometric expansion. I did not locate the same reduced-denominator theorem in these sources. This search does not establish priority.

A [December 12 report](https://raw.githubusercontent.com/caolvchong218/open-math-agents/aad4cd7719d67dd26c2dc4f91de2e8710c77aca5/research/lts-20261212/erdos68/README.md) gives a Lean-checked bound $q>10^{33\,110}$. The finite bounds above raise the precision and also constrain the part left after dividing out the gcd with a large factorial. Finite exclusion and the underlying determinant argument were known before this calculation.

## How to verify the finite calculation

From this directory, using a C++17 compiler and GMP, run

```sh
g++ -std=c++17 -O3 -Wall -Wextra certificate.cpp -lgmpxx -lgmp -o certificate
python3 small_test.py
nice -n 15 ./certificate
```

The main program is single-threaded. It took about 86 seconds of CPU time on this machine. The two large runs used the commands below, with the last two arguments requesting a common binary prefix for comparison. The prefix files are temporary and can be regenerated.

```sh
nice -n 15 ./certificate 20000000 10500 3000000 1000000 220000 19999960 prefix1.tmp
nice -n 15 ./certificate 20000200 8715 3000000 1000000 220000 19999960 prefix2.tmp
cmp prefix1.tmp prefix2.tmp
sha256sum prefix1.tmp prefix2.tmp
```

The arguments are the precision in bits, the last index treated by direct summation, the first exponent of 10, the factorial index, the second exponent of 10, and optionally the number of fractional bits to verify and the output path. The file format is GMP's raw integer format. Both files containing $\lfloor 2^{19\,999\,960}S\rfloor$ had SHA-256 digest

```text
59a51af2e77bb980fbec166cb3501602b5fee8abcf7cac3cdff22ad4e6b6533b
```

[Run 1](results.txt) and [run 2](check2.txt) use different splits and precisions with the same C++ code. [The Python test](small_test.py) independently evaluates the original summands by fixed-point division for four smaller cases and checks every requested binary digit.

### Bounding the error

Set $X=2^P$ and let $m$ be the last directly summed index in the program. These parameters are independent of the ones in the mathematical note. The code computes an integer $A$ and a positive integer $E$ with
$$
 A<XS<A+E.
$$

The initial sum through $m$ is grouped into $b$ blocks. The program evaluates each block as a single fraction by the identity $a/b+c/d=(ad+bc)/(bd)$, scales it by $X$, then rounds down. This loses less than one unit per block.

For $n>m$, sum by columns using
$$
 \frac{1}{n!-1}=\sum_{k\ge1}(n!)^{-k}.
$$
All terms are positive. In column $k$, take a last index $r$ satisfying $(r!)^k\ge X$. Only this inequality is required. A floating-point estimate suggests $r$, then the program verifies the inequality with integers. The function `column(l,r,k)` returns
$$
 \left(\sum_{j=l+1}^r (r!/j!)^k,\ (r!/l!)^k\right).
$$
This follows by splitting the interval at any intermediate integer. With $l=m$, the first component divided by the second and by $(m!)^k$ is the exact sum of the retained column. The rounded-down scaled column loses less than one unit. The omitted portion of the column costs at most
$$
 \frac{X}{(r!)^k}\sum_{j\ge1}(r+1)^{-kj}\le 1/r<1.
$$

Let $K$ be the first omitted column, so $((m+1)!)^K\ge X$. For all remaining columns together, geometric comparison in both indices gives
$$
 X\sum_{n>m}\sum_{k\ge K}(n!)^{-k}
 \le 2X\sum_{n>m}(n!)^{-K}
 \le\frac{2X}{((m+1)!)^K}\frac1{1-(m+2)^{-K}}<4.
$$
Thus $E=b+2(K-1)+4$ suffices. The first run used 31 direct blocks and 159 columns, giving $E=353$.

### Excluding rational denominators

Suppose $L/D<x<(L+W)/D$, and set $B=10^d$. The program finds integers $r,s$ and verifies directly that
$$
 \gcd(r,s)=1,\qquad s>B,\qquad
 B\max(|sL-rD|,|s(L+W)-rD|)<D.
$$
The last test implies $|sx-r|<1/B$. If $x=a/q$ with $1\le q\le B$, the integer $sa-rq$ has magnitude less than one. Its vanishing would force $s\mid q$, which contradicts $s>B$. Only the three tests matter. The batched Euclidean algorithm in `reduce` supplies candidates.

For $x=S$ use $(L,W,D)=(A,E,X)$. For the second test, put $F=1\,000\,000!$ and $R=AF\bmod X$. The code verifies $R+EF<X$, so
$$
 1+R/X<1+\{FS\}<1+(R+EF)/X.
$$
It rounds the two endpoints outwards to a smaller power-of-two denominator and applies the same test. If $S=a/q$ is reduced, the denominator of $1+\{FS\}$ is $q/\gcd(q,F)$. The calculation also gives
$$
 0.348093673615<\{FS\}<0.348093673616.
$$

## What is missing

The exact elementary criterion is that $S$ is irrational if and only if $N!S$ is nonintegral for arbitrarily large $N$. Indeed, a rational denominator divides every sufficiently large factorial, and even one integral value of $N!S$ would imply rationality. The finite calculation certifies nonintegrality up to one factorial index. The denominator estimates in the note concern the truncations, so they cannot supply the infinitely many indices required by this criterion.
