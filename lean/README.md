# Checking the finite bounds in Lean

The file [Audit.lean](Audit.lean) states exactly what is being checked, without using any project-specific abbreviation for the series. Under the hypothesis
$$
 \sum_{n\ge0}\frac1{(n+2)!-1}=a/q,\qquad a\in\mathbb Z,\ q\in\mathbb N,\ q>0,
$$
the proof gives both
$$
 10^{3\,000\,000}<q,\qquad 10^{220\,000}<q/\gcd(q,1\,000\,000!).
$$
It applies even if the fraction is unreduced. The theorem leaves open whether such a fraction exists.

## Replay

With elan and Lake on the path, run `./verify.sh` from this directory. The toolchain file pins Lean 4.34.1. The Lake manifest pins mathlib and its dependencies. The first run may download several gigabytes. The script runs the large arithmetic files one after another at low priority to limit memory use. Existing build files are reused.

The final audit checks that the arithmetic certificates do not use axioms. The conclusion about the real sum depends only on `propext`, `Classical.choice` and `Quot.sound`. The real estimates and numerical data are part of the proof. Neither the C++ program nor a file of precomputed digits is needed.

## Proof structure

1. [Series.lean](Erdos68/Series.lean) defines the exact series and bounds the positive tails. [Blocks.lean](Erdos68/Blocks.lean) proves binary splitting identities. [Enclosure.lean](Erdos68/Enclosure.lean) bounds the total rounding and truncation errors for any integer calculation satisfying [Raw.lean](Erdos68/Raw.lean).
2. [Head.lean](Erdos68/Head.lean) and the nineteen `Range` modules treat the original terms through 10,500 and the first 159 powers for larger indices. [Enclosed.lean](Erdos68/Enclosed.lean) combines them. For $D=2^{20\,000\,000}$ they supply the integer $U$ in $U\le DS\le U+353$.
3. [Find.lean](Erdos68/Find.lean) uses a recursive Euclidean algorithm to propose Farey neighbors independently for $S$ and $1\,000\,000!\, S$. [Bounds.lean](Erdos68/Bounds.lean) checks exact integer inequalities and the determinant. If $a/b<x<c/d$ and $bc-ad=1$, the denominator of $x$ is at least $b+d$ whenever it is rational. [Farey.lean](Erdos68/Farey.lean) proves the implication including the adjustment for the gcd.
4. [Erdos68.lean](Erdos68.lean) combines these results. The chosen search algorithm and the meta code in [Compute.lean](Erdos68/Compute.lean) only propose integers. Each large arithmetic condition is proved by kernel reduction. The optional [generate.py](generate.py) rewrites the batch files from their parameters. Their correctness does not rely on running Python.

A [December 12 write-up by caolvchong218](https://raw.githubusercontent.com/caolvchong218/open-math-agents/aad4cd7719d67dd26c2dc4f91de2e8710c77aca5/research/lts-20261212/erdos68/README.md) reports a Lean proof of an earlier bound $q>10^{33\,110}$ using a Farey argument. The present formalization uses binary splitting and the power expansion to make a much larger precision practical.

## Local verification records

The [rebuild log](replay.log) shows a run starting with the project's compiled files removed and the pinned mathlib files available. It includes the output of the axiom audit. The [kernel replay log](kernel.log) records a second pass over all 32 modules in the finite calculation, using the following command after the build.

```sh
LEAN_NUM_THREADS=1 nice -n 10 lake env leanchecker -v Erdos68
```

This rechecks the compiled declarations against their imports using the Lean kernel. It uses the same kernel as the compiler.

## A theorem for all primes

The second library proves a uniform estimate on zeros of sums of inverse factorial powers. It is independent of the finite calculation. Run `./verify-cancellation.sh` to build it and check [the literal statement](AuditCancellation.lean). See the [verification record](cancellation.log).

For a prime $p$, count the pairs $(k,r)$ in the rectangle $b\le k<b+K$, $a\le r<a+R\le p$ for which
$$
 \sum_{i=0}^r ((i!)^{-1})^k=0 \quad\text{in }\mathbb F_p.
$$
For any positive integer $D$ such that $K\ge D^3$ and $R\ge D^{3D+7}$ the number is at most $5KR/D$. The theorems in [Cancellation.lean](Cancellation.lean) give this estimate and its consequence that the fraction goes to zero uniformly as $K,R$ both tend to infinity.

For a target $c(k,r)$ in place of zero, the theorem `inverse_factorial_targets` adds at most one hit per change between adjacent targets in each row. This is used in the [argument for a moving split](../moving-split.md). For constant targets, even if they differ across rows, no extra term is needed.

The proof has four parts.

* [Polynomial.lean](Cancellation/Polynomial.lean) proves that a determinant of polynomials is nonzero and bounds its degree. Strict rearrangement gives a unique highest-degree term.
* [Blocks.lean](Cancellation/Blocks.lean) counts exceptional residues using the polynomial root bound. For all other residues, invertibility bounds the number of exponents in each consecutive block.
* [Prefix.lean](Cancellation/Prefix.lean) converts a pair of vanishing sums into an equation involving falling factorials.
* [Count.lean](Cancellation/Count.lean) counts isolated hits and pairs with small gaps. The number of preceding target changes is included when assigning isolated hits to distinct positions.

The [application to reduced denominators](../truncations.md) also uses separate asymptotic arguments, which are outside this Lean theorem.

## An infinite bound for the actual series

The third library proves that a family of rational approximations cannot have small positive errors after their reduced denominators are cleared. For $m^6\le N$ and $N\ge3^{2400}$, the scaled error exceeds $(N!)^{1/25}$. For a fixed split it grows faster than every power of $N!$. See the [mathematical outline](../verified-obstruction.md), the [literal statement](AuditObstruction.lean) and the [main module](Obstruction.lean).

Run `./verify-obstruction.sh` to build this part and check the statement. The [log](obstruction.log) records the axiom audit and kernel replay. The only modules shared with the finite calculation are [Raw.lean](Erdos68/Raw.lean) and [Series.lean](Erdos68/Series.lean). Neither contains the large numerical witnesses.
