<a name="title"></a>

# Prime factors of a possible counterexample to Giuga’s conjecture

**Mathias Lin** · AI-assisted research manuscript · 18 December 2026

[Read the PDF](Giuga-Prime-Factor-Bounds.pdf) · [Lean proof guide](#proofmap) · [Editable source](source/) · [Offline HTML](Giuga-Prime-Factor-Bounds.html) (choose **Download raw file**)

<details>
<summary>Contents</summary>

- [1. The question and the theorems](#question)
- [2. From a power sum to a set of primes](#local)
- [3. Which small primes must occur?](#prefix)
- [4. The cost of changing the reference set](#count)
- [5. Why 8,138 factors cannot work](#approx)
- [5.1. Completing the reciprocal sum](#completion)
- [6. When a small prime is missing](#tail)
- [7. A short interval with only six choices](#window)
- [8. Combining the local congruences](#crt)
- [8.1. Assigning the congruence credits](#layers)
- [9. Two polynomial inequalities](#poly)
- [10. The graph forces ten large factors](#graph)
- [10.1. Evaluating the two bounds](#arithmetic)
- [11. What the two formal proofs establish](#comparison)
- [11.1. Four thresholds and an integer recurrence](#firstcount)
- [11.2. A product bound before the interval test](#firstprime)
- [11.3. What changes from earlier work](#contribution)
- [Appendix A. Additional size restrictions](#sizes)
- [Appendix A.1. Finite comparisons](#sizechecks)
- [Appendix B. Reproducing the computations](#replay)
- [Appendix B.1. Finding each Lean proof](#proofmap)
- [Appendix B.2. A graph vertex by hand](#walkthrough)
- [Appendix B.3. Checks in the archived proofs](#certificates)
- [Appendix B.4. The strengthened Lean proof](#upgrade)
- [Appendix C. A conditional interval count](#quadratic)
- [Appendix C.1. Bounding the largest prime](#bands)
- [Appendix C.2. The quotient sieve in Lean](#discounts)
- [References and research record](#references)

</details>

## Abstract

Every prime $`n`$ passes Giuga’s power-sum test

```math
\sum_{a=1}^{n-1}a^{n-1}\equiv -1\pmod n.
```

We prove that a composite $`n>1`$ passing this test must have at least **8,146 distinct prime factors**, with the largest at least **740,189**. Hughes gave a lower bound of 8,138 factors. Grau and Sánchez Galán proved the largest must exceed 721,282. If any of $`5,7,13`$ is absent, at least 434 prime factors exceed 740,000 and the largest is at least **746,231**.

We bound the number of primes missing from a reference set and use the exact reciprocal sum to rule out 8,138 factors. If all three small primes divide $`n`$ and the largest factor is below 740,189, simultaneous congruences and polynomial estimates force ten factors into an interval that admits at most six.

Lean’s kernel verifies **both main bounds** using only the three standard axioms. The [strengthened proof](#upgrade) replaces all 20 compiled checks used for the largest prime in the archived second proof. A separate conditional upper bound on $`P`$ in [Appendix C.2](#discounts) still uses one compiled check.

> **Scope.** Both main bounds hold at every size. Whether a composite number can pass the test remains open.

## How to read this paper

[Sections 2–5](#local) treat the count and [§§6–10](#tail) the largest prime. [Section 11](#comparison) compares the proofs and [§11.3](#contribution) identifies what changes from earlier work. [Appendix B](#replay) links the [proof archive](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969), [successful build](https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/runs/49867143379) and [Lean declarations](#proofmap). [Appendices A](#sizes) and [C](#quadratic) give further results with their verification status.

AI agents developed the proofs, code and text under Mathias Lin’s direction. The paper has not undergone external peer review.

<a name="question"></a>

# 1. The question and the theorems

For an integer $`n>1`$, consider the congruence

```math
\sum_{a=1}^{n-1}a^{n-1}\equiv -1\pmod n. \qquad (1)
```

If $`n`$ is prime, Fermat’s little theorem makes every summand equal to $`1`$ modulo $`n`$. There are $`n-1`$ summands. In 1950 Giuseppe Giuga asked whether the converse holds. Write $`S`$ for the set of prime divisors of $`n`$, $`K=\omega(n)=|S|`$ and $`P=P(n)=\max S`$.

> **Theorem 1.** If $`n>1`$ is composite and satisfies (1), then $`K\ge 8146`$ and $`P\ge 740189`$.

> **Theorem 2.** Under the same hypotheses, if at least one of $`5,7,13`$ does not divide $`n`$, then at least $`434`$ distinct prime divisors exceed $`740000`$ and $`P\ge746231`$.

In particular, Theorem 1 makes no assumption about divisibility by $`146965=5\cdot7\cdot13\cdot17\cdot19`$. Theorem 2 uses only the first three of these five primes.

## Why the exact conditions matter

The number $`30`$ illustrates a gap between tests. Its factors satisfy

```math
\frac12+\frac13+\frac15=1+\frac1{30}.
```

Yet $`30`$ fails (1). Modulo $`3`$, its terms occur in blocks whose sum is zero because the exponent $`29`$ is odd. The required residue is $`-1`$. Even an exact reciprocal identity can miss a necessary condition. Conversely, replacing the equality by a lower bound loses information that can exclude a whole factor count.

## Earlier benchmarks

[Borwein and coauthors](#references) developed the compatible-prime method. In 2013 Borwein, Maitland and Skerritt obtained $`K\ge4771`$. [Hughes, edition 7](https://mathdiscoveries.org/results/giuga) gives $`K\ge8138`$ and a set of that size passing seven relaxed tests. [Grau and Sánchez Galán](https://arxiv.org/pdf/2612.08266v1) give $`P>721282`$. We use methods from these works and the [Hexagon manuscript](https://hexagonmath.org/pdf/2612.00263v1). Their reported numerical bounds are comparison points. Neither theorem assumes them, and we make no claim of historical priority.

<a name="local"></a>

# 2. From a power sum to a set of primes

Throughout, $`n`$ is a composite solution of (1). A set of primes is **normal** if no member divides another member minus one. For example, a normal set containing $`3`$ cannot contain $`7`$.

## Local conditions

Fix $`p\mid n`$ prime. Add the term $`a=0`$ and divide the resulting range into $`n/p`$ complete blocks modulo $`p`$. In the cyclic group of nonzero residues, a generator $`u`$ gives a geometric sum with ratio $`u^{n-1}`$. The sum vanishes unless $`p-1\mid n-1`$, in which case every term is $`1`$ and the block sums to $`-1`$ modulo $`p`$. The residue in (1) is nonzero, so

```math
p-1\mid n-1,\qquad n/p\equiv1\pmod p. \qquad (2)
```

The second condition excludes $`p^2\mid n`$. Thus $`n`$ is squarefree and $`n=\prod_{p\in S}p`$. If $`n`$ were even, it would have an odd prime divisor whose even predecessor divided the odd integer $`n-1`$. Also, $`p\mid q-1`$ for $`p,q\in S`$ would force $`p`$ to divide both $`n`$ and $`n-1`$. Hence $`S`$ is a normal set of odd primes. Conversely, (2) for every prime divisor implies (1) by the same block sum and the Chinese remainder theorem.

## Two global identities

For each $`p\in S`$, only one term of $`\sum_{q\in S}n/q`$ survives modulo $`p`$, and it equals $`1`$ there. The sum exceeds $`1`$ since $`n`$ is composite. Squarefreeness therefore gives a positive integer $`v`$ with

```math
\sum_{p\in S}\frac np=vn+1,\qquad \sum_{p\in S}\frac1p=v+\frac1n>1. \qquad (3)
```

We also need the congruence attributed to Mavrotheris in [Hughes’s formalization](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Giuga/UnconditionalAndDigits.lean#L207). Let $`b`$ count primes in $`S`$ congruent to $`3`$ modulo $`4`$. Each Legendre symbol $`\left(\frac{n/p}{p}\right)`$ equals $`1`$. Pairing the symbols in their product by quadratic reciprocity gives $`(-1)^{\binom b2}=1`$.

Expand $`n=\prod_{p\in S}(1+(p-1))`$ modulo $`8`$. The terms of degree at least three vanish. The quadratic terms sum to $`4\binom b2\equiv0`$. Thus $`n\equiv1+\sum_{p\in S}(p-1)`$. Multiplying the first identity in (3) by $`n`$ and using that every odd square is $`1`$ modulo $`8`$ yields $`\sum_{p\in S}p\equiv v+n`$. Subtraction gives

```math
K\equiv v+1\pmod8. \qquad (4)
```

<a name="prefix"></a>

# 3. Which small primes must occur?

Suppose for contradiction that $`K<8146`$. We first force $`5,7,13`$ into $`S`$. The same elementary observation will later control a much larger weighted graph.

## A bound from incompatible pairs

Take a finite pool of possible primes with nonnegative weights $`w(p)`$. Join $`p<q`$ only when $`p\mid q-1`$. Assign each edge a nonnegative amount so that the incident amounts at each vertex sum to at most its weight. A normal selection omits at least one endpoint of every edge. Charge each edge to one omitted endpoint. The total charged there cannot exceed that endpoint’s weight. Consequently,

```math
\sum_{p\ \text{selected}}w(p)\le\sum_{p\ \text{in pool}}w(p)-\sum_e a_e. \qquad (5)
```

For instance, weights $`8,3,4`$ at $`3,7,13`$ allow amounts $`3,4`$ on the two edges from $`3`$. A selection can take $`3`$ alone or the other two, so the bound $`15-7=8`$ is sharp.

## The four excluded cases

Let $`S_0`$ be the primes of $`S`$ below $`x_0`$, and $`S_1=S\setminus S_0`$. Put $`J=10^5`$ and $`m_0=\lfloor J(1-\sum_{p\in S_0}1/p)\rfloor`$. For a cutoff $`x_1`$ use all primes $`x_0\le p<x_1`$ compatible with $`S_0`$, with weight $`\lceil x_1J/p\rceil-J`$. Call the right side of (5) $`\Phi`$. Each prime of $`S_1`$ at or above $`x_1`$ contributes at most $`J`$ to $`x_1J\sum_{p\in S_1}1/p`$. From (3),

```math
x_1m_0<x_1J\sum_{p\in S_1}\frac1p\le J|S_1|+\Phi.
```

| $`S_0`$ | $`x_0`$ | $`x_1`$ | $`m_0`$ | Edges | $`\Phi`$ | Minimum $`K`$ |
|:--|--:|--:|--:|--:|--:|--:|
| $`\{3\}`$ | 5 | 92,000 | 66,666 | 2,608 | 5,224,792,108 | 9,086 |
| $`\varnothing`$ | 7 | 87,000 | 100,000 | 6,356 | 7,790,291,032 | 9,098 |
| $`\{5\}`$ | 13 | 68,000 | 80,000 | 2,816 | 4,527,661,514 | 9,125 |
| $`\{5,7\}`$ | 17 | 97,000 | 65,714 | 2,910 | 5,462,399,893 | 9,121 |

The last column is $`|S_0|+\lfloor(x_1m_0-\Phi)/J\rfloor+1`$. The [four edge lists](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Giuga) and [prefix proof](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Prefix.lean) check these cases. They exhaust the alternatives to $`5,7,13\in S`$. Indeed, first decide $`3`$, then $`5`$, then $`7`$, then $`13`$. Once $`5`$ occurs, $`11`$ is forbidden. We call $`\{5,7,13\}`$ the **core**.

<a name="count"></a>

# 4. The cost of changing the reference set

Set $`B=321053`$, $`L=10^{12}`$, $`Y=10^8`$ and $`w(p)=\max(0,\lceil LB/p\rceil-L)`$. Let $`t`$ count factors above $`Y`$. By (3), $`LBv<\sum_{p\in S}LB/p`$. Each prime contributes at most $`L+w(p)`$, and for $`p>Y`$ it contributes less than $`0.004L`$. Hence

```math
LBv+996000000000\,t<LK+\sum_{p\in S}w(p). \qquad (6)
```

## The reference set and its unused weights

Scan the primes from $`5`$ through $`B`$ in increasing order. Retain $`q`$ if no retained $`p`$ divides $`q-1`$. The resulting set $`G`$ starts with $`5,7,13,17,19`$ and ends at $`B`$. The [integer calculation](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/check_second.py) gives

```math
|G|=8135,\qquad W=\sum_{p\in G}w(p)=312918294888153685.
```

There are 7,725 primes $`q>13`$ through $`B`$ outside $`G`$ compatible with the core. Assign their weights to incompatible members of $`G`$. Give each $`p\in G`$ capacity $`w(p)`$. Visit $`p>13`$ in increasing order, moving $`23`$ to the end. For each $`p`$ visit eligible outside primes $`q=1+2jp`$ in increasing order. Transfer the smaller of the remaining capacity and the unpaid weight. Every outside balance reaches zero.

Write $`r_p`$ for the unused capacity at $`p`$ and $`s=|G\setminus S|`$. A selected outside prime receives transfers only from absent reference primes. Since a present reference prime uses its own weight, the total is at most $`W-\sum_{p\in G\setminus S}r_p`$. For any $`a\ge0`$, it follows that

```math
\sum_{p\in S}w(p)+as\le W+\sum_{p\in G}\max(0,a-r_p). \qquad (7)
```

## One inequality for all four cases

With $`a=0`$, (6) and (7) give $`K>Bv-W/L`$. Since $`K<8146`$, we have $`v=1`$ and $`K\ge8135`$. Now (4) leaves only $`K=8138`$. At $`a=8607879666`$ the sum of shortfalls in (7) is $`288353282935`$. Substitution gives

```math
as+996000000000\,t<3583241436620.
```

As $`115a\le996000000000`$ and $`417a>3583241436620`$, we conclude

```math
s+115t\le416,\qquad t\le3. \qquad (8)
```

<a name="approx"></a>

# 5. Why 8,138 factors cannot work

Equation (8) limits how many reference primes may be replaced. It does not cap the size of the replacements. The missing ingredient is the tiny discrepancy $`1/n`$ in (3). To use it, define

```math
g=\prod_{p\in G}p,\qquad \Delta=\sum_{p\in G}\frac gp-g,\qquad \epsilon=\frac{\Delta}{g}.
```

Thus the reciprocal sum of $`G`$ is $`1+\epsilon`$. Direct integer arithmetic gives $`10^{40732}<g<10^{40733}`$ and $`0<\Delta<g`$. For each $`p\in G`$ we have $`\Delta\equiv g/p\not\equiv0\pmod p`$, so $`\gcd(g,\Delta)=1`$. The [Euclidean calculation](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-8146/expected.txt) takes 78,844 divisions, with largest quotient $`1,088,728`$.

## An approximation lemma

Write $`\|x\|`$ for the distance from $`x`$ to the nearest integer. Suppose $`0<a<d`$ are coprime integers and every quotient in the Euclidean algorithm for $`d,a`$ is at most $`q_{\max}`$. For $`1\le z<d`$ and $`C>4(q_{\max}+1)`$,

```math
\left\|\frac{za}{d}\right\|>\frac1{Cz}. \qquad (9)
```

**Proof.** If $`2z\ge d`$, coprimality gives distance at least $`1/d`$. Otherwise, in the ordinary continued fraction for $`a/d`$, take the first convergent $`h/b`$ with $`b>2z`$. It exists since the final denominator is $`d`$. The denominator recurrence gives $`b\le2z(q_{\max}+1)`$. The convergent error is at most $`1/b^2`$, even at the exact final convergent.

For any integer $`j`$, the integer $`zh-jb`$ is nonzero since $`\gcd(h,b)=1`$ and $`0<z<b`$. The triangle inequality now gives

```math
\left|\frac{za}{d}-j\right|\ge\frac1b-\frac z{b^2}>\frac1{2b}\ge\frac1{4z(q_{\max}+1)}.
```

This proves (9). In particular $`C=10^7`$ works for $`\epsilon`$.

## The role of the denominator

An omission of $`p`$ subtracts $`1/p`$ from the reference sum. An addition of $`q`$ adds $`1/q`$. Multiply the net change by the product of the primes changed so far and the result is an integer. The remaining discrepancy must therefore account for the distance in (9). If every remaining prime were enormous, their reciprocals would be too small to do so. We next quantify that observation.

<a name="completion"></a>

# 5.1. Completing the reciprocal sum

Let $`\mathcal{M}=G\setminus S`$ and $`m=\prod_{p\in \mathcal{M}}p`$. Initially let $`A`$ contain the additions in $`S\setminus G`$ up to $`Y`$, and let $`R`$ contain those above $`Y`$. We will move one prime at a time from $`R`$ into $`A`$. At every stage put $`u=\prod_{p\in A}p`$ and $`z=mu`$. Empty products are one. Since $`v=1`$, subtracting the reciprocal sums gives

```math
\eta=\sum_{p\in \mathcal{M}}\frac1p-\sum_{p\in A}\frac1p-\epsilon=\sum_{q\in R}\frac1q-\frac1n. \qquad (10)
```

Multiplying the first two sums by $`z`$ clears their denominators. For $`z<g`$, (9) yields $`z|\eta|\ge\|z\epsilon\|>1/(10^7z)`$.

**If primes remain**, take $`q=\min R`$. Then $`0<\eta<3/q`$, because $`q<n`$ and at most three terms remain. Thus $`q<3\cdot10^7z^2`$. Moving $`q`$ into $`A`$ changes $`z`$ to $`z'=zq`$, so $`10^4z'\le(10^4z)^3`$.

**At the last step**, $`R`$ is empty, $`\eta=-1/n`$ and $`n=gu/m`$. Therefore $`z|\eta|=m^2/g`$, giving $`g<10^7m^2z`$ if $`z<g`$. Induction on the number of remaining primes gives at every stage

```math
g\le10^7m^2(10^4z)^{3^{|R|}}. \qquad (11)
```

Indeed, the last step proves the base case and the cubic inequality proves the induction step. If $`z\ge g`$ at any stage, (11) already holds there. We never apply (9) outside its range.

## The contradiction

Initially $`|R|=t`$ and $`|A|+t=s+3`$ since $`8138-8135=3`$. Hence $`m\le10^{6s}`$ and $`10^4z\le10^{14s+28}`$. Equation (11) bounds $`g`$ by $`10^{e(s,t)}`$ with $`e(s,t)=7+12s+(14s+28)3^t`$. Each column uses the largest $`s`$ allowed by (8).

| Number $`t`$ above $`10^8`$ | 0 | 1 | 2 | 3 |
|:--|--:|--:|--:|--:|
| Maximum omissions $`s`$ | 416 | 301 | 186 | 71 |
| Maximum exponent $`e(s,t)`$ | 10,851 | 16,345 | 25,927 | 28,453 |

This gives $`g\le10^{28453}`$, contradicting $`g>10^{40732}`$. Thus $`K\ge8146`$, proving the first assertion of Theorem 1.

<a name="tail"></a>

# 6. When a small prime is missing

We now start afresh from (2) and (3), with no restriction on $`K`$. Write $`Q=740000`$, $`L_0=\{p\in S:p\le Q\}`$ and $`T=S\setminus L_0`$. For any positive integer $`a`$, set $`f_a(p)=\lceil a/p\rceil`$. The observation that converts a reciprocal bound into a count is

```math
Q\sum_{p\in L_0} f_a(p)\le ka\quad\Longrightarrow\quad Q<k+|T|. \qquad (12)
```

Indeed, the low primes contribute at most $`k/Q`$ to the reciprocal sum and each remaining prime contributes at most $`1/Q`$. Their sum is strictly greater than one.

## Six cases cover every missing core prime

Take $`a=10^{12}`$. For each row below, include the required primes, delete the forbidden ones and remove primes incompatible with a required prime. Work only with odd primes through $`Q`$. Partition the remaining optional primes into groups as follows.

Take the smallest unassigned prime $`p`$ as a center. Scan unassigned primes $`q=1+2jp`$ in increasing order. Add $`q`$ to the group whenever its weight fits within the remaining amount $`f_a(p)`$ after earlier additions. Repeat with the next center. A normal selection takes the center or a subset of its neighbors. Either way its weight is at most $`f_a(p)`$. The last column adds the center weights to those of the required primes.

| Required | Forbidden | Upper bound on $`\sum_{p\in L_0} f_a(p)`$ |
|:--|:--|--:|
| $`3`$ | None | 999,413,908,787 |
| $`5`$ | $`3,7`$ | 979,765,942,488 |
| $`5,7`$ | $`3,13`$ | 990,498,168,486 |
| $`7`$ | $`3,5,11`$ | 973,270,800,996 |
| $`7,11`$ | $`3,5`$ | 992,434,331,946 |
| None | $`3,5,7`$ | 998,925,428,173 |

The [six certificates](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondPrimeStars.lean) give $`Q\cdot999413908787\le739567a`$. Thus (12) forces $`|T|\ge434`$. But the open interval $`(740000,746231)`$ contains only 433 possible primes. Of its 3,115 odd integers, exactly 433 are coprime to the product of the odd integers from 3 through 863. Every prime there passes this [sieve](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondWindow.lean). Therefore $`P\ge746231`$, proving Theorem 2.

<a name="window"></a>

# 7. A short interval with only six choices

Suppose now that $`P<740189`$. Theorem 2 forces $`5,7,13`$ to divide $`n`$. Thus every member of $`T`$ lies strictly between $`740000`$ and $`740189`$ and is compatible with every core prime.

## A finite upper bound

There are 94 odd positions $`740001+2i`$, $`0\le i<94`$. Remove the 34 positions congruent to $`1`$ modulo at least one of $`5,7,13`$. Among the rest, remove multiples of any integer in the following list.

```math
3,\ 5,\ 7,\ 11,\ 13,\ 19,\ 31,\ 41,\ 67,\ 73,\ 107,\ 127,\ 223,\ 307,\ 499,\ 643,\ 659.
```

This removes 54 more positions. The [six survivors](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondPrimeWindow.lean) are

```math
740023,\quad740053,\quad740059,\quad740087,\quad740099,\quad740123.
```

![Of 94 odd integers, 6 remain, 34 are incompatible and 54 are excluded by trial division.](sieve.svg)

Only inclusion matters. Even if a survivor were composite, this would still be a valid upper bound. Distinctness and the product of the six numbers give

```math
|T|\le6,\qquad \prod_{q\in T}q\le164305037735108302080504317756955479<2^{117}. \qquad (13)
```

## The lower bound we need

To contradict (13) we will prove the premise of (12) with $`k=739991`$. It gives $`|T|>9`$. The key is to use the product bound at the same time as the reciprocal sum. In the rest of the proof all logarithms are to base two. Squarefreeness gives

```math
\log n=\sum_{p\in L_0}\log p+\sum_{q\in T}\log q<\sum_{p\in L_0}\log p+117. \qquad (14)
```

The next two sections derive three inequalities that restrict the same set $`L_0`$. One uses many congruences at once. The other two use divisibility of polynomial values. Each inequality assigns nonnegative quantities to the selected primes. We call these quantities **credits** because they will offset part of the reciprocal weights in the final sum.

[Section 10](#graph) combines the three inequalities. A reader interested first in the deduction can go directly there and return to check how each credit is justified.

<a name="crt"></a>

# 8. Combining the local congruences

Fix a nonempty finite set $`\mathcal{P}`$ of primes. Write $`\gamma=\prod_{p\in\mathcal{P}}p`$ and $`\delta=\sum_{p\in\mathcal{P}}\gamma/p`$. Choose an integer $`\ell\ge2`$ coprime to $`\gamma`$. Put $`M=\gamma^2\ell`$ and $`N=\gamma\ell`$. The Chinese remainder theorem determines $`0<c<N`$ by

```math
c\delta\equiv1\pmod \gamma,\qquad c\gamma\equiv1\pmod\ell.
```

The inverses exist because $`\delta\equiv \gamma/p\not\equiv0\pmod p`$ for $`p\in \mathcal{P}`$. In particular $`\gcd(c,N)=1`$. At each $`p\in \mathcal{P}`$, $`c(\gamma/p)\equiv1\pmod p`$, so $`\gamma c\equiv p\pmod{p^2}`$.

## Keeping only the congruences that apply

Let $`\lambda=\mathrm{lcm}_{p\in S}(p-1)`$. Some primes of $`\mathcal{P}`$ may be absent from $`S`$. Define

```math
E=\left(\prod_{p\in \mathcal{P}\cap S}p\right)^2\gcd(\ell,\lambda),\qquad \tau=M/E.
```

By (2), $`n\equiv p\pmod{p^2}`$ at every selected $`p`$ and $`n\equiv1\pmod\lambda`$. Thus $`E`$ divides both $`M`$ and $`n-\gamma c`$, giving $`\tau n/M\equiv \tau c/N`$ modulo $`1`$.

Among the twenty [systems](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Systems.lean) the largest Euclidean quotient for $`N,c`$ is $`q_{\max}=47,438,781`$. Thus $`2^{32}>4(q_{\max}+1)`$ in (9). If $`\tau<N`$, then $`\tau n/M\ge\|\tau c/N\|>1/(2^{32}\tau)`$. If $`\tau\ge N`$, then $`M/\tau^2\le1/\ell<n`$. Both cases give $`E^2<2^{32}Mn`$, or

```math
2\log E<\log n+\log M+32. \qquad (15)
```

## Weighted combinations

Each of two data sets contains ten such systems, with weights $`j=1,2,4,\ldots,512`$ summing to $`J_*=1023`$. Let $`\mathrm{bits}(m)=1+\lfloor\log m\rfloor`$ for $`m>0`$. Put $`B_*=\sum_j j(\mathrm{bits}(M_j)+32)`$. Multiplying (15) by $`j`$ and adding yields

```math
2\sum_j j\log E_j\le J_*\log n+B_*.
```

For a concrete example, in the high design the system of weight $`512`$ uses 16,513 primes. Its modulus $`M`$ has 622,177 bits. The [full table of systems](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-740000/expected.txt) records these sizes, the division counts and the largest quotients. We must now express the left side in terms of individual primes without counting the same condition twice.

<a name="layers"></a>

# 8.1. Assigning the congruence credits

A prime $`p`$ occurring in a system’s $`\mathcal{P}_j`$ contributes $`2\log p`$ to $`\log E_j`$ whenever $`p\mid n`$. The second part of $`E_j`$ is less direct. Several selected primes can make the same prime power divide $`\lambda`$, but that power is available only once.

## Counting a predecessor contribution once

For each prime power $`r^k\mid\ell_j`$, regard the $`k`$th copy of $`r`$ as contributing $`\log r`$ if $`r^k\mid\lambda`$. For example, if both $`p-1`$ and $`q-1`$ are divisible by $`8`$, they jointly guarantee three copies of $`2`$ in the least common multiple. Adding both guarantees separately would give six.

Write $`F=65536`$, $`W_*=10000`$, $`D=FJ_*W_*`$ and $`b_r=\lfloor F\log r\rfloor`$. For each $`r^k`$ the [allocation tables](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Funding.lean) provide nonnegative integers $`a_{r^k,p}`$, allowed to be nonzero only if $`r^k\mid p-1`$. They satisfy

```math
\sum_p a_{r^k,p}\le W_*\sum_{j:\ r^k\mid\ell_j} j. \qquad (16)
```

If none of the selected primes triggers the condition, its allocated sum over $`L_0`$ is zero. Otherwise the entire right side is available, even if several primes trigger it. The integer assigned to a prime $`p`$ satisfies

```math
z_p\le2W_*b_p\sum_{j:\ p\in \mathcal{P}_j}j+\sum_{r^k} b_r a_{r^k,p}.
```

Summing over $`L_0`$ gives $`\sum z_p\le FW_*\sum_j j\log E_j`$. The weighted form of (15) now yields

```math
2\sum_{p\in L_0}z_p\le K_*+D\log n,\qquad K_*=FW_*B_*. \qquad (17)
```

## Two sets of inputs

The split point is $`X=10^{65319}`$. The small design uses $`B_*=515608396`$, and the high design uses $`B_*=624888203`$. We use the first when $`n\le X`$ and the second when $`n\ge X`$. Both alternatives are covered, including equality. In particular, we have not assumed an external lower bound on $`n`$.

The [archived system checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SystemCheck.lean) verify the residues and Euclidean divisions. [Appendix B.4](#upgrade) gives the kernel proof. The [aggregation proof](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Average.lean) passes from individual systems to (17) using integer powers, so the proof does not depend on floating-point estimates.

<a name="poly"></a>

# 9. Two polynomial inequalities

The other two credits come from degree-ten integer polynomials $`F_0,F_1`$ of Grau Ribas and Sánchez Galán. Their [coefficient and rule files](https://doi.org/10.5281/zenodo.24840798) are preserved in the [integer verifier](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-740000/verify_740000.py). We give the checks that make those data sufficient. No assumption about how the polynomials were discovered is needed.

## Divisibility from a shifted polynomial

Fix $`i\in\{0,1\}`$. Write $`F_i(a+Z)=\sum_{j=0}^{10}c_jZ^j`$. If a prime $`r`$ satisfies $`r^{s(k-j)}\mid c_j`$ for every $`j<k`$, then

```math
n\equiv a\pmod{r^s}\quad\Longrightarrow\quad r^{sk}\mid F_i(n). \qquad (18)
```

Indeed $`Z=n-a`$ supplies a factor $`r^{sj}`$ in each term. For $`j<k`$ the coefficient supplies the difference. For $`j\ge k`$ the power of $`Z`$ suffices.

A rule with base $`r`$ may use $`(a,s,k)=(r,2,b)`$ if $`r\in S`$, or $`(1,e,b')`$ if $`q\in S`$ and $`r^e\mid q-1`$, with $`e\ge1`$. Both substitutions follow from (2). The corresponding contributions are $`2b\log r`$ and $`eb'\log r`$. They cannot both occur, since $`r\mid q-1`$ excludes $`r,q\in S`$. The tables use distinct prime bases within each polynomial. Their guaranteed powers therefore multiply.

## Why the polynomial values are nonzero

For $`F_0`$ use $`p=61`$, and for $`F_1`$ use $`p=127`$. In each case the only root modulo $`p`$ is $`1`$. Every coefficient of $`F_i(1+pZ)`$ is divisible by $`p^{10}`$, and the quotient polynomial has no root modulo $`p`$. An integer root would give a root of that quotient. These [two residue checks per polynomial](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondRoots.lean) require $`2(61+127)=376`$ evaluations. Thus the product in (18), accumulated over the applicable bases, is at most $`|F_i(n)|`$.

## Bounding the size

Write $`F_i(x)=\sum_j c_{ij}x^j`$. The [height checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Heights.lean) give $`\sum_j|c_{ij}|X^j<2^{H_i}`$ with $`H_0=2312805`$, $`H_1=2331733`$ and $`\lfloor\log X\rfloor=216985`$. Set $`d_*=0`$ below the split and $`d_*=10`$ above it. For $`n\ge X`$ divide by $`n^{10}`$ and use that $`n^{j-10}`$ is nonincreasing. For $`n\le X`$ use the triangle inequality directly. In either case,

```math
\log|F_i(n)|\le H_i-216985d_*+d_*\log n. \qquad (19)
```

<a name="graph"></a>

# 10. The graph forces ten large factors

Use the pool of 34,117 odd primes through $`Q`$ compatible with $`5,7,13`$, including the three primes themselves. It contains $`L_0`$. With $`D=65536\cdot1023\cdot10000`$, set $`U=10^{16}D`$ and $`h_i=D(H_i-216985d_*)`$.

The [graph checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphChecks.lean) verify the [small](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphSmallData.lean) and [high](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphHighData.lean) tables. Both give nonnegative integers $`u_p,x_p,y_p,z_p`$ at each vertex. Here $`u_p\ge D\log p`$. The values $`x_p,y_p`$ are lower bounds for the polynomial contributions of §9 in units of $`1/D`$ of a bit, and $`z_p`$ is from §8.1. Thus over $`L_0`$,

```math
\sum x_p\le h_0+d_*D\log n,\qquad \sum y_p\le h_1+d_*D\log n,
```

```math
2\sum z_p\le K_*+D\log n. \qquad (20)
```

Lower bounds on credited logarithms and upper bounds on charged logarithms are essential here. The finite checks use integer comparisons of powers of two. For instance $`p^D\le2^{u_p}`$ certifies the upper bound directly.

## What the graph certifies

Take nonnegative integer multipliers $`\alpha,\beta,\mu`$ and put

```math
\theta=\mu+d_*(\alpha+\beta),\qquad C_*=\mu K_*+\alpha h_0+\beta h_1.
```

Each edge $`e`$ joins an incompatible pair and has a nonnegative weight $`w_e`$. Each vertex has a nonnegative remainder $`s_p`$. The certificates check at each vertex

```math
2(f_U(p)+\theta u_p)\le2(\alpha x_p+\beta y_p+2\mu z_p)+s_p+\sum_{e\ni p}w_e. \qquad (21)
```

They also check $`2C_*+\sum_{\text{pool}}s_p+\sum_e w_e\le N_*`$. Summing (21) over $`L_0`$ counts each edge at most once by normality. By (20) the three weighted credits together contribute at most $`C_*+\theta D\log n`$ before doubling. Consequently

```math
2\sum_{p\in L_0}f_U(p)\le N_*+2\theta\left(D\log n-\sum_{p\in L_0}u_p\right).
```

By (14) the expression in parentheses is at most $`117D`$. All the dependence on the unknown size of $`n`$ has disappeared. We obtain

```math
2\sum_{p\in L_0}f_U(p)\le N_*+234\theta D. \qquad (22)
```

<a name="arithmetic"></a>

# 10.1. Evaluating the two bounds

Here are the integers needed to finish the proof. The first table uses the normalization of [the Lean development](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Product.lean). The multipliers act on scaled integer credits. They should not be divided by the denominator in the earlier unscaled formulation.

| Parameter | Small design, $`n\le X`$ | High design, $`n\ge X`$ |
|:--|--:|--:|
| $`d_*`$ | 0 | 10 |
| $`\alpha`$ | 176,118,353 | 117,395,258 |
| $`\beta`$ | 0 | 50,094,732 |
| $`\mu`$ | 81,577,077 | 629,993,662 |
| $`\theta`$ | 81,577,077 | 2,304,893,562 |
| $`B_*`$ | 515,608,396 | 624,888,203 |

For clarity the next table gives the exact numerators without grouping digits. Both rows have denominator $`2U=13408665600000000000000000000`$.

| Design | $`N_*`$ | $`N_*+234\theta D`$ |
|:--|--:|--:|
| Small | 13407034777034876480536220160 | 13407047574959906066415260160 |
| High | 13408129933023418621100648182 | 13408491527923511096246888182 |

Multiply the last column by $`Q`$, divide by $`2U`$ and round up. The results are $`739911`$ and $`739991`$, respectively. In either case (22) gives

```math
Q\sum_{p\in L_0}f_U(p)\le739991U.
```

Applying (12) proves $`740000<739991+|T|`$. Thus at least ten distinct prime factors must lie above $`740000`$ under the assumed cutoff. The six-element list in (13) cannot contain them.

> **Conclusion.** The assumption $`P<740189`$ is impossible. Together with §5.1 this proves Theorem 1. Section 6 already established Theorem 2 without any upper bound on $`P`$.

The inference of ten factors depends on the product estimate in (13). A single much larger prime can invalidate that estimate. This argument therefore gives no unconditional assertion that every solution has ten prime factors above $`740000`$.

<a name="comparison"></a>

# 11. What the two formal proofs establish

The archive contains [a first derivation](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Bounds.lean) and [a second derivation](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondBounds.lean). Sections 2–10 follow the second derivation. [Section 11.1](#firstcount) and [§11.2](#firstprime) present the first. The two routes share the power-sum reduction, several lemmas and numerical data. Agreement checks the deductions from those inputs. It does not provide two independent sources for the inputs.

## Two ways to exclude 8,138

The first proof bounds the sum of the smallest unused capacities at four ranks. With $`t=0,1,2,3`$ it allows $`224,189,149,69`$ omissions respectively. It sorts the large additions and tracks an integer numerator as each prime is added.

The second proof uses just the one price in (7). Its corresponding limits are $`416,301,186,71`$. The weaker estimates suffice because (11) still puts the product far below its actual size. This explains why one derivation permits 69 omissions in the last case and the other permits 71.

## Two ways to reach 740,189

For the core case the first proof establishes that the product of the prime factors above $`740000`$ exceeds $`10^{41}`$. The six possible factors in §7 have product below that threshold. The second proof puts their sharper 117-bit bound directly into the weighted inequalities and obtains the contradiction $`10\le|T|\le6`$.

| Conclusion | First (archive) | Second (archive) | This edition |
|:--|:--|:--|:--|
| $`K\ge8146`$ | Standard axioms | Standard axioms | Standard axioms |
| $`P\ge740189`$ | 24 compiled checks | 20 compiled checks | Standard axioms |
| Theorem 2 | Not included | Standard axioms | Standard axioms |

The standard axioms are propositional extensionality, classical choice and soundness of quotients. The archived proofs use Lean’s `native_decide` for the compiled checks, which rely on the compiler and runtime. The second route removes four such dependencies. The [strengthened proof](#upgrade) removes the remaining 20 from Theorem 1.

The [comparison program](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/CompareProofs.lean) checks the precise hypotheses and conclusions, including how variables are bound. An isolated import test rejects a dependency of the second proof on the first proof’s final theorems. Neither combined result depends on an unfinished proof placeholder. See [one worked row](#walkthrough) and the [archived compiled checks](#certificates).

<a name="firstcount"></a>

# 11.1. Four thresholds and an integer recurrence

Retain $`K=8138`$, $`v=1`$ and the notation of §§4–5. Write $`\rho=\sum_{p\in G\setminus S}r_p`$ and $`\Psi(a)=\sum_{p\in G}\max(0,a-r_p)`$. The allocation bound before (7) and the strict inequality (6) give

```math
\rho+996000000000\,t<3294888153685<3295000000000.
```

If $`s\ge b`$, summing $`r_p\ge a-\max(0,a-r_p)`$ over the omissions gives $`\rho\ge ba-\Psi(a)`$. The [four threshold checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Count.lean) give the following bounds. Each exceeds the remaining allowance for its row, forcing $`s<b`$. For example, when $`t=3`$ the relaxed allowance is $`307000000000`$. The last row rules out 70 omissions, leaving at most 69.

| $`t`$ | $`b`$ | Threshold $`a`$ | Lower bound on $`ba-\Psi(a)`$ |
|--:|--:|--:|--:|
| 0 | 225 | 33,511,136,579 | 3,448,839,149,974 |
| 1 | 190 | 26,591,033,361 | 2,405,133,123,298 |
| 2 | 150 | 20,794,053,029 | 1,444,283,254,780 |
| 3 | 70 | 8,607,879,666 | 314,198,293,685 |

## Keeping the numerator integral

Use $`\mathcal{M},m,A,R,z`$ from §5.1. Put $`j=z(\sum_{p\in \mathcal{M}}1/p-\sum_{p\in A}1/p)`$, an integer. Writing $`V_R=\prod_{q\in R}q`$ gives $`n=gzV_R/m^2`$. Clearing denominators in (10) gives

```math
(jg-z\Delta)V_R+m^2=zg\sum_{q\in R}V_R/q.
```

Process $`R`$ in increasing order. Removing its first prime $`q`$ replaces $`(z,j)`$ by $`(zq,jq-z)`$. While $`R`$ is nonempty, $`q\lvert jg-z\Delta\rvert\le3zg`$ by (10). For $`z<g`$, (9) gives $`g<10^7z\lvert jg-z\Delta\rvert`$, hence $`zq\le10^8z^3`$. When $`R`$ is empty, the cleared identity gives $`|jg-z\Delta|=m^2`$.

Initially $`m\le10^{6b}`$ and $`z\le10^{14b+24}`$ since at most $`b+3`$ small primes were added. Starting at $`e_0=14b+24`$, the [recurrence](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Recurrence.lean) $`e_{i+1}=3e_i+8`$ bounds $`z`$ by $`10^{e_i}`$ after $`i`$ steps. The four values of $`7+12b+e_t`$ are $`5881,10347,20955,28059`$. Since $`e_i\le e_t<40732`$, induction gives $`z<10^{40732}<g`$ at each step, justifying (9). Its final use gives $`g<10^{7+12b+e_t}`$, a contradiction.

<a name="firstprime"></a>

# 11.2. A product bound before the interval test

Set $`Q=740000`$, $`T=\{q\in S:q>Q\}`$ and $`V_T=\prod_{q\in T}q`$. Suppose first that $`5,7,13`$ all divide $`n`$. We show $`V_T>10^{41}`$ without assuming an upper bound on $`P`$.

If $`V_T\le10^{41}`$, then $`|T|\le6`$ because $`Q^7>10^{41}`$. Also $`V_T<2^{137}`$. Thus the factors in $`T`$ contribute at most $`6/Q`$ to the reciprocal sum and less than 137 to $`\log n`$. The second estimate replaces 117 in (14).

## Accounting for the extra twenty bits

The proof uses the same congruence and polynomial inequalities as §§8–10. To justify nonvanishing it [checks every residue](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/NoRoots.lean) modulo $`2000081`$ for $`F_0`$ and modulo $`2000029`$ for $`F_1`$. Neither scan finds a root. An integer root would reduce to a root in the corresponding scan.

With the parameters of §10.1, the graph estimate immediately before (22) now gives

```math
2\sum_{p\in L_0}f_U(p)\le N_*+274\theta D.
```

Multiplying the right side by $`Q/(2U)`$ and rounding up gives $`739911`$ for $`n\le X`$ and $`739994`$ for $`n\ge X`$. In both cases the [product argument](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Product.lean) yields

```math
\sum_{p\in S}\frac1p\le\frac{739994}{740000}+\frac6{740000}=1.
```

This contradicts (3) and proves the product bound.

## Returning to the interval

Now assume $`P<740189`$. [Trial division](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Interval.lean) leaves fourteen candidates in $`(740000,740189)`$. With the core present, normality leaves the six in §7. Hence $`V_T\le740188^6<10^{41}`$, contradicting the bound just proved.

If a core prime is missing, the [six cases](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Other.lean) of §6 already bound the low reciprocal sum by $`999500000000/10^{12}`$. Even allowing all fourteen candidates gives at most $`0.9995+14/740000<1`$, again contradicting (3). This proves $`P\ge740189`$ in every case.

<a name="contribution"></a>

# 11.3. What changes from earlier work

## Ruling out the last possible count

[Hughes’s seventh edition](https://mathdiscoveries.org/results/giuga) gives a set of 8,138 primes satisfying seven relaxed tests. This shows a limit of those tests. It does not produce a composite satisfying (1). For a hypothetical solution with $`K<8146`$, §4 forces $`v=1`$ and $`8135\le K<8146`$. By (4), $`K\equiv2\pmod8`$. Exactly one count remains, namely 8,138.

The [Hexagon manuscript](https://hexagonmath.org/2612.00263v1) already bounds changes to a reference set by weighted allocations and uses Euclidean division. [Grau and Sánchez Galán, §S6.2](https://arxiv.org/pdf/2612.08266v1#page=28), use continued fractions with a cubic recurrence. Their requirement of seven primes outside a particular set of 12,090 primes cannot simply be added to Hughes’s count. His example already contains [133 primes outside that set](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/priority-check/hughes-output.txt).

Here the joint inequality $`s+115t\le416`$ links omissions to the number of additions above $`10^8`$. We absorb smaller additions into the initial denominator, so the recurrence runs at most three times. This excludes the remaining count using (3). The step from 8,138 to 8,146 then follows from the residue restriction.

## A test the earlier estimates miss

[Grau and Sánchez Galán, Theorem 4](https://arxiv.org/pdf/2612.08266v1#page=3), give $`P>721282`$. Sections 8–10 combine local congruences with polynomial estimates and account for incompatible prime pairs. The [comparison data](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/priority-check/README.md#an-integer-example-separating-the-tests) illustrate how the extra restrictions matter.

A set of 13,490 primes with maximum 740,123 passes the particular earlier height inequalities tested. A [mixed congruence test](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/priority-check/high-512.json) excludes it. The set already fails (2) at $`37`$, where the cofactor is $`2`$ modulo $`37`$. Its purpose is to distinguish the tests.

For the primes in that example, the integers defined as in §8 for that mixed system satisfy $`E^2>2^{55980}\cdot 2^{32}Mn`$, whereas an actual solution requires $`E^2<2^{32}Mn`$. With the original archive, the [comparison program](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/priority-check/check.py) checks this gap and the earlier inequalities.

This comparison is outside Lean. It does not establish historical priority or exclude other uses of earlier methods.

<a name="sizes"></a>

# Appendix A. Additional size restrictions

**Lean proof.** The kernel checks both enlarged budgets, the common-factor argument and the finite comparisons. The three conclusions follow directly from the stated hypotheses in `FinalAppendixA.lean`.

| Assumption | Consequences |
|:--|:--|
| $`K=8146`$ | $`n>10^{86566}`$ and $`P>10^{4762}`$ |
| $`K\le8273`$ | $`n>10^{66501}`$ and $`P>10^{332}`$ |

In particular $`n\le10^{66501}`$ would require $`K\ge8274`$. To see why, assume $`K\le8273`$. Sections 3 and 4 still force the core and $`v=1`$. Thus (4) gives $`K\le8266`$. Retain the original $`G,g,\Delta`$ of §§4–5.

## Using the predecessors as well as the primes

Put $`H=\gcd(g,n)`$, $`V=g/H`$, $`U'=n/H`$. For squarefree $`x`$ write $`\lambda(x)=\mathrm{lcm}_{p\mid x}(p-1)`$, with the lcm of an empty family equal to one. Define $`\Lambda=\lambda(g)`$, $`D'=\Lambda/\lambda(H)`$ and $`N=g\Lambda`$. Normality of $`G`$ gives $`\gcd(g,\Lambda)=1`$. Choose $`0<c<N`$ with

```math
c\Delta\equiv1\pmod g,\qquad cg\equiv1\pmod\Lambda.
```

For $`p\mid H`$, $`U'\Delta\equiv U'g/p=Vn/p\equiv V\pmod p`$. Also $`gU'=Vn\equiv V\pmod{\lambda(H)}`$. Hence $`H\lambda(H)\mid U'-cV`$, giving $`N\mid VD'(U'-cV)`$.

The largest quotient in the Euclidean algorithm for $`N,c`$ is $`54225`$. For the ranges verified below $`V^2D'<N`$. Applying (9) with $`C=10^6`$ gives

```math
\frac{U'VD'}{N}\ge\left\|\frac{cV^2D'}{N}\right\|>\frac1{10^6V^2D'}.
```

The prime $`5`$ belongs to $`H`$, so $`\lambda(H)`$ is even. Each of the $`s`$ omitted primes $`p`$ increases the lcm by a factor at most $`(p-1)/2`$. Thus $`D'\le V/2^s`$. Writing $`W_s`$ for the product of the $`s`$ largest members of $`G`$, with $`W_0=1`$, gives

```math
n>\frac{gN4^s}{10^6W_s^6},\qquad U'>\frac{N4^s}{10^6W_s^5}. \qquad (23)
```

<a name="sizechecks"></a>

# Appendix A.1. Finite comparisons

To use (23), we need limits on $`s`$ and on the number $`t`$ of additions above $`10^8`$. Repeat the construction of §4 with the larger cutoff $`B'`$ in the table below. The greedy set $`G_{B'}`$ still contains $`G`$. Continue to count omissions only from $`G`$.

For $`b=321053`$ and $`b=B'`$, let $`w_b(p)=\max(0,\lceil Lb/p\rceil-L)`$, with $`L=10^{12}`$. Use the same allocation order as before, and let $`C_b(s)`$ be the sum of the $`s`$ smallest unused capacities among the members of $`G`$ other than $`5,7,13`$. At the larger cutoff, capacities are calculated on the enlarged set before this restriction. For the applicable ceiling $`K_0`$, put

```math
E_b=\sum_{p\in G_b} w_b(p)-(b-K_0)L.
```

Since $`1-b/10^8>0.996`$ at both cutoffs, the allocation proof yields

```math
C_b(s)+996000000000\,t<E_b. \qquad (24)
```

| $`K_0`$ | $`B'`$ | $`E_{B'}`$ | First $`s`$ with $`C_{B'}(s)\ge E_{B'}`$ |
|--:|--:|--:|--:|
| 8,146 | 334,000 | 17,065,904,161,620 | 281 |
| 8,266 | 368,000 | 204,459,800,493,080 | 904 |

For $`0\le s\le903`$, $`V^2D'\le V^3\le321053^{3s}<N`$ as required above. Write $`h=K_0-8135`$. There are at most $`s+h`$ additions, and (24) at the original cutoff gives $`t\le h`$. If $`P\le10^j`$ then

```math
U'\le10^{jt+8(s+h-t)}.
```

For each $`s`$ admitted by both tests, choose the largest feasible $`t`$. This maximizes the upper bound since $`j>8`$. The [integer verifier](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-8146/verify_refinements.py) tests $`gN4^s>10^{e+6}W_s^6`$ and $`N4^s>10^{6+jt+8(s+h-t)}W_s^5`$. It uses $`(e,j)=(86566,4762)`$ in the first row and $`(66501,332)`$ in the second. The first test proves the bound for $`n`$ by (23). The second contradicts the assumed upper bound on $`U'`$. The [recorded output](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-8146/expected_refinements.txt) covers 281 and 904 omission counts, respectively.

These comparisons restrict small values of $`K`$. They give no unconditional lower bound of $`10^{66501}`$ for $`n`$ when $`K`$ is unrestricted.

<a name="replay"></a>

# Appendix B. Reproducing the computations

The companion files form part of this computer-assisted proof. A certificate is a list of concrete integers together with checks that they satisfy the stated inequalities. The proof uses the validity of those checks. The search that found the integers need not be optimal. Readers can verify the supplied integers directly.

## A short numerical check

Download the [fixed source archive](https://github.com/dogoragaofficial/giuga-counterexample-bounds/archive/4701e7c39ff330b94535b0a96b0bc94034a51969.zip) and extract it. Open a terminal in its root folder. With Python 3.11 and assertions enabled, run

```text
python3 -B GiugaLean/check_second.py
python3 -B round-1/Giuga-8146/verify_refinements.py
python3 -B round-1/Giuga-740000/verify_740000.py
```

The first command reproduces the omission limits, the two sieves, the six star bounds, the last graph comparisons and the polynomial root checks. It takes the graph numerators as inputs. The other commands reconstruct the earlier integer calculations, including the 78,844 Euclidean divisions and the graph estimates. Their outputs are archived for the [factor count](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-8146/expected_refinements.txt) and [largest prime](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-740000/expected.txt). The older scripts use a different partition of the small primes from the formal proof.

## Replaying the archived proofs

Use the pinned Lean and mathlib 4.35.0 environment, Git, elan and Python. In a Linux shell, starting at the same archive root, run

```text
cd GiugaLean
sha256sum --strict -c SHA256SUMS
lake exe cache get
lake env python3 -B compare_proofs.py --jobs 2
```

Initial setup requires network access. Use `--jobs 1` if memory is limited. The comparison builds 79 project modules and a separate isolation test. The two proof paths use 64 and 69 modules respectively, with 55 shared. Check the [transcript](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/comparison.txt) for matching statements, the exact axiom lists and all ten auxiliary checks. The [public build](https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/runs/49867143379) passed these checks on 16 December 2026.

**Statement check.** The original formal sum is over the integers from $`1`$ to $`n-1`$, with residue $`n-1`$. The [equivalence proof](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondStatement.lean) permits the term at zero because $`n-1>0`$, and identifies the residue with $`-1`$ modulo $`n`$. As $`n>1`$, its prime set is nonempty. Existence of a prime divisor at least $`740189`$ is equivalent to the same lower bound on its maximum.

<a name="proofmap"></a>

# Appendix B.1. Finding each Lean proof

Each link opens the declaration at the revision used in this paper. Prefix the name in the last column with `Giuga.` for the first proof or `Giuga.Second.` for the second. The first six rows cover Theorem 1.

| Claim | Proof | Lean file | Declaration |
|:----------------------|:--------------|:---------------------------|:---------------------------------|
| $`K\ge8146`$ | First | [FactorCount.lean](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/FactorCount.lean#L42) | `power_sum_8146` |
| $`K\ge8146`$ | Second | [SecondCount.lean](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondCount.lean#L47) | `count` |
| $`P\ge740189`$ | First | [LargestPrime.lean](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/LargestPrime.lean#L30) | `power_sum_740189` |
| $`P\ge740189`$ | Second | [SecondPrime.lean](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondPrime.lean#L63) | `prime` |
| Both bounds | First | [Bounds.lean](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Bounds.lean#L11) | `counterexample_bounds` |
| Both bounds | Second | [SecondBounds.lean](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondBounds.lean#L17) | `counterexample_bounds` |
| Theorem 2, count | Second | [SecondBounds.lean](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondBounds.lean#L33) | `many_large_factors` |
| Theorem 2, $`P`$ | Second | [SecondBounds.lean](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondBounds.lean#L45) | `noncore_prime` |

Both rows for Theorem 2 require that at least one of $`5,7,13`$ fails to divide $`n`$. The first counts at least 434 distinct prime factors strictly above 740,000. The second uses that count to conclude $`P\ge746231`$.

## Checking one result

After the setup in [Appendix B](#replay), run the [verifier](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/verify.py) from `GiugaLean`. Use the file name without `.lean` as the target. For example, to check the second count proof alone, run

```text
lake env python3 -B verify.py --target SecondCount --jobs 2
```

For both combined theorems and the two conditional results, run

```text
lake env python3 -B verify.py --target Bounds,SecondBounds --jobs 2
```

Each invocation builds the requested modules and their dependencies. Use [the full comparison](#replay) to check agreement of the two theorem statements, compare their exact axiom lists and test whether the second proof imports the first proof’s conclusions.

<a name="walkthrough"></a>

# Appendix B.2. A graph vertex by hand

Take $`p=103`$ in the small design of §10.1. It is the fifteenth prime in the [first pool block](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Pool.lean#L16). Its [row](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphSmallData.lean#L7) has $`x_p=y_p=z_p=s_p=0`$ and lists only edge zero. We can verify (21) using this edge alone.

Read the [first edge](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphSmallData.lean#L143) from the right, following the [decoder](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Graph.lean#L55-L58). The first two groups of five hexadecimal digits, `00011` and `00067`, give $`17`$ and $`103`$. The next 24 digits, `006baf19b1cef4e129d8c8be`, give the weight $`w_e`$ below. Since $`103-1=6\cdot17`$, a normal set can use at most one endpoint.

For the reciprocal charge, $`U=10^{16}D`$ gives

```math
f_U(103)=65090609708737864077669903,\qquad 103f_U(103)-U=9.
```

To check the logarithm with short numbers, start with $`103=2^6\cdot1.609375`$. Square the mantissa and double the exponent. Round the lower endpoint down and the upper endpoint up to six decimal places. Whenever both reach $`2`$, halve both, round outwards again and increase the exponent by one. The first step gives $`2^{13}`$ times an interval from $`1.295043`$ to $`1.295044`$. After sixteen steps,

```math
1.367143\cdot2^{438206}\le103^{65536}\le1.421427\cdot2^{438206}.
```

Thus $`u_{103}=438207\cdot1023\cdot10000=4482857610000`$ suffices. With $`\theta=81577077`$, both sides of (21) agree exactly.

```math
2(f_U(103)+\theta u_{103})=130181950814316590167279806=w_e.
```

If $`103`$ occurs in $`L_0`$, its row uses all of $`w_e`$ and $`17`$ is absent. If $`17`$ occurs, the row for $`103`$ contributes nothing to the sum. If neither occurs, this edge contributes nothing. In all three cases the [summation argument](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Product.lean#L78-L103) needs only one copy of $`w_e`$.

This verifies one row. The [full checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphChecks.lean#L43-L53) test all 34,117 rows, 16,943 edges and the total budget for the small design. The high design requires a separate check. To reproduce this row, run `python -B tools/check_vertex.py` from the current paper repository.

<a name="certificates"></a>

# Appendix B.3. Checks in the archived proofs

A reader can follow the argument from each vertex inequality to (22) by hand. To verify the numerical bound one must also check every row. The [dependency report](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/comparison.txt#L285-L289) lists the compiled computations on which each theorem depends. Searching every source file for a tactic also counts uses outside these theorems.

| Finite check for the largest prime | First | Second |
|:-----------------------------------------------|----:|----:|
| [Graph edges, rows and budgets](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphChecks.lean) | 6 | 6 |
| [Layer order](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/FundingLogs.lean), [allocations and credits](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/FundingReplay.lean) | 6 | 6 |
| [Mixed congruence systems](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SystemsProof.lean) | 2 | 2 |
| [Polynomial credits at vertices](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphPoly.lean) | 2 | 2 |
| [Rule tests and pairwise coprimality](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/TableTests.lean#L191-L201) | 4 | 4 |
| [Equality of prime lists](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondGraph.lean) | 2 | 0 |
| [Absence of polynomial roots](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondRoots.lean#L131-L139) | 2 | 0 |
| **Total compiled checks** | **24** | **20** |

A zero means that the archived second proof verifies the property in Lean’s kernel. The other entries depend on [compiled evaluation](https://lean-lang.org/doc/reference/latest/Axioms/). A single check can cover thousands of rows.

## What is reused

[Hughes’s four certificates](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Prefix.lean#L108-L154) exclude the first four cases in the count argument. Lean checks the concrete inputs and the lemma that turns each successful test into a bound. Neither proof of $`K\ge8146`$ depends on compiled evaluation.

For the largest prime, the [conversion](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/generate_tables.py#L41-L50) disables triggers above 740,000 and repacks the remaining rules. It retains 24,616 and 24,614 rows, respectively. Lean checks conditions on these rows and the [polynomial inequality](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Polynomial.lean#L299-L312) that follows. The proof requires the stated properties of the data. The search that found them need not be optimal.

## Checking the transcription

In the [paper repository](https://github.com/dogoragaofficial/giuga-counterexample-bounds), run `python -B tools/check_tables.py --taylor`. It compares all 22 coefficients and 49,230 retained rules and tests 232,766 divisibilities by binomial expansion. This separate arithmetic check does not verify the logarithmic weights or graph credits. The [reproduction guide](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/main/REPRODUCING.md) also explains how to compare the bundled files with both upstream archives.

<a name="upgrade"></a>

# Appendix B.4. The strengthened Lean proof

The theorem `Giuga.Strengthened.counterexample_bounds` in [`StrengthenedBounds.lean`](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/main/GiugaLean/StrengthenedBounds.lean) proves both bounds in Theorem 1 from (1) and compositeness. It has the same statement as the archived second proof and uses only the three standard axioms listed in [§11](#comparison).

## Checking the weighted inequalities

**Polynomial rules.** For each base the kernel checks coprimality with the product of earlier bases. This gives pairwise coprimality in each table. The kernel also verifies the divisibility and logarithm bounds for each Taylor expansion.

**Predecessor layers.** Exponents decrease within each group of equal bases. A new base must be coprime to the product of all previous groups. The proof checks divisibility and the total payment for every layer.

**Graph data.** The proof matches array indices to the original edge list, checks each edge and verifies both budgets in blocks of at most 256 records. A balanced index recovers the edges at each vertex. The kernel checks their payments and the credits from polynomial rules, predecessor layers and mixed congruence systems.

## The twenty mixed congruence systems

For each system in [§8](#crt), split the list of primes in two and compute the product $`\gamma`$ and sum $`\delta`$ recursively. A singleton $`p`$ gives $`(p,1)`$. Two blocks combine by the identity

```math
(\gamma_1,\delta_1),(\gamma_2,\delta_2)\longmapsto (\gamma_1\gamma_2,\delta_1\gamma_2+\gamma_1\delta_2).
```

The test $`\gcd(\gamma,\delta)=1`$ proves pairwise coprimality. A prime dividing two entries would divide every term of $`\delta`$. Lean also checks both congruences for $`c`$ and the bit bound for $`M`$.

A reverse Euclidean step sends $`(y,r)`$ to $`(qy+r,y)`$ with $`0\le r<y`$. Put $`A=47438781`$. Starting at $`(1,0)`$, apply the last quotient $`2\le q\le A`$ separately. The continued fraction certificate groups the earlier steps into matrices. Each matrix has rows $`(a,b)`$ and $`(s,t)`$ of nonnegative integers with $`t\le b\le a\le A`$, $`t\le s\le a`$ and $`|at-bs|=1`$. By induction on $`s`$, [`matrix_sound`](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/main/GiugaLean/KernelEuclidCore.lean) proves that such a block represents valid steps with $`1\le q\le A`$. The resulting pair must equal $`(N,c)`$ exactly. This proves the quotient bound needed in (9).

In [`KernelSystemsProof.lean`](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/main/GiugaLean/KernelSystemsProof.lean), `Giuga.Systems.Kernel.checkedSmall` and `Giuga.Systems.Kernel.checkedHigh` cover ten systems each. The script `tools/check_credits.py` independently checks the arithmetic.

## Replaying this edition

Run the following commands in `GiugaLean` to build in a fresh directory.

```text
lake exe cache get
lake env python3 -B final_replay.py --jobs 2
```

`SupplementAudit.lean` and `FinalAudit.lean` compare statements and print assumptions. The combined theorem `Giuga.Final.all_bounds` also includes the conditional upper bound of [Appendix C.2](#discounts). Only that conclusion needs a compiled check.

<a name="quadratic"></a>

# Appendix C. A conditional interval count

Assume that $`n`$ is a composite solution of (1) and that

```math
146965\mid n,\qquad n<10^{235699}.
```

Then **at least 1,587 distinct prime factors** lie in $`I=[50000,2500000)`$. We also obtain $`P<n^{1/3}/1000`$ in [Appendix C.1](#bands). Lean now proves the interval count using only standard axioms. The [upper bound](#discounts) uses one compiled calculation.

## Bounding the contribution of small primes

Let $`\mathcal{D}=\{5,7,13,17,19\}`$ be the prime divisors of $`146965`$. Every prime in $`S\setminus \mathcal{D}`$ is at least $`23`$ by normality. Put $`L=10^{12}`$ and $`\kappa=19048`$. For any prime $`r`$ define

```math
w_\kappa(r)=\max(0,\lceil L/r\rceil-\kappa\lfloor\log_2 r\rfloor).
```

Thus $`L/r\le \kappa\log_2 r+w_\kappa(r)`$. The weight vanishes for $`r\ge2500000`$ since $`21\kappa\ge400000`$. On $`I`$ it is at most $`20000000-15\kappa=19714280`$.

Take the 2,619 primes from 23 to 49,999 compatible with $`\mathcal{D}`$. Join $`p<q`$ when $`p\mid q-1`$. Process the 1,518 edges in increasing order of $`p`$, then $`q`$. Assign each edge the smaller remaining weight of its endpoints and deduct that amount from both. In (5) the total original weight is $`595482482779`$ and the edge sum is $`172910081774`$. Adding $`\sum_{r\in \mathcal{D}}\lceil L/r\rceil=531235328142`$ gives $`953807729147`$.

Write $`m=|S\cap I|`$. The fixed primes have already been counted at full reciprocal weight. For the other primes we can bound the logarithmic terms by including all factors of $`n`$. Since $`10^{235699}`$ has 782,976 binary digits and $`\sum_{r\in S}\log_2 r=\log_2 n`$, (3) gives

```math
L<L\sum_{r\in S}\frac1r\le968721855995+19714280m.
```

At $`m=1586`$ the right side is $`999988704075<L`$. Hence $`m\ge1587`$. The Lean proof groups the small primes into 1,620 disjoint stars and verifies the same budget. The [earlier count of 1,584](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/GiugaSquareClasses.md) used the looser bit ceiling 785,664. To reproduce the [sharper count](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic-audit/review_quadratic.md#5-separate-strengthening-without-a-numerical-preprint-premise), run from the archive root with Python 3.11.

```text
python -B round-1/GiugaQuadratic-audit/quadratic_check.py
```

<a name="bands"></a>

# Appendix C.1. Bounding the largest prime

The two proofs under the [Appendix C](#quadratic) hypotheses share the following tests. [Appendix C.2](#discounts) gives the calculation used in Lean. For any $`p\in S`$, (2) gives $`n/p\equiv1`$ modulo both $`p`$ and $`p-1`$. Thus $`j=(n/p-1)/(p(p-1))`$ is a positive integer. For $`r\in S`$ other than $`p`$, reducing $`n=p[1+jp(p-1)]`$ modulo $`r`$ gives

```math
j\not\equiv0,\qquad j(j-4)\equiv[j(2p-1)]^2\pmod r.
```

If $`j\equiv4\pmod r`$, then $`2p\equiv1\pmod r`$. Since $`n\equiv r\pmod{r^2}`$, the identity $`4n=p[4-j+j(2p-1)^2]`$ gives $`4r\equiv p(4-j)\pmod{r^2}`$. Hence $`j\equiv4-8r\pmod{r^2}`$.

## Excluding small quotients

Suppose $`p>10^9`$ and $`j\le10^9`$. All five primes in $`\mathcal{D}`$ must pass these tests. Of the billion possible values of $`j`$, 5,049,305 survive. Allow $`L/20`$ for the exceptional term $`L/p`$. With $`\kappa=31250`$, the weight vanishes from $`1600000`$ onward. The fixed contribution is bounded by

```math
\sum_{r\in \mathcal{D}}\lceil L/r\rceil+L/20+785664\kappa=605787328142.
```

List the 61,560 compatible primes from 23 to 1,599,999 in increasing order. For each surviving $`j`$, apply (5) to a prefix restricted to passing primes and separately to an unrestricted suffix. Ignore edges crossing the cut. For each edge deduct the smaller remaining weight from both endpoints. In the prefix visit larger endpoints in increasing order, then their smaller neighbors in increasing order. In the suffix visit smaller endpoints in decreasing order, then their larger neighbors in increasing order.

The [checked scan](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/GiugaSplit.cs) tries cuts every 64 vertices. For every $`j`$ it finds a bound, including the fixed contribution, of at most $`999999999993<L`$, contradicting (3).

Thus $`j\ge10^9+1`$ for $`p>10^9`$, so $`j(p-1)\ge10^9p`$ and $`n=p+jp^2(p-1)>10^9p^3`$. For $`p\le10^9`$, Theorem 1 gives $`n\ge2^{8146}>10^{36}`$. Both cases yield $`P<n^{1/3}/1000`$.

To reproduce the [full scan](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/output.txt) from the root, use Python 3.11 on Windows with the 64-bit .NET Framework 4.x compiler. The Python check examines the closest cases. This command runs both complete sweeps.

```text
python -B round-1/GiugaQuadratic/run_checked.py
```

<a name="discounts"></a>

# Appendix C.2. The quotient sieve in Lean

We give a second way to exclude $`1\le j\le10^9`$ when $`p>10^9`$. Keep $`L=10^{12}`$ and use the weights $`w=w_{31250}`$ of [Appendix C](#quadratic). For $`r\ge1600000`$ the weight is zero. This includes the exceptional prime $`p`$, so we need no separate allowance for it.

## A budget that works for every quotient

Since $`n<10^{235699}<2^{782976}`$, the sum of the integer parts of $`\log_2 r`$ over $`r\in S`$ is at most $`782975`$. The five core weights sum to $`531234859392`$. By (3), the other primes must supply more than

```math
L-31250\cdot782975-531234859392=444297171858.
```

Partition the 61,560 candidate primes into 36,441 disjoint stars. Each star has a center $`a`$ and possibly no leaves. Every leaf $`q`$ satisfies $`a\mid q-1`$, and the sum of the leaf weights is at most $`w(a)`$. Normality forbids choosing both the center and a leaf. Thus each star costs at most $`w(a)`$. If $`a`$ fails a necessary test from [Appendix C.1](#bands), we can subtract

```math
d(a)=w(a)-\sum_{q\ \mathrm{leaf\ of}\ a}w(q).
```

The center weights sum to $`486292112175`$. Therefore the sum of the deductions must be strictly less than $`486292112175-444297171858=41994940317`$.

## An exhaustive finite test

Use the 390 largest deductions among centers below 16,000. Write $`j=b+146965t`$, with $`0\le b<146965`$ and $`0\le t<6805`$. First check nonzero residues and square discriminants at the five core primes using $`b`$. For each surviving pair in range, check the lifts modulo the prime squares using $`j`$. For any $`j`$ still possible, add $`d(a)`$ whenever the center fails a test.

The sum always exceeds $`41995410067`$, a contradiction. Early exit occurs only after this threshold is crossed. Lean’s kernel checks coverage, the star inequalities and the implication from the scan. One compiled decision in `AppendixCScanEval.lean` checks the finite search. From the repository root, an independent implementation reproduces it with

```text
python3 -B tools/check_quotients.py GiugaLean
```

<a name="references"></a>

# References and research record

## Mathematical sources

**1.** G. Giuga. *Su una presumibile proprietà caratteristica dei numeri primi.* Ist. Lombardo Rend. Sci. **83** (1950), 511–528. The original question.

**2.** D. Borwein, J. M. Borwein, P. B. Borwein and R. Girgensohn. [Giuga’s conjecture on primality](https://doi.org/10.1080/00029890.1996.12004697). *American Mathematical Monthly* **103** (1996), 40–50. Theorem 1 and §2 give the local and normal-set approach.

**3.** J. Borwein, C. Maitland and M. Skerritt. [Computation of an improved lower bound to Giuga’s primality conjecture](https://math.colgate.edu/~integers/n67/n67.pdf). *Integers* **13** (2013), A67. See §2 and Theorem 12.

**4.** T. B. Hughes. [How many prime factors could a counterexample to Giuga’s conjecture have?](https://mathdiscoveries.org/results/giuga) Edition 7, 7 December 2026, unrefereed. The reference set, earlier factor count and relaxed examples motivate §§3–5. The [adapted Lean sources](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Giuga) retain the [Apache 2.0 license](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/LICENSE).

**5.** [Size and counting bounds for Giuga–Agoh counterexamples, after Borwein, Hughes, Luca, Pomerance and Shparlinski](https://hexagonmath.org/pdf/2612.00263v1). [Hexagon 2612.00263v1](https://hexagonmath.org/2612.00263v1), AI-generated preprint submitted by Floris Alderliefste, dated 2 December 2026. See Theorem 1.1 and Lemmas 3.2 and 4.1.

**6.** J. M. Grau and R. Sánchez Galán. [Size and counting bounds for Giuga’s primality conjecture](https://arxiv.org/pdf/2612.08266v1). Preprint, arXiv:2612.08266v1, 4 December 2026. See Theorems 2–4 and §§S3.3, S6.1–S6.2 for the polynomial and continued-fraction methods.

**7.** J. M. Grau Ribas and R. Sánchez Galán. [Computational certificates, version 1.0.0](https://doi.org/10.5281/zenodo.24840798), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verifier embeds `polynomial_00.hex`, `rules_00.txt`, `size_rebalanced_01.hex` and `rules_01.txt` unchanged. The Lean project converts these data into integer tables and adds witnesses. See the [attribution record](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/SOURCES.md).

## Provenance and review

[github.com/dogoragaofficial/giuga-counterexample-bounds](https://github.com/dogoragaofficial/giuga-counterexample-bounds)

The [proof snapshot](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969) fixes the baseline for the [strengthened proof](#upgrade) at revision `4701e7c39ff330b94535b0a96b0bc94034a51969`. Mathias Lin directed the project. AI agents developed the arguments, wrote the code and text, and ran the internal checks. Independent mathematical review and priority remain open.
