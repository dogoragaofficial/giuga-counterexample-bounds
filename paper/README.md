<a name="title"></a>

# Prime factors of a possible counterexample to Giuga’s conjecture

**Math Research** · AI-assisted research manuscript · 16 December 2026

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
- [Appendix A. Additional size restrictions](#sizes)
- [Appendix A.1. Finite comparisons](#sizechecks)
- [Appendix B. Reproducing the computations](#replay)
- [Appendix B.1. Finding each Lean proof](#proofmap)
- [Appendix C. A conditional interval count](#quadratic)
- [Appendix C.1. Bounding the largest prime](#bands)
- [References and research record](#references)

</details>

## Abstract

Every prime $`n`$ passes Giuga’s power-sum test

```math
\sum_{a=1}^{n-1}a^{n-1}\equiv -1\pmod n.
```

Could a composite number pass it too? We prove two necessary conditions for such a number. It must have at least **8,146 distinct prime factors**, and its largest prime factor must be at least **740,189**. If it lacks even one of the factors $`5,7,13`$, at least 434 of its prime factors exceed 740,000 and its largest prime factor is at least **746,231**.

The factor-count argument compares a candidate with a fixed set of 8,135 primes. Omitting reference primes and introducing very large primes compete for the same limited allowance. A continued-fraction estimate then shows that the exact reciprocal sum cannot be attained with 8,138 factors. For the largest-prime bound we combine simultaneous congruences, two polynomials and a weighted graph. Below the proposed cutoff, six possible factors would have to fill at least ten places.

> **Scope.** These bounds hold at every size. Whether any composite number passes the test remains open.

## How to read this paper

[Section 1](#question) states the theorems. [Sections 2–5](#local) bound the factor count and [Sections 6–10](#tail) bound the largest prime. [Section 11](#comparison) compares the proofs and develops the alternative arguments. [Appendix B](#replay) gives the checks and a [guide to the Lean files](#proofmap). [Appendices A](#sizes) and [C](#quadratic) give separate size and interval estimates.

The [proof archive](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969) contains the finite certificates, source code and exact outputs. The [public verification run](https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/runs/49867143379) rebuilt both derivations. The count proofs use Lean’s standard axioms. The largest-prime proofs also rely on compiled computations. This manuscript has not undergone external peer review.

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

Let $`A`$ be the primes of $`S`$ below $`d`$, and $`R=S\setminus A`$. Put $`J=10^5`$ and $`m=\lfloor J(1-\sum_{p\in A}1/p)\rfloor`$. For a cutoff $`C`$ use all primes $`d\le p<C`$ compatible with $`A`$, with weight $`\lceil CJ/p\rceil-J`$. Call the right side of (5) $`B`$. Each prime of $`R`$ at or above $`C`$ contributes at most $`J`$ to $`CJ\sum_{p\in R}1/p`$. From (3),

```math
Cm<CJ\sum_{p\in R}\frac1p\le J|R|+B.
```

| $`A`$ | $`d`$ | $`C`$ | $`m`$ | Edges | $`B`$ | Minimum $`K`$ |
|:--|--:|--:|--:|--:|--:|--:|
| $`\{3\}`$ | 5 | 92,000 | 66,666 | 2,608 | 5,224,792,108 | 9,086 |
| $`\varnothing`$ | 7 | 87,000 | 100,000 | 6,356 | 7,790,291,032 | 9,098 |
| $`\{5\}`$ | 13 | 68,000 | 80,000 | 2,816 | 4,527,661,514 | 9,125 |
| $`\{5,7\}`$ | 17 | 97,000 | 65,714 | 2,910 | 5,462,399,893 | 9,121 |

The last column is $`|A|+\lfloor(Cm-B)/J\rfloor+1`$. The [four edge lists](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Giuga) and [prefix proof](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Prefix.lean) check these cases. They exhaust the alternatives to $`5,7,13\in S`$. Indeed, first decide $`3`$, then $`5`$, then $`7`$, then $`13`$. Once $`5`$ occurs, $`11`$ is forbidden. We call $`\{5,7,13\}`$ the **core**.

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

Write $`\|x\|`$ for the distance from $`x`$ to the nearest integer. Suppose $`0<a<d`$ are coprime and every quotient in the Euclidean algorithm for $`d,a`$ is at most $`H`$. For $`1\le z<d`$ and $`C>4(H+1)`$,

```math
\left\|\frac{za}{d}\right\|>\frac1{Cz}. \qquad (9)
```

**Proof.** If $`2z\ge d`$, coprimality gives distance at least $`1/d`$. Otherwise, in the ordinary continued fraction for $`a/d`$, take the first convergent $`h/b`$ with $`b>2z`$. It exists since the final denominator is $`d`$. The denominator recurrence gives $`b\le2z(H+1)`$. The convergent error is at most $`1/b^2`$, even at the exact final convergent.

For any integer $`j`$, the integer $`zh-jb`$ is nonzero since $`\gcd(h,b)=1`$ and $`0<z<b`$. The triangle inequality now gives

```math
\left|\frac{za}{d}-j\right|\ge\frac1b-\frac z{b^2}>\frac1{2b}\ge\frac1{4z(H+1)}.
```

This proves (9). In particular $`C=10^7`$ works for $`\epsilon`$.

## The role of the denominator

An omission of $`p`$ subtracts $`1/p`$ from the reference sum. An addition of $`q`$ adds $`1/q`$. Multiply the net change by the product of the primes changed so far and the result is an integer. The remaining discrepancy must therefore account for the distance in (9). If every remaining prime were enormous, their reciprocals would be too small to do so. We next quantify that observation.

<a name="completion"></a>

# 5.1. Completing the reciprocal sum

Let $`M=G\setminus S`$ and $`m=\prod_{p\in M}p`$. Initially let $`A`$ contain the additions in $`S\setminus G`$ up to $`Y`$, and let $`T`$ contain the rest. We will move one prime at a time from $`T`$ into $`A`$. At every stage put $`u=\prod_{p\in A}p`$ and $`z=mu`$. Empty products are one. Since $`v=1`$, subtracting the reciprocal sums gives

```math
\eta=\sum_{p\in M}\frac1p-\sum_{p\in A}\frac1p-\epsilon=\sum_{q\in T}\frac1q-\frac1n. \qquad (10)
```

Multiplying the first two sums by $`z`$ clears their denominators. For $`z<g`$, (9) yields $`z|\eta|\ge\|z\epsilon\|>1/(10^7z)`$.

**If primes remain**, take $`q=\min T`$. Then $`0<\eta<3/q`$, because $`q<n`$ and at most three terms remain. Thus $`q<3\cdot10^7z^2`$. Moving $`q`$ into $`A`$ changes $`z`$ to $`z'=zq`$, so $`10^4z'\le(10^4z)^3`$.

**At the last step**, $`T`$ is empty, $`\eta=-1/n`$ and $`n=gu/m`$. Therefore $`z|\eta|=m^2/g`$, giving $`g<10^7m^2z`$ if $`z<g`$. Induction on the number of remaining primes gives at every stage

```math
g\le10^7m^2(10^4z)^{3^{|T|}}. \qquad (11)
```

Indeed, the last step proves the base case and the cubic inequality proves the induction step. If $`z\ge g`$ at any stage, (11) already holds there. We never apply (9) outside its range.

## The contradiction

Initially $`|A|+t=s+3`$, because $`8138-8135=3`$. Hence $`m\le10^{6s}`$ and $`10^4z\le10^{14s+28}`$. Equation (11) bounds $`g`$ by $`10^E`$ with $`E=7+12s+(14s+28)3^t`$. Each column uses the largest $`s`$ allowed by (8).

| Number $`t`$ above $`10^8`$ | 0 | 1 | 2 | 3 |
|:--|--:|--:|--:|--:|
| Maximum omissions $`s`$ | 416 | 301 | 186 | 71 |
| Maximum exponent $`E`$ | 10,851 | 16,345 | 25,927 | 28,453 |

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

Fix a nonempty finite set $`C`$ of primes. Write $`g_C=\prod_{p\in C}p`$, $`\delta=\sum_{p\in C}g_C/p`$. Choose an integer $`\ell\ge2`$ coprime to $`g_C`$. For this section abbreviate $`g_C`$ to $`g`$. Put $`M=g^2\ell`$ and $`N=g\ell`$. The Chinese remainder theorem determines $`0<c<N`$ by

```math
c\delta\equiv1\pmod g,\qquad cg\equiv1\pmod\ell.
```

The inverses exist because $`\delta\equiv g/p\not\equiv0\pmod p`$ for $`p\in C`$. In particular $`\gcd(c,N)=1`$. At each $`p\in C`$, $`c(g/p)\equiv1\pmod p`$, so $`gc\equiv p\pmod{p^2}`$.

## Keeping only the congruences that apply

Let $`\lambda=\operatorname{lcm}_{p\in S}(p-1)`$. Some primes of $`C`$ may be absent from $`S`$. Define

```math
E=\left(\prod_{p\in C\cap S}p\right)^2\gcd(\ell,\lambda),\qquad t=M/E.
```

By (2), $`n\equiv p\pmod{p^2}`$ at every selected $`p`$ and $`n\equiv1\pmod\lambda`$. Thus $`E`$ divides both $`M`$ and $`n-gc`$, giving $`tn/M\equiv tc/N`$ modulo $`1`$.

Across the twenty [systems](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Systems.lean) used below the largest Euclidean quotient for $`N,c`$ is $`47,438,781`$. Hence $`2^{32}>4(H+1)`$ in (9). If $`t<N`$, then $`tn/M\ge\|tc/N\|>1/(2^{32}t)`$. If $`t\ge N`$, then $`M/t^2\le1/\ell<n`$. Both cases give $`E^2<2^{32}Mn`$, or

```math
2\log E<\log n+\log M+32. \qquad (15)
```

## Weighted combinations

Each of two data sets contains ten such systems, with weights $`j=1,2,4,\ldots,512`$ summing to $`R=1023`$. Let $`\operatorname{bits}(m)=1+\lfloor\log m\rfloor`$ for $`m>0`$. Put $`B_*=\sum_j j(\operatorname{bits}(M_j)+32)`$. Multiplying (15) by $`j`$ and adding yields

```math
2\sum_j j\log E_j\le R\log n+B_*.
```

For a concrete example, in the high design the system of weight $`512`$ uses 16,513 primes. Its modulus $`M`$ has 622,177 bits. The [full table of systems](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-740000/expected.txt) records these sizes, the division counts and the largest quotients. We must now express the left side in terms of individual primes without counting the same condition twice.

<a name="layers"></a>

# 8.1. Assigning the congruence credits

A prime $`p`$ occurring in a system’s $`C_j`$ contributes $`2\log p`$ to $`\log E_j`$ whenever $`p\mid n`$. The second part of $`E_j`$ is less direct. Several selected primes can make the same prime power divide $`\lambda`$, but that power is available only once.

## Counting a predecessor contribution once

For each prime power $`r^k\mid\ell_j`$, regard the $`k`$th copy of $`r`$ as contributing $`\log r`$ if $`r^k\mid\lambda`$. For example, if both $`p-1`$ and $`q-1`$ are divisible by $`8`$, they jointly guarantee three copies of $`2`$ in the least common multiple. Adding both guarantees separately would give six.

Write $`F=65536`$, $`W_*=10000`$, $`D=FRW_*`$ and $`b_r=\lfloor F\log r\rfloor`$. For each $`r^k`$ the [allocation tables](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Funding.lean) provide nonnegative integers $`a_{r^k,p}`$, allowed to be nonzero only if $`r^k\mid p-1`$. They satisfy

```math
\sum_p a_{r^k,p}\le W_*\sum_{j:\ r^k\mid\ell_j} j. \qquad (16)
```

If none of the selected primes triggers the condition, its allocated sum over $`L_0`$ is zero. Otherwise the entire right side is available, even if several primes trigger it. The integer assigned to a prime $`p`$ satisfies

```math
z_p\le2W_*b_p\sum_{j:\ p\in C_j}j+\sum_{r^k} b_r a_{r^k,p}.
```

Summing over $`L_0`$ gives $`\sum z_p\le FW_*\sum_j j\log E_j`$. The weighted form of (15) now yields

```math
2\sum_{p\in L_0}z_p\le K_*+D\log n,\qquad K_*=FW_*B_*. \qquad (17)
```

## Two sets of inputs

The split point is $`X=10^{65319}`$. The small design uses $`B_*=515608396`$, and the high design uses $`B_*=624888203`$. We use the first when $`n\le X`$ and the second when $`n\ge X`$. Both alternatives are covered, including equality. In particular, we have not assumed an external lower bound on $`n`$.

The [system checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SystemCheck.lean) verify the residues and Euclidean divisions. The [aggregation proof](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Average.lean) passes from individual systems to (17) using integer powers, so the proof does not depend on floating-point estimates.

<a name="poly"></a>

# 9. Two polynomial inequalities

The other two credits come from degree-ten integer polynomials $`F_0,F_1`$ of Grau Ribas and Sánchez Galán. Their [coefficient and rule files](https://doi.org/10.5281/zenodo.24840798) are preserved in the [integer verifier](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-740000/verify_740000.py). We give the checks that make those data sufficient. No assumption about how the polynomials were discovered is needed.

## Divisibility from a shifted polynomial

Write $`F(a+Z)=\sum_{j=0}^{10}c_jZ^j`$. If a prime $`r`$ satisfies $`r^{s(k-j)}\mid c_j`$ for every $`j<k`$, then

```math
n\equiv a\pmod{r^s}\quad\Longrightarrow\quad r^{sk}\mid F(n). \qquad (18)
```

Indeed $`Z=n-a`$ supplies a factor $`r^{sj}`$ in each term. For $`j<k`$ the coefficient supplies the difference. For $`j\ge k`$ the power of $`Z`$ suffices.

A rule with base $`r`$ may use $`(a,s,k)=(r,2,b)`$ if $`r\in S`$, or $`(1,e,t)`$ if $`q\in S`$ and $`r^e\mid q-1`$, with $`e\ge1`$. Both substitutions follow from (2). The corresponding contributions are $`2b\log r`$ and $`et\log r`$. They cannot both occur, since $`r\mid q-1`$ excludes $`r,q\in S`$. The tables use distinct prime bases within each polynomial. Their guaranteed powers therefore multiply.

## Why the polynomial values are nonzero

For $`F_0`$ use $`p=61`$, and for $`F_1`$ use $`p=127`$. In each case the only root modulo $`p`$ is $`1`$. Every coefficient of $`F_i(1+pY)`$ is divisible by $`p^{10}`$, and the quotient polynomial has no root modulo $`p`$. An integer root would give a root of that quotient. These [two residue checks per polynomial](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondRoots.lean) require $`2(61+127)=376`$ evaluations. Thus the product in (18), accumulated over the applicable bases, is at most $`|F_i(n)|`$.

## Bounding the size

Write $`F_i(x)=\sum_j c_{ij}x^j`$. The [height checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Heights.lean) give $`\sum_j|c_{ij}|X^j<2^{H_i}`$ with $`H_0=2312805`$, $`H_1=2331733`$ and $`\lfloor\log X\rfloor=216985`$. Set $`d=0`$ below the split and $`d=10`$ above it. For $`n\ge X`$ divide by $`n^{10}`$ and use that $`n^{j-10}`$ is nonincreasing. For $`n\le X`$ use the triangle inequality directly. In either case,

```math
\log|F_i(n)|\le H_i-216985d+d\log n. \qquad (19)
```

<a name="graph"></a>

# 10. The graph forces ten large factors

Use the pool of 34,117 odd primes through $`Q`$ compatible with $`5,7,13`$, including the three primes themselves. It contains $`L_0`$. With $`D=65536\cdot1023\cdot10000`$, set $`U=10^{16}D`$ and $`h_i=D(H_i-216985d)`$.

The [graph checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphChecks.lean) verify the [small](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphSmallData.lean) and [high](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphHighData.lean) tables. Both give nonnegative integers $`u_p,x_p,y_p,z_p`$ at each vertex. Here $`u_p\ge D\log p`$. The values $`x_p,y_p`$ are lower bounds for the polynomial contributions of §9 in units of $`1/D`$ of a bit, and $`z_p`$ is from §8.1. Thus over $`L_0`$,

```math
\sum x_p\le h_0+dD\log n,\qquad \sum y_p\le h_1+dD\log n,
```

```math
2\sum z_p\le K_*+D\log n. \qquad (20)
```

Lower bounds on credited logarithms and upper bounds on charged logarithms are essential here. The finite checks use integer comparisons of powers of two. For instance $`p^D\le2^{u_p}`$ certifies the upper bound directly.

## What the graph certifies

Take nonnegative integer multipliers $`\alpha,\beta,\mu`$ and put

```math
c=\mu+d(\alpha+\beta),\qquad C_*=\mu K_*+\alpha h_0+\beta h_1.
```

Each edge $`e`$ joins an incompatible pair and has a nonnegative weight $`w_e`$. Each vertex has a nonnegative remainder $`s_p`$. The certificates check at each vertex

```math
2(f_U(p)+cu_p)\le2(\alpha x_p+\beta y_p+2\mu z_p)+s_p+\sum_{e\ni p}w_e. \qquad (21)
```

They also check $`2C_*+\sum_{\text{pool}}s_p+\sum_e w_e\le N_*`$. Summing (21) over $`L_0`$ counts each edge at most once by normality. By (20) the three weighted credits together contribute at most $`C_*+cD\log n`$ before doubling. Consequently

```math
2\sum_{p\in L_0}f_U(p)\le N_*+2c\left(D\log n-\sum_{p\in L_0}u_p\right).
```

By (14) the expression in parentheses is at most $`117D`$. All the dependence on the unknown size of $`n`$ has disappeared. We obtain

```math
2\sum_{p\in L_0}f_U(p)\le N_*+234cD. \qquad (22)
```

<a name="arithmetic"></a>

# 10.1. Evaluating the two bounds

Here are the integers needed to finish the proof. The first table uses the normalization of [the Lean development](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Product.lean). The multipliers act on scaled integer credits. They should not be divided by the denominator in the earlier unscaled formulation.

| Parameter | Small design, $`n\le X`$ | High design, $`n\ge X`$ |
|:--|--:|--:|
| $`d`$ | 0 | 10 |
| $`\alpha`$ | 176,118,353 | 117,395,258 |
| $`\beta`$ | 0 | 50,094,732 |
| $`\mu`$ | 81,577,077 | 629,993,662 |
| $`c`$ | 81,577,077 | 2,304,893,562 |
| $`B_*`$ | 515,608,396 | 624,888,203 |

For clarity the next table gives the exact numerators without grouping digits. Both rows have denominator $`2U=13408665600000000000000000000`$.

| Design | $`N_*`$ | $`N_*+234cD`$ |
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

| Conclusion | First proof | Second proof |
|:--|:--|:--|
| $`K\ge8146`$ | Standard axioms | Standard axioms |
| $`P\ge740189`$ | 24 compiled checks | 20 compiled checks |
| Theorem 2 | Not part of this proof | Standard axioms |

The three standard axioms are propositional extensionality, classical choice and soundness of quotients. The additional checks use Lean’s `native_decide` and rely on the compiler and runtime. The second route replaces two comparisons of prime lists and two scans for polynomial roots. The remaining twenty checks concern graphs, credit allocations, mixed systems and polynomial rules.

The [comparison program](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/CompareProofs.lean) checks the precise hypotheses and conclusions, including how variables are bound. An isolated import test rejects a dependency of the second proof on the first proof’s final theorems. Neither combined result depends on an unfinished proof placeholder. These checks do not certify every sentence in this manuscript.

<a name="firstcount"></a>

# 11.1. Four thresholds and an integer recurrence

Retain $`K=8138`$, $`v=1`$ and the notation of §§4–5. Write $`R=\sum_{p\in G\setminus S}r_p`$ and $`H(a)=\sum_{p\in G}\max(0,a-r_p)`$. The allocation bound before (7) and the strict inequality (6) give

```math
R+996000000000\,t<3294888153685<3295000000000.
```

If $`s\ge b`$, summing $`r_p\ge a-\max(0,a-r_p)`$ over the omissions gives $`R\ge ba-H(a)`$. The [four threshold checks](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Count.lean) give the following bounds. Each exceeds the remaining allowance for its row, forcing $`s<b`$. For example, when $`t=3`$ the relaxed allowance is $`307000000000`$. The last row rules out 70 omissions, leaving at most 69.

| $`t`$ | $`b`$ | Threshold $`a`$ | Lower bound on $`ba-H(a)`$ |
|--:|--:|--:|--:|
| 0 | 225 | 33,511,136,579 | 3,448,839,149,974 |
| 1 | 190 | 26,591,033,361 | 2,405,133,123,298 |
| 2 | 150 | 20,794,053,029 | 1,444,283,254,780 |
| 3 | 70 | 8,607,879,666 | 314,198,293,685 |

## Keeping the numerator integral

Use $`M,m,A,T,z`$ from §5.1. Put $`j=z(\sum_{p\in M}1/p-\sum_{p\in A}1/p)`$, an integer. Writing $`V=\prod_{q\in T}q`$ gives $`n=gzV/m^2`$. Clearing denominators in (10) gives

```math
(jg-z\Delta)V+m^2=zg\sum_{q\in T}V/q.
```

Process $`T`$ in increasing order. Removing its first prime $`q`$ replaces $`(z,j)`$ by $`(zq,jq-z)`$. While $`T`$ is nonempty, $`q\lvert jg-z\Delta\rvert\le3zg`$ by (10). For $`z<g`$, (9) gives $`g<10^7z\lvert jg-z\Delta\rvert`$, hence $`zq\le10^8z^3`$. When $`T`$ is empty, the cleared identity gives $`|jg-z\Delta|=m^2`$.

Initially $`m\le10^{6b}`$ and $`z\le10^{14b+24}`$ since at most $`b+3`$ small primes were added. Starting at $`e_0=14b+24`$, the [recurrence](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Recurrence.lean) $`e_{i+1}=3e_i+8`$ bounds $`z`$ by $`10^{e_i}`$ after $`i`$ steps. The four values of $`7+12b+e_t`$ are $`5881,10347,20955,28059`$. Since $`e_i\le e_t<40732`$, induction gives $`z<10^{40732}<g`$ at each step, justifying (9). Its final use gives $`g<10^{7+12b+e_t}`$, a contradiction.

<a name="firstprime"></a>

# 11.2. A product bound before the interval test

Set $`Q=740000`$, $`T=\{q\in S:q>Q\}`$ and $`V=\prod_{q\in T}q`$. Suppose first that $`5,7,13`$ all divide $`n`$. We show $`V>10^{41}`$ without assuming an upper bound on $`P`$.

If $`V\le10^{41}`$, then $`|T|\le6`$ because $`Q^7>10^{41}`$. Also $`V<2^{137}`$. Thus the factors in $`T`$ contribute at most $`6/Q`$ to the reciprocal sum and less than 137 to $`\log n`$. The second estimate replaces 117 in (14).

## Accounting for the extra twenty bits

The proof uses the same congruence and polynomial inequalities as §§8–10. To justify nonvanishing it [checks every residue](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/NoRoots.lean) modulo $`2000081`$ for $`F_0`$ and modulo $`2000029`$ for $`F_1`$. Neither scan finds a root. An integer root would reduce to a root in the corresponding scan.

With the parameters of §10.1, the graph estimate immediately before (22) now gives

```math
2\sum_{p\in L_0}f_U(p)\le N_*+274cD.
```

Multiplying the right side by $`Q/(2U)`$ and rounding up gives $`739911`$ for $`n\le X`$ and $`739994`$ for $`n\ge X`$. In both cases the [product argument](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Product.lean) yields

```math
\sum_{p\in S}\frac1p\le\frac{739994}{740000}+\frac6{740000}=1.
```

This contradicts (3) and proves the product bound.

## Returning to the interval

Now assume $`P<740189`$. [Trial division](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Interval.lean) leaves fourteen candidates in $`(740000,740189)`$. With the core present, normality leaves the six in §7. Hence $`V\le740188^6<10^{41}`$, contradicting the bound just proved.

If a core prime is missing, the [six cases](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Other.lean) of §6 already bound the low reciprocal sum by $`999500000000/10^{12}`$. Even allowing all fourteen candidates gives at most $`0.9995+14/740000<1`$, again contradicting (3). This proves $`P\ge740189`$ in every case.

<a name="sizes"></a>

# Appendix A. Additional size restrictions

This appendix reports separate integer calculations. **These refinements are outside the two combined Lean theorems.** They illustrate why attaining the smallest remaining factor count would require exceptionally large primes.

| Assumption | Consequences |
|:--|:--|
| $`K=8146`$ | $`n>10^{86566}`$ and $`P>10^{4762}`$ |
| $`K\le8273`$ | $`n>10^{66501}`$ and $`P>10^{332}`$ |

In particular $`n\le10^{66501}`$ would require $`K\ge8274`$. To see why, assume $`K\le8273`$. Sections 3 and 4 still force the core and $`v=1`$. Thus (4) gives $`K\le8266`$. Retain the original $`G,g,\Delta`$ of §§4–5.

## Using the predecessors as well as the primes

Put $`H=\gcd(g,n)`$, $`V=g/H`$, $`U'=n/H`$. For squarefree $`x`$ write $`\lambda(x)=\operatorname{lcm}_{p\mid x}(p-1)`$, with the lcm of an empty family equal to one. Define $`\Lambda=\lambda(g)`$, $`D'=\Lambda/\lambda(H)`$ and $`N=g\Lambda`$. Normality of $`G`$ gives $`\gcd(g,\Lambda)=1`$. Choose $`0<c<N`$ with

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

## A complete formal replay

Use the pinned Lean and mathlib 4.35.0 environment, Git, elan and Python. In a Linux shell, starting at the same archive root, run

```text
cd GiugaLean
sha256sum --strict -c SHA256SUMS
lake exe cache get
lake env python3 -B compare_proofs.py --jobs 2
```

The first setup needs network access. The comparison builds 79 project modules and a separate isolation test. The two proof paths use 64 and 69 modules respectively, with 55 shared. Check the [transcript](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/comparison.txt) for matching statements, the exact axiom lists and all ten auxiliary checks. The [public build](https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/runs/49867143379) passed these checks on 16 December 2026.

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

<a name="quadratic"></a>

# Appendix C. A conditional interval count

Assume that $`n`$ is a composite solution of (1) and that

```math
146965\mid n,\qquad n<10^{235699}.
```

Then **at least 1,587 distinct prime factors** lie in $`I=[50000,2500000)`$. We also obtain $`P<n^{1/3}/1000`$ in [Appendix C.1](#bands). These supplementary calculations are outside the two Lean proofs.

## Bounding the contribution of small primes

Let $`D=\{5,7,13,17,19\}`$ be the prime divisors of $`146965`$. Every prime in $`S\setminus D`$ is at least $`23`$ by normality. Put $`B=10^{12}`$ and $`c=19048`$. For any prime $`r`$ define

```math
w_c(r)=\max(0,\lceil B/r\rceil-c\lfloor\log_2 r\rfloor).
```

Thus $`B/r\le c\log_2 r+w_c(r)`$. The weight vanishes for $`r\ge2500000`$ since $`21c\ge400000`$. On $`I`$ it is at most $`20000000-15c=19714280`$.

Take the 2,619 primes from 23 to 49,999 compatible with $`D`$. Join $`p<q`$ when $`p\mid q-1`$. Process the 1,518 edges in increasing order of $`p`$, then $`q`$. Assign each edge the smaller remaining weight of its endpoints and deduct that amount from both. In (5) the total original weight is $`595482482779`$ and the edge sum is $`172910081774`$. Adding $`\sum_{r\in D}\lceil B/r\rceil=531235328142`$ gives $`953807729147`$.

Write $`m=|S\cap I|`$. The fixed primes have already been counted at full reciprocal weight. For the other primes we can bound the logarithmic terms by including all factors of $`n`$. Since $`10^{235699}`$ has 782,976 binary digits and $`\sum_{r\in S}\log_2 r=\log_2 n`$, (3) gives

```math
B<B\sum_{r\in S}\frac1r\le968721855995+19714280m.
```

At $`m=1586`$ the right side is $`999988704075<B`$. Hence $`m\ge1587`$. The [earlier count of 1,584](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/GiugaSquareClasses.md) used the looser bit ceiling 785,664. To reproduce the [sharper count](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic-audit/review_quadratic.md#5-separate-strengthening-without-a-numerical-preprint-premise), run from the archive root with Python 3.11.

```text
python -B round-1/GiugaQuadratic-audit/quadratic_check.py
```

<a name="bands"></a>

# Appendix C.1. Bounding the largest prime

Retain all assumptions and notation of [Appendix C](#quadratic). For $`s\in S`$, (2) gives $`n/s\equiv1`$ modulo both $`s`$ and $`s-1`$. Thus $`t=(n/s-1)/(s(s-1))`$ is a positive integer. For $`r\in S`$ other than $`s`$, reducing $`n=s[1+ts(s-1)]`$ modulo $`r`$ gives

```math
t\not\equiv0,\qquad t(t-4)\equiv[t(2s-1)]^2\pmod r.
```

If $`t\equiv4\pmod r`$, then $`2s\equiv1\pmod r`$. Since $`n\equiv r\pmod{r^2}`$, the identity $`4n=s[4-t+t(2s-1)^2]`$ gives $`4r\equiv s(4-t)\pmod{r^2}`$. Hence $`t\equiv4-8r\pmod{r^2}`$.

## Excluding small quotients

Suppose $`s>10^9`$ and $`t\le10^9`$. All five primes in $`D`$ must pass these tests. Of the billion possible values of $`t`$, 5,049,305 survive. Allow $`B/20`$ for the exceptional term $`B/s`$. With $`c=31250`$, the weight vanishes from $`1600000`$ onward. The fixed contribution is bounded by

```math
\sum_{r\in D}\lceil B/r\rceil+B/20+785664c=605787328142.
```

List the 61,560 compatible primes from 23 to 1,599,999 in increasing order. For each surviving $`t`$, apply (5) to a prefix restricted to passing primes and separately to an unrestricted suffix. Ignore edges crossing the cut. For each edge deduct the smaller remaining weight from both endpoints. In the prefix visit larger endpoints in increasing order, then their smaller neighbors in increasing order. In the suffix visit smaller endpoints in decreasing order, then their larger neighbors in increasing order.

The [checked scan](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/GiugaSplit.cs) tries cuts every 64 vertices. For every $`t`$ it finds a bound, including the fixed contribution, of at most $`999999999993<B`$, contradicting (3).

Thus $`t\ge10^9+1`$ for $`s>10^9`$, so $`t(s-1)\ge10^9s`$ and $`n=s+ts^2(s-1)>10^9s^3`$. For $`s\le10^9`$, Theorem 1 gives $`n\ge2^{8146}>10^{36}`$. Both cases yield $`P<n^{1/3}/1000`$.

To reproduce the [full scan](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/output.txt) from the root, use Python 3.11 on Windows with the 64-bit .NET Framework 4.x compiler. The Python check examines the closest cases. This command runs both complete sweeps.

```text
python -B round-1/GiugaQuadratic/run_checked.py
```

<a name="references"></a>

# References and research record

## Mathematical sources

**1.** G. Giuga. *Su una presumibile proprietà caratteristica dei numeri primi.* Ist. Lombardo Rend. Sci. **83** (1950), 511–528. The original question.

**2.** D. Borwein, J. M. Borwein, P. B. Borwein and R. Girgensohn. [Giuga’s conjecture on primality](https://doi.org/10.1080/00029890.1996.12004697). *American Mathematical Monthly* **103** (1996), 40–50. Theorem 1 and §2 give the local and normal-set approach.

**3.** J. Borwein, C. Maitland and M. Skerritt. [Computation of an improved lower bound to Giuga’s primality conjecture](https://math.colgate.edu/~integers/n67/n67.pdf). *Integers* **13** (2013), A67. See §2 and Theorem 12.

**4.** T. B. Hughes. [How many prime factors could a counterexample to Giuga’s conjecture have?](https://mathdiscoveries.org/results/giuga) Edition 7, 7 December 2026, unrefereed. The reference set, earlier factor count and relaxed examples motivate §§3–5. The [adapted Lean sources](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Giuga) retain the [Apache 2.0 license](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/LICENSE).

**5.** Hexagon. [Size and counting bounds for Giuga–Agoh counterexamples, after Borwein, Hughes, Luca, Pomerance and Shparlinski](https://hexagonmath.org/pdf/2612.00263v1). Manuscript 2612.00263v1, 2 December 2026. See Lemmas 3.2 and 4.1 on reference sets and Euclidean reconstruction.

**6.** J. M. Grau and R. Sánchez Galán. [Size and counting bounds for Giuga’s primality conjecture](https://arxiv.org/pdf/2612.08266v1). Preprint, arXiv:2612.08266v1, 4 December 2026. See Theorems 2–4 and §§S3.3, S6.1–S6.2 for the polynomial and continued-fraction methods.

**7.** J. M. Grau Ribas and R. Sánchez Galán. [Computational certificates, version 1.0.0](https://doi.org/10.5281/zenodo.24840798), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verifier embeds `polynomial_00.hex`, `rules_00.txt`, `size_rebalanced_01.hex` and `rules_01.txt` unchanged. The Lean project converts these data into integer tables and adds witnesses. See the [attribution record](https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/SOURCES.md).

## Provenance and review

[github.com/dogoragaofficial/giuga-counterexample-bounds](https://github.com/dogoragaofficial/giuga-counterexample-bounds)

The [repository snapshot](https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969) fixes the code and data used here at revision `4701e7c39ff330b94535b0a96b0bc94034a51969`. AI agents developed the arguments, wrote the programs and manuscript, and performed internal checks. The formal derivations share inputs. External mathematical review and assessment of originality remain open. No endorsement by the cited authors is implied.
