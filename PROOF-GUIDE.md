# Where the proposed bounds enter

[Report](round-1/Giuga-report.pdf) · [Full factor-count proof](round-1/Giuga-8146/Proof.md) · [Full product proof](round-1/Giuga-740000/PROOF.md) · [Verification commands](REPRODUCING.md)

This guide links the mathematical implications to the exact calculations. The detailed proofs and internal reviews are preserved in [round-1](round-1/README.md).

The original formal proof is [Bounds.lean](GiugaLean/Bounds.lean). The [Lean guide](GiugaLean/README.md#guide-to-the-formal-arguments) maps its intermediate steps to the calculations below.

The second proof is [SecondBounds.lean](GiugaLean/SecondBounds.lean). It gives the same two unconditional bounds. For the alternative steps, see [the single omission inequality](GiugaLean/COUNT.md) and [the six-versus-ten contradiction](GiugaLean/PRIME.md). The [comparison guide](GiugaLean/SECOND-PROOF.md) identifies which lemmas, data and compiled checks the two arguments share.

## The combined result

Start with [FinalResults.lean](GiugaLean/FinalResults.lean). The declaration `Giuga.Final.all_bounds` defines $K$ and $P$ using the actual finite set of prime divisors. The count comes from the second proof. The largest-prime estimate uses the [strengthened derivation](GiugaLean/StrengthenedBounds.lean). Each additional statement is conditional only on the restrictions printed in the paper.

- [Appendix A](GiugaLean/APPENDIX-A.md) follows the omissions, enlarged allocations and common-factor argument through the size bounds.
- [Appendix C](GiugaLean/APPENDIX-C.md) treats the interval count and cubic inequality separately. Only the latter needs a compiled quotient search.
- [The dependency report](GiugaLean/final-audit.txt) records what each theorem relies on. The [full replay](REPRODUCING.md#lean-verification) rebuilds the proofs and compares these dependencies.

## Checking the mixed systems

The [strengthened theorem](GiugaLean/StrengthenedBounds.lean) proves both unconditional bounds directly from the power-sum test. Its proof of $P\ge740189$ uses ten [rows](GiugaLean/Systems.lean) on each side of the split at $10^{65319}$. For each row, Lean constructs the original [`Average.Checked`](GiugaLean/Average.lean) certificate in three steps.

1. [Products and reciprocal sums](GiugaLean/KernelBlackCore.lean). A block with entries $p$ has product $g$ and numerator $d=\sum_p g/p$. Two blocks combine to $(g_1g_2,d_1g_2+g_1d_2)$. Positivity of the product proves every entry is positive. If a prime divided two entries it would divide the product and every summand, contradicting $\gcd(g,d)=1$.
2. [Modular arithmetic](GiugaLean/KernelSystemChecks.lean). Using those exact integers, the kernel checks both residues for $c$, the separation of the moduli, positivity of $\ell$, the size bound for $g^2\ell$ and $c\le g\ell$.
3. [Continued fractions](GiugaLean/KernelEuclidCore.lean). Each reverse Euclidean step sends $(y,r)$ to $(qy+r,y)$. Small matrices encode blocks of these steps. The proof derives a bound on every quotient from the entries and determinant of each matrix. [Multiplying the blocks](GiugaLean/KernelEuclid.lean) must recover precisely $(g\ell,c)$ from the terminal quotient. This gives the distance inequality without trusting a generator.

[KernelSystemsProof](GiugaLean/KernelSystemsProof.lean) assembles the rows into `Giuga.Systems.Kernel.checkedSmall` and `Giuga.Systems.Kernel.checkedHigh`. [StrengthenedGraph](GiugaLean/StrengthenedGraph.lean) uses them for the funding argument and the positivity required by its logarithm estimates. [SystemRegression](GiugaLean/SystemRegression.lean) works through $30/11=[2,1,2,1,2]$ and checks that altered certificates fail.

For the two main results alone, inspect `Giuga.Strengthened.counterexample_bounds` in the [supplement report](GiugaLean/supplement-audit.txt). The archived proofs have separate assumption lists. The compiled scan in [Appendix C](GiugaLean/APPENDIX-C.md) enters only the additional conditional cubic estimate.

## 1. Reduce the power sum

Let $n>1$ be a composite solution and let $S$ be its set of prime divisors. For each $p\in S$, the sum through $n$ has the same residue modulo $p$ as the sum through $n-1$. Split it into $n/p$ complete blocks modulo $p$. Each block sums to zero unless $p-1$ divides $n-1$, in which case it sums to $-1$. Thus a solution needs

$$
p(p-1)\mid (n/p-1) \quad\text{for all }p\in S.
$$

These conditions force squarefreeness and suffice by the Chinese remainder theorem. The integer $n$ must be odd, and no two distinct members $p,q$ of $S$ can satisfy $p\mid q-1$. Also

$$
v=\sum_{p\in S}\frac1p-\frac1n
$$

is a positive integer. Its numerator over $n$ is positive and divisible by each prime in $S$. Writing $K=|S|$, quadratic reciprocity and an expansion modulo eight give $v\equiv K-1\pmod 8$. See [§1](round-1/Giuga-8146/Proof.md) and [Grau and Sánchez Galán, Proposition S1](https://arxiv.org/pdf/2612.08266v1#page=13).

## 2. Why exactly 8,138 factors matter

Assume $K\le8145$. The weighted calculation in [§2](round-1/Giuga-8146/Proof.md) uses the incompatibilities above. It gives $K\ge8135$ and $v=1$. The congruence now leaves exactly one value, $K=8138$.

Let $G$ be the greedy compatible set starting at 5 through $T=321053$. It has 8,135 members. Write $s=|G\setminus S|$ and let $t$ count the primes of $S$ above $10^8$. At this count there are $s+3$ additions to $G$.

For a prime at most $T$, use weight $T/p-1$ rounded upwards to a multiple of $10^{-12}$. The algorithm allocates the weight of each eligible prime outside $G$ to incompatible primes of $G$. Selecting the outside prime forces its paying primes out. Let $a(p)$ denote the unused weight at $p$ after this allocation, in the same unscaled units. An omitted reference prime therefore costs at least $a(p)$. Each prime above $10^8$ costs more than $0.996$ in the reciprocal inequality. Together these give

$$
\sum_{p\in G\setminus S}a(p)+0.996t<3.295.
$$

In particular $t\le3$. The [integer calculation](round-1/Giuga-8146/verify_8146.py) sums the smallest available costs to bound $s$. These are the four rows in its [transcript](round-1/Giuga-8146/expected.txt).

| Factors above $10^8$ | Maximum omissions | Upper bound on the reference product $g$ forced by this case |
| ---: | ---: | ---: |
| 0 | 224 | $g<10^{5881}$ |
| 1 | 189 | $g<10^{10347}$ |
| 2 | 149 | $g<10^{20955}$ |
| 3 | 69 | $g<10^{28059}$ |

## 3. Why all four rows contradict the same integer

Put $g=\prod_{p\in G}p$ and $\epsilon=\sum_{p\in G}1/p-1$. Let $V$ be the product of the omitted primes. Let $U_0$ be the product of all added primes up to $10^8$, and successively multiply in the remaining primes $q_1<\cdots<q_t$ to form $U_i$. Write $Z_i=VU_i$. Grouping the smaller additions at the start means that only $t$ steps remain.

The reciprocal identity gives

$$
\eta_i=\sum_{r\mid V}\frac1r-\sum_{r\mid U_i}\frac1r-\epsilon
=\sum_{j>i}\frac1{q_j}-\frac1n,
$$

where the divisor sums are over primes. For $Z_i<g$, the continued-fraction calculation in [§3](round-1/Giuga-8146/Proof.md) yields

$$
Z_i|\eta_i|\ge\lVert Z_i\epsilon\rVert>\frac1{10^7 Z_i}.
$$

Here $\lVert x\rVert$ is the distance to the nearest integer. While $i<t$, we have $0<\eta_i<3/q_{i+1}$, so $Z_{i+1}<10^8 Z_i^3$. For $b$ equal to one more than the maximum omissions in the table, $V<10^{6b}$ and $Z_0<10^{14b+24}$. The exponents therefore start at $z_0=14b+24$ and satisfy $z_{i+1}=3z_i+8$.

At the last step $\eta_t=-1/n$ and $n=gU_t/V$, giving $g<10^7 V^2 Z_t$. These are the upper bounds in the last column. Each intermediate exponent is below 40,732, so the distance estimate is applicable throughout. Direct integer multiplication gives **$g>10^{40732}$**, contradicting all four rows. This is the proposed exclusion of $K=8138$ and hence the route to $K\ge8146$.

The [separate reconstruction](round-1/Giuga-8146-audit/Audit.md) checks the finite inputs and the size refinements. At $K=8146$ the method allows up to eleven large factors. The same recurrence does not exclude that case.

## 4. Why the largest-prime statement ends at 740,189

Let $B_y$ be the product of all prime factors above $y$. The [product argument](round-1/Giuga-740000/PROOF.md) uses three groups of ten congruence systems across two cutoffs. The 740,000 cutoff uses two of these groups (`small` and `high`), two degree-ten polynomials and a bound on the reciprocal sum. It covers both sides of $n=10^{65319}$. Assuming $B_{740000}\le10^{41}$ forces the entire reciprocal sum below one, contradicting $v\ge1$.

The [audit’s last section](round-1/Giuga-740000-audit/review740.md#additional-consequences-checked-separately) supplies the remaining step. Only fourteen primes lie strictly between 740,000 and 740,189. If all prime factors were below 740,189, these would be the only possible factors above 740,000. For all but one possible choice of factors through 13, even adding all fourteen reciprocals leaves the sum below one. For the remaining choice $\{5,7,13\}$, only six are compatible.

$$
740023,\ 740053,\ 740059,\ 740087,\ 740099,\ 740123.
$$

Their product is below $10^{41}$, contradicting the product bound. This gives the proposed $P\ge740189$. No part of this argument assumes the conditional bound for exactly 8,146 factors.

## 5. What the comparison establishes

The [comparison example](priority-check/README.md) contains 13,490 primes and has largest member 740,123. It passes the selected earlier inequalities but fails a mixed congruence inequality used here. It also fails the original cofactor condition at 37. The example separates specific tests. It cannot establish historical priority or settle the conjecture.
