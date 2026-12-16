# Large prime factors in a hypothetical counterexample to Giuga's conjecture

**Proposed computer-assisted result, 16 December 2026. Independent review requested.**

Let n > 1 be composite and suppose that the sum of a^(n-1) for 1 <= a < n is -1 modulo n. Define

    B_y = product of the distinct primes p dividing n with p > y.

The empty product is 1. The certificate proves the two proposed inequalities

    B_735000 > 10^295,          B_740000 > 10^41.

In particular, the largest prime divisor exceeds 740,000. The [separate interval argument](../Giuga-740000-audit/review740.md#additional-consequences-checked-separately) raises the lower bound to 740,189. These bounds cover all prefixes, including the case $146965=5\cdot7\cdot13\cdot17\cdot19\mid n$. They do not limit the number of digits of n from above and do not resolve the conjecture. A single sufficiently large prime could meet both product bounds.

The subsequent [Lean proof](../../GiugaLean/LargestPrime.lean) proves the 740,189 largest-prime bound. It uses the 740,000 product estimate for the critical prefix and a separate argument for the other prefixes. The 735,000 estimate below is outside that theorem.

## Reproduce the checks

Run `python3.11 -B verify_740000.py` with assertions enabled. The script embeds all seven data files, needs no network and uses standard integer arithmetic. If gmpy2 is available it uses that package for faster large integer arithmetic. Compare each line with `expected.txt`. The source code comes first, then a base64-encoded ZIP of data. The ZIP is read as data only. To inspect its members separately one can import the script, call get_data(), then use the returned ZipFile's namelist() and read() methods.

All numerical comparisons in the verifier are integer comparisons. Floating-point linear programming was used to find the weights. The validity of the proof does not depend on optimality, the solver, rounding in the search, or an assumed numerical result from another paper. The check is deterministic, with no sampling, random seeds or enumeration of n.

## 1. The conditions needed

Modulo a prime p dividing n, add the zero term a=n and split the sum into n/p full blocks. A block sums to 0 unless p-1 divides n-1, in which case it sums to -1, by cyclicity of the multiplicative group. Thus

    n = p (mod p^2),          n = 1 (mod p-1)             (p | n).       (1)

These force squarefreeness. An even composite n would have an odd prime divisor whose even predecessor divided n-1, which is impossible. No two primes p and q dividing n satisfy p | q-1. Call a prime set with this property normal. Finally, sum_{p|n} n/p - 1 is positive and divisible by each prime p | n. Thus

    sum_{p|n} 1/p > 1.                                                   (2)

Every divisor index p or q in this note denotes a prime unless specified otherwise. All logarithms below are binary.

The sieve goes through Q = 740000. The 15 normal subsets of {3,5,7,11,13} cover all possible intersections with the prime divisors of n. For the 14 other than S={5,7,13}, assign ceil(10^12/p) to eligible p <= Q. Start from the sum of all weights, including the fixed prefix. For each incompatible optional pair, remove the smaller available amount at both ends and deduct that amount once from the upper bound. At least one endpoint is absent, and no vertex is charged more than its weight. The largest resulting reciprocal upper bound is 997401481131/10^12 for the prefix {5,7}. Even adding 50/735000 is insufficient to reach one. The tail estimates in Section 5 therefore suffice for all these cases.

The rest of the proof only requires the prefix S. In particular it allows either choice for 17 and 19.

## 2. Simultaneous congruences with some primes missing

One design consists of ten systems with weights j = 1, 2, 4, ..., 512, of sum R=1023. In each system take a nonempty set C of primes, g=product(C), and an integer l >= 2 coprime to g, represented by its prime powers. Put M=g^2 l, N=g l and delta=sum_{p in C} g/p. Choose 0<c<N by

    c delta = 1 (mod g),       c g = 1 (mod l).

The verifier constructs c and checks the equalities. In particular gcd(c,N)=1. Then a=g c satisfies a = p (mod p^2) at every p in C, since delta = g/p (mod p). Also a = 1 (mod l). Normality of C itself is unnecessary.

For a proposed n, let E be the product of p^2 for p in C dividing n, multiplied by gcd(l,lambda(n)), where lambda(n)=lcm_{p|n}(p-1). Then E | M and E | n-a by (1). Set d=M/E, so that M | d(n-a).

The largest Euclidean quotient A0 for N,c satisfies 4(A0+1)<2^32 in each system. For every integer 0<d<N this implies

    ||dc/N|| > 1/(2^32 d),                                              (3)

where the bars denote distance to the nearest integer. If 2d>=N, use the lower bound 1/N. Otherwise take the first ordinary continued-fraction convergent u/v of c/N with v>2d. The denominator recurrence gives v<=2d(A0+1). For any integer k, du-kv is nonzero. The convergent error is at most 1/v^2, so |dc/N-k| >= 1/v-d/v^2 > 1/(2v), proving (3).

As d n/M is congruent to dc/N modulo 1, we obtain n > M/(2^32 d^2). When d>=N the same conclusion follows from M/N^2=1/l<=1. Thus the following linear inequality in logarithms holds for every n in every system.

    2 log E - log n < log M + 32.                                       (4)

The Euclidean routine proposes several quotients using leading bits, then applies the exact product of their integer step matrices to the full input. A strictly decreasing positive final pair verifies all steps backwards because each proposed quotient is positive. Otherwise the routine uses a single exact division. It checks the final gcd, counts divisions and bounds the largest quotient. For each CRT line the fields are weight j, number of primes in C, number of predecessor layers with multiplicities, bit length of M, number of divisions, and largest quotient.

### How the weights encode (4)

The black entry b_p is a bit mask. Prime p is in C exactly for the systems j with b_p & j nonzero. The white entry at m=r^k lists r, a mask v_m and pairs (q,u). For each system with that bit, one copy of r is included in l for this layer. The masks are nested downwards in k and disjoint from the black mask for r. Consequently the selected layers really are the consecutive powers of r dividing l.

Each pair has m | q-1. Whenever q | n, the layer contributes log r to log gcd(l,lambda(n)) for all systems having that bit. The sum of the nonnegative u at m is at most W v_m, where W=10000. Thus a valid lower bound on the weighted average of log E is the sum over p | n of

    C_p = (2 b_p log p + sum_{m=r^k} (u_{m,p}/W) log r) / R.

Unlisted entries are zero. The aggregate credit cannot exceed the available layer even if several q occur. Averaging (4) gives

    2 sum_{p|n} C_p - log n <= K,   K = sum_j j (bit_length(M_j)+32)/R.      (5)

## 3. Two degree-ten polynomials

Use the two polynomials and their matching tables listed under Sources below. For an integer polynomial F and a row (r,b,q,e,t), assign credit 2b log r at the prime r if b>0, and et log r at the prime q if t>0 and r^e | q-1. Only contributions at primes through Q are retained. The verifier checks each retained condition independently.

Writing $F(a+z)=\sum_j F^{[j]}(a)z^j$, the code checks $r^{s(k-j)}\mid F^{[j]}(a)$ for $0\le j<k$, using $(a,s,k)=(r,2,b)$ or $(1,e,t)$, respectively. Therefore if n=a modulo r^s, then r^(sk) divides F(n). For a fixed r the two conditions cannot both be triggered by selected prime divisors since r | q-1 contradicts normality if r and q both divide n. Distinct rows have distinct r. Checking every residue modulo 2000081 for the first polynomial and 2000029 for the second proves neither polynomial has an integer zero. Thus total assigned credit is at most log |F(n)|.

Let X=10^65319 and H be the bit length of sum_i |F_i| X^i, where F_i are the coefficients. The verifier obtains H=2312805 and 2331733 respectively, and h=floor(log X)=216985. For n<=X use |F(n)|<2^H. For n>=X, divide the triangle bound by n^10 and use the nonincreasing terms n^(i-10). In either case, with z=0 for n<=X and z=1 for n>=X, the credits G_{i,p} for polynomial i satisfy

    sum_{p|n} G_{i,p} - 10 z log n <= H_i - 10 z h.                        (6)

X is just a point at which to split cases. No prior lower bound on n is needed.

## 4. Combine the inequalities

Take nonnegative multipliers alpha, beta for (6) and mu for (5) as follows. The listed numerators have common denominator 10^10.

| Design | z | alpha numerator | beta numerator | mu numerator | y |
|---|---:|---:|---:|---:|---:|
| small | 0 | 176118353 | 0 | 81577077 | 735000 and 740000 |
| full | 1 | 172204622 | 0 | 624293314 | 735000 |
| high | 1 | 117395258 | 50094732 | 629993662 | 740000 |

Put c0=mu+10z(alpha+beta) and K0=mu K+alpha(H_0-10zh)+beta(H_1-10zh). By squarefreeness log n=sum_{p|n} log p. Adding the nonnegative differences between right and left sides of (5) and (6), with their multipliers, yields

    10^6 sum_{p|n} 1/p <= K0 + sum_{p|n} w_p,
    w_p = 10^6/p + c0 log p - alpha G_{0,p} - beta G_{1,p} - 2 mu C_p.     (7)

For p<=y use the exact signed upper weights for S, omit incompatible primes and replace optional negative weights by zero. The script proposes prices on incompatible pairs via flow between two copies of the vertex set. It then independently verifies that each price is nonnegative, the pair is incompatible and the sum of incident prices at each vertex is at most twice its weight. Subtracting half the total prices is valid by the same missing-endpoint argument as in Section 1. No optimal-flow claim is needed.

The code uses L=65536 and computes floor(L log p) by 16 squarings with integer upper and lower bounds on the mantissa. Each branching decision is checked on the enclosing interval. For positive terms it adds one to the floor, for subtracted terms it uses the floor. Reciprocals are rounded up and the final rational comparisons use cross multiplication.

Write U_y for the resulting upper bound on (K0 + sum_{p|n,p<=y} w_p)/10^6. The upper numerators rounded up at denominator 10^9 are

| y | n <= X | n >= X |
|---:|---:|---:|
| 735000 | 999801498 | 999701542 |
| 740000 | 999878376 | 999960051 |

These would bound the whole reciprocal sum if every prime were at most y. With larger factors, Section 5 accounts for all omitted weights.

## 5. Include arbitrarily large prime divisors

For p>y drop all nonnegative credits, leaving w_p <= 10^6/p + c0 log p. If B_y<=10^e, then y^(t+1)>10^e and 2^b>10^e guarantee at most t such primes and log B_y < b. Use the following exact integer comparisons.

| y | e | t | b |
|---:|---:|---:|---:|
| 735000 | 295 | 50 | 980 |
| 740000 | 41 | 6 | 137 |

Therefore

    sum_{p|n} 1/p <= U_y + t/y + b c0/10^6 < 1

in all four cases. For instance, for y=740000 and n>=X, even using the rounded U_y gives an upper bound below 0.999999737. The other prefixes use just the reciprocal estimate in Section 1 and t/y. This contradicts (2) and proves both claims.

A further consequence is that if all factors are at most 10^6 then at least 50 exceed 735000, since (10^6)^49 < 10^295. The obstacle to an unconditional count of that strength is the size of the omitted primes. Splitting the large-prime range into smaller intervals and charging predecessor layers across those intervals is a concrete next step.

## Sources and scope

- D. Borwein, J. M. Borwein, P. B. Borwein and R. Girgensohn, [Giuga's Conjecture on Primality](https://doi.org/10.1080/00029890.1996.12004697), American Mathematical Monthly 103 (1996), Theorem 1 and Section 2, provide the local criterion and normal-set approach.
- J. M. Grau and R. Sánchez Galán, [Size and counting bounds for Giuga's primality conjecture](https://arxiv.org/pdf/2612.08266v1), preprint dated 4 December 2026, Sections 3 and S3.3, Theorem 4, and Section S6.2. They report the earlier bound 721282. This calculation uses their polynomial technique and the continued-fraction comparison in a different family of weighted CRT systems.
- J. M. Grau Ribas and R. Sánchez Galán, [Lean proofs and computational certificates](https://doi.org/10.5281/zenodo.24840798), version 1.0.0, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The embedded files polynomial_00.hex, rules_00.txt, size_rebalanced_01.hex and rules_01.txt are reproduced unchanged from Giuga_MathComp/supplement/digits/ in the authors' Giuga.zip. Its archive MD5 was checked against Zenodo. The local verifier rechecks the polynomial properties it uses.
- The script contains the new integer designs small.json, full.json and high.json. During discovery we optimized fractional prime selections subject to normality and polynomial bounds. For each potential congruence we allowed a nonnegative variable at least twice its selection indicator minus one. For each predecessor layer we applied that inequality to every eligible trigger. We converted the resulting multiplier suggestions into 10 masks per design and split the layer weights among their triggers. Only these finite designs and the checked inequalities enter the proof. Neither full coverage of that search space nor a claim of optimality is intended.
