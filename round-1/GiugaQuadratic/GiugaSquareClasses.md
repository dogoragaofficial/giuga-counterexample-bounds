# Quadratic restrictions on a possible Giuga counterexample

**Candidate for independent audit, 16 December 2026.** This note gives a family exclusion and a structural consequence. The conjecture remains open. The numerical claims below use the included integer verifier. No claim of priority is made.

## Statements

Let \(n\) be composite with \(\sum_{a=1}^{n-1}a^{n-1}\equiv-1\pmod n\). Write \(C=146965=5\cdot7\cdot13\cdot17\cdot19\). For each prime \(s\mid n\) define
\[
 t_s=\frac{n/s-1}{s(s-1)},\qquad \Delta_s=t_s(t_s-4).
\]
Write \(\operatorname{sf}(m)\) for the positive squarefree part of a positive integer \(m\), so \(m/\operatorname{sf}(m)\) is a square.

**Assume \(C\mid n\) and \(n<10^{235699}\).** The following bounds hold.

1. For every \(s\mid n\) prime, \(t_s>10^9\). In particular \(P^+(n)<n^{1/3}/1000\), where \(P^+\) denotes the largest prime divisor.
2. For every set \(T\) of prime factors with \(\sum_{s\in T}1/s\le1/20\), the squarefree part of \(\prod_{s\in T}\Delta_s\) is either 1 or greater than \(10^8\).
3. There are at least 1,584 prime factors in \(I=[50000,2500000)\). For every nonempty subset of at most 1,584 of these primes, the squarefree part in (2) is **greater than \(10^8\)**. In particular any 1,584 of their discriminants are independent modulo rational squares. This last assertion uses the cited lower size bound, or just \(n>2\cdot10^{64944}\).

These conclusions cover the full smaller-size window in Theorem 3 of [Grau and Sánchez Galán, December 2026 preprint](https://arxiv.org/pdf/2612.08266), which forces \(C\mid n\) for \(n\le1.3\cdot10^{235698}\). Their Theorem 2 gives \(n>5\cdot10^{65319}\). Those are cited results. The verifier here does not reproduce their certificates.

## From the two largest primes to a quadratic condition

Theorem 1 of [Borwein, Borwein, Borwein and Girgensohn, 1996](https://www.cecm.sfu.ca/~pborwein/PAPERS/P114.pdf) gives \(s(s-1)\mid n/s-1\) for each prime \(s\mid n\). Indeed, summing over complete residue blocks modulo \(s\) gives zero unless \(s-1\mid n-1\), in which case the sum equals \(-n/s\bmod s\). This forces squarefreeness, \(n\equiv s\bmod s^2\), and \(s-1\mid n-1\). Distinct prime factors \(r,s\) therefore obey \(r\nmid s-1\), called normality. The positive integer \(\sum_{r\mid n} n/r-1\), with all divisor sums here over primes, is divisible by each \(r\mid n\). Thus \(v=\sum_{r\mid n}1/r-1/n\) is a positive integer.

Take the two largest prime factors \(p<q\), write \(n=Mpq\), and let \(A=vM-\sum_{r\mid M}M/r\). Multiplying by \(n\) yields
\[
 Apq=M(p+q)-1,\qquad
 Ap-M=t_q(q-1),\qquad Aq-M=t_p(p-1).
\]
For example, \(q(Ap-M)=Mp-1=t_qq(q-1)\). Hence
\[
 M^2-A=(Ap-M)(Aq-M)=t_pt_q(p-1)(q-1).
\]
For \(v=1\) the factorization and the two divisibilities already appear in the preprint's Supplement S6.1, equation (S7). The primes of \(M\) impose \(Apq\equiv-1\bmod M\) and \(Mpq\equiv1\bmod L\), \(L=\operatorname{lcm}_{r\mid M}(r-1)\). In particular \((A+M)^2-4M^3\equiv M^4(p-q)^2\bmod L\) by multiplying the first identity by \(M\) and using the second congruence. This gives another necessary test on a proposed prefix.

For each prime \(s\mid n\), we have \(n=s[1+t_ss(s-1)]\). Fix \(r\mid n\) prime with \(r\ne s\). Write \(t=t_s\). Modulo \(r\),
\[
 t\not\equiv0,\qquad t(t-4)\equiv [t(2s-1)]^2.
\]
If \(t\equiv4\bmod r\), then \(2s\equiv1\bmod r\). Using
\[
 4n=s\,[4-t+t(2s-1)^2]
\]
modulo \(r^2\) and \(n\equiv r\bmod r^2\) gives the stronger condition
\[
 t\equiv 4-8r\pmod {r^2}. \tag{1}
\]
All primes here are odd. Also \(v_r(\Delta_s)=1\) in (1), and \(\Delta_s/r\equiv-32\bmod r\). For an elementary bound with no ceiling on \(n\), the allowed classes at the five core primes already give \(t_s\ge157\) for \(s\nmid C\). To check this one may test \(1\le t\le157\) with the three conditions just derived. At \(r=5,7,13,17,19\) the allowed nonzero residues before (1) are respectively \(\{2,4\},\{1,3,4\},\{1,2,3,4,6,11\},\{2,4,7,8,10,11,13,14\},\{1,3,4,5,9,11,12,14,18\}\).

For a set \(T\) as in (2) of the statements, fix \(r\mid n\) outside \(T\). After (1) of the statements has been proved, all the factors \(\Delta_s\) are positive. Put \(d=\operatorname{sf}(\prod_{s\in T}\Delta_s)\). Each factor with positive \(r\)-valuation contributes one copy of \(r\) and a unit in the square class of \(-2\bmod r\), since \(-32=-2\cdot4^2\). All others contribute a nonzero square. Removing square factors gives the following rule.
\[
 \begin{cases}
  d\text{ is a nonzero square modulo }r,& r\nmid d,\\
  -2(d/r)\text{ is a nonzero square modulo }r,& r\mid d .
 \end{cases} \tag{2}
\]
This rule holds for products of arbitrarily many discriminants with the stated exception set. It uses the condition modulo \(r^2\), since a vanishing discriminant modulo \(r\) alone would leave the valuation unresolved.

## Integer certificate for the two parameter ranges

The accompanying C# program considers two distinct lists. In mode **t**, a prime \(r\) is allowed if the parameter \(t\) is nonzero modulo \(r\), its discriminant is a square modulo \(r\), and (1) holds when \(r\mid t-4\). In mode **d** the parameter is a squarefree integer \(d\ge2\) and the test is (2). The claim proved by the certificate in either case is that no such parameter in the indicated range can be allowed at every prime divisor except for a set of reciprocal sum at most \(1/20\).

No prime of \(C\) can be exceptional because \(1/19>1/20\). Thus reject a parameter immediately if it fails at any of the five primes. All noncore primes in \(n\) are at least 23 by normality, since \(2,3,11\) are incompatible with \(5,7,5\), respectively. Any singleton \(s\nmid C\) is therefore a permitted exception. For \(s\mid C\), the first claim also follows directly from \(n>2\cdot10^{64944}\). Without that citation, the elementary lower bound below suffices.

Use
\[
 B=10^{12},\quad K=785664,\quad c=31250,\quad H=1600000,\qquad
 w_r=\max(0,\lceil B/r\rceil-c\lfloor\log_2 r\rfloor).
\]
The inequality \(10^3<2^{10}\) gives \(\log_2 n<K\). The weights vanish for \(r\ge H\) because \(H>2^{20}\) and \(20c=B/H\). The vertices are primes \(23\le r<H\) satisfying \(a\nmid r-1\) for every \(a\mid C\) prime. Join two vertices \(u<r\) when \(u\mid r-1\). The actual prime factors form an independent set, meaning that no edge has both endpoints chosen.

For the nonexceptional, noncore primes, let \(W\) be an upper bound on the weight of an independent set of allowed vertices. Then
\[
 B\sum_{r\mid n}\frac1r
 \ \le\ \sum_{a\mid C}\lceil B/a\rceil+B/20+cK+W.
\]
The left side exceeds \(B\). The constant on the right before \(W\) is 605787328142.

Here is the bound on \(W\). Start each vertex with its weight as a budget. A processed edge receives the smaller remaining budget of its endpoints, and each endpoint spends that amount. The sum of edge prices is bounded by the omitted weight because at least one endpoint of every edge is omitted. Subtract that sum from total weight. For speed the code splits an ordered vertex list into a prefix and suffix. It uses allowed vertices and prices edges on the prefix, and **all** vertices on the suffix, ignoring cross edges. This remains an upper bound. In the prefix each edge is charged when its larger endpoint arrives. The suffix is built in reverse, charging an edge when its smaller endpoint arrives. Suffix sums already saved are unchanged. At every 64th boundary, stop that parameter once the combined bound is strictly below \(B\). Thus the printed maximum is over the upper bounds when each parameter stopped. It is not a maximization over all possible prime sets.

The exact runs give

| Mode | Range | After core tests | Largest stopping bound | Unresolved |
|---|---:|---:|---:|---:|
| t | \(1\) through \(10^9\) | 5,049,305 | 999,999,999,993 | 0 |
| d | squarefree \(2\) through \(10^8\) | 1,899,475 | 999,999,999,793 | 0 |

This proves claims 1 and 2 except for the cube-root consequence. For completeness, \(n>10^{36}\) already follows by noting that the first six possible noncore primes are \(23,37,47,59,67,73\). With at most 24 noncore factors their sum plus the core sum is at most \(78073/146965+1/23+4/37+19/73<1\). Thus \(n\ge146965\cdot23^{25}>10^{36}\). For \(s\le10^9\) this gives \(n>10^9s^3\). For \(s>10^9\), use \(t_s\ge 10^9+1\) and \((10^9+1)(s-1)\ge10^9s\) in \(n=s+t_ss^2(s-1)\). In the two-prime identity both quotients therefore exceed \(10^9\).

## The interval and exclusion of perfect squares

For the interval count use \(c=19048\) and the same \(B,K\). The weight is zero for \(r\ge2500000\) since \(21c\ge B/2500000\). On \(I\) every weight is at most \(20000000-15c=19714280\). For vertices below 50000, with no quadratic conditions, process edges in increasing order of smaller endpoint, then increasing order of larger endpoint. Including the core and \(cK\), with no exception allowance, gives 968773057019. If \(m\) prime factors lie in \(I\), then
\[
 10^{12}<968773057019+19714280m,
\]
so \(m\ge1584\).

Let \(T\subset I\) consist of \(k\) prime factors, \(1\le k\le1584\). Their reciprocal sum is at most \(1584/50000<1/20\). Only the possibility of a square remains. Set
\[
 F(X)=\prod_{s\in T}(X-s)(X-s(2s-1)^2),\qquad U=4\cdot2500000^3.
\]
The value \(F(n)=\prod_{s\in T}[s^2(s-1)]^2\Delta_s\) has the same square class as the product of discriminants. The polynomial \(F\) is not a square, since each prime root \(s\) is simple and all roots of the other type are composite. Every root lies in \((0,U]\).

Expand the formal power series
\[
 \sqrt{z^{2k}F(1/z)}=\sum_{j\ge0}h_j z^j,\qquad h_0=1,
 \qquad P(X)=\sum_{j=0}^k h_j X^{k-j}.
\]
All \(h_j\) are integers. Indeed the pair associated to \(s\) is \((1-bz)^2-4a^2z^2\) with \(a=s^2(s-1)\), \(b=s+2a\). Its square root is \(1-bz+2z^2E\), where \((1-bz)E+z^2E^2=-a^2\) determines the coefficients of \(E\) recursively in the integers. Multiply these series for all pairs.

For the coefficient sum norm \(\|\cdot\|_1\), the binomial series of each root factor gives
\[
 \sum_{j=0}^k |h_j|U^{-j}
 \le \left(\sum_{j=0}^k |\tbinom{1/2}{j}|\right)^{2k}
 \le 4^k.
\]
The inner sum equals \(2-(-1)^k\binom{-1/2}{k}\) by the binomial summation identity. Consequently \(\|P\|_1\le(4U)^k\), and the nonzero integer polynomial \(R=F-P^2\) has degree at most \(k-1\) and
\[
 \|R\|_1\le(2U)^{2k}+(4U)^{2k}<(5U)^{2k}<10^{41k}\le10^{64944}<n/2.
\]
Here \((5U)^2<10^{41}\). If \(R(n)=0\), dividing out the lowest nonzero power of \(X\) would make its nonzero coefficient divisible by \(n\), impossible. Therefore \(0<|R(n)|<n^k/2\). Yet \(\sqrt{F(n)}\ge(n-U)^k\ge n^k(1-kU/n)>n^k/2\). If \(F(n)\) were a square, its distance from the distinct integer square \(P(n)^2\) would be at least \(\sqrt{F(n)}\). This contradiction finishes claim 3.

## Reproduction and limits

Compile with checked arithmetic. The program uses standard C# libraries. In a Windows PowerShell session in this directory run

~~~powershell
& "$env:WINDIR\Microsoft.NET\Framework64\v4.0.30319\csc.exe" /nologo /optimize+ /checked+ GiugaSplit.cs
.\GiugaSplit.exe 100000000 d
.\GiugaSplit.exe 1000000000 t
~~~

Both modes use an Eratosthenes sieve, integer division, bit shifts, quadratic-residue tables below 32000 and a Jacobi-symbol algorithm at the other primes. All upper bounds and comparisons use integers. The accompanying output file records the two runs.

The computation does not enumerate possible \(n\). It rules out small quotients and small squarefree parts of products, with a separate argument excluding squares in the interval. It does not improve the cited universal lower bound on \(n\). The first missing step is a reason why a candidate support must produce a small squarefree part, or why the many large independent classes cannot all satisfy the simultaneous local tests. A concrete next experiment is to add the two-variable restrictions on \(p,q\) modulo \(\lambda(M)\) and check the intersection of the allowed prime sets for several quotient parameters, with the same weighted graph bound.

