# Independent audit of the quadratic restrictions

16 December 2026 · Internal mathematical and computational review

**Verdict.** The two-prime identities hold without a size restriction. The parameter exclusions and interval count pass for a composite solution divisible by \(146965\) and below \(10^{235699}\). The submitted proof that **every** nonempty subset of at most 1,584 interval primes has discriminant product with squarefree part greater than \(10^8\) is valid with the cited lower size bound. Below I give a separate proof that **there exist** 1,587 independent discriminants without using any preprint numerical theorem. This does not resolve Giuga's conjecture.

## What was rerun

I compiled the submitted **GiugaSplit.cs** with the Windows .NET Framework 64-bit C# compiler, optimization and checked arithmetic enabled. The file's SHA-256 was

    b387cc54b0b5be99f73e0b389861e85e42026d9a13924559cf8178b17c27847d

I ran the two full parameter sweeps with arguments **100000000 d** and **1000000000 t**. All eight lines matched the submitted **output.txt**. Both used 61,560 eligible vertices and initial bound 605787328142 at scale \(10^{12}\).

| Parameter | Survivors after core tests | Largest stopping bound | Parameter there | Unresolved |
|---|---:|---:|---:|---:|
| Squarefree \(2\le d\le10^8\) | 1,899,475 | 999,999,999,793 | 92,011,794 | 0 |
| \(1\le t\le10^9\) | 5,049,305 | 999,999,999,993 | 334,633,587 | 0 |

The accompanying **quadratic_check.py** uses Python 3.11 and its standard library. Run **python3.11 -B quadratic_check.py** and compare with **independent_output.txt**. I independently counted core survivors using progressions modulo 146965, rebuilt the graph by factoring each predecessor, and used Euler's criterion at both closest stops. Both stops occurred after 896 vertices. I also recomputed the interval and auxiliary size bounds. The two complete graph scans use the submitted C# code. The Python script checks the closest stops separately. No proof assistant was used.

## 1. Power sum and two-prime tests

Suppose \(n>1\) is composite and \(\sum_{a=1}^{n-1}a^{n-1}\equiv-1\bmod n\). For any prime \(s\mid n\), append the zero residue at \(a=n\) and split into \(n/s\) full residue blocks. A block sums to zero unless \(s-1\mid n-1\), in which case it sums to \(-1\) modulo \(s\). Hence \(n/s\equiv1\bmod s\) and \(s-1\mid n-1\). These force squarefreeness, so they also suffice by the Chinese remainder theorem. The second congruence gives \(n/s\equiv1\bmod(s-1)\) since \(s\equiv1\bmod(s-1)\).

Consequently \(t_s=(n/s-1)/(s(s-1))\) is a positive integer. An even squarefree composite would have an odd prime factor whose even predecessor divided an odd integer. No prime factor divides any other factor's predecessor. Also \(v=\sum_{s\mid n}1/s-1/n\) is a positive integer because its numerator over \(n\) is positive and divisible by every prime factor. All divisor sums here are over primes.

For \(n=Mpq\) and \(A=vM-\sum_{r\mid M}M/r\), direct multiplication gives \(Apq=M(p+q)-1\). Therefore
\[
q(Ap-M)=Mp-1=t_q q(q-1),\qquad
p(Aq-M)=Mq-1=t_p p(p-1).
\]
The two positive factors have product \(M^2-A\). Modulo \(L=\operatorname{lcm}_{r\mid M}(r-1)\), we have \(Mpq\equiv1\), and multiplying the identity by \(M\) gives \(A+M\equiv M^2(p+q)\). Squaring and using \(M^4pq\equiv M^3\) proves
\[
(A+M)^2-4M^3\equiv M^4(p-q)^2\pmod L.
\]
No division by a possible nonunit is required. The value-one factorization already appears in [Grau and Sánchez Galán, §S6.1, equation (S7)](https://arxiv.org/pdf/2612.08266#page=28).

## 2. Vanishing discriminants and exceptions

For distinct primes \(r,s\mid n\), put \(t=t_s\). From \(n=s[1+ts(s-1)]\) one gets \(ts(s-1)\equiv-1\bmod r\), so \(t\not\equiv0\) and \([t(2s-1)]^2\equiv t(t-4)\bmod r\). If \(t\equiv4\bmod r\), then \(2s\equiv1\bmod r\). The identity \(4n=s[4-t+t(2s-1)^2]\) and \(n\equiv r\bmod r^2\) give \(4r\equiv s(4-t)\bmod r^2\). Since \(r\mid4-t\), the inverse of \(s\) is only needed modulo \(r\). Thus \(t\equiv4-8r\bmod r^2\). For odd \(r\), the discriminant has valuation exactly one and its remaining unit is \(-32\equiv-2\cdot4^2\bmod r\).

For a product over \(T\), at each \(r\mid n\) outside \(T\), an even number of such factors gives a square unit after removing the even power of \(r\). An odd number gives the unit class of \(-2\). Dividing out other squares does not change this. Thus the positive squarefree part \(d\) must satisfy the claimed square test on \(d\) or \(-2d/r\), respectively.

An exception set with reciprocal sum at most \(1/20\) cannot contain any core prime because \(1/19>1/20\). Every noncore prime is at least 23 by incompatibility. Hence in the quotient test a noncore \(s\) can be the sole exception. The five core tests alone first allow \(t=157\) for such \(s\), without a size ceiling. For core \(s\), the elementary lower bound \(n\ge146965\cdot23^{25}>10^{36}\) suffices for \(t_s>10^9\). The estimate follows from the six smallest possible noncore factors and the upper bound \(78073/146965+1/23+4/37+19/73<1\) for at most 24 noncore factors.

After the full quotient exclusion, \(t_s\ge10^9+1\). For \(s>10^9\) use \((10^9+1)(s-1)\ge10^9s\) in \(n=s+t_ss^2(s-1)\). For \(s\le10^9\) use \(n>10^{36}\). Both give \(s<n^{1/3}/1000\).

## 3. Integer bounds and stopping rule

For \(B=10^{12}\), the weight \(w_p=\max(0,\lceil B/p\rceil-c\lfloor\log_2 p\rfloor)\) gives \(B/p\le c\log_2p+w_p\). At \(c=31250\) it vanishes from 1600000 onward. All omitted exceptions together cost at most \(B/20\). The term \(cK\) with \(K=785664\) covers the binary logarithms. Indeed \(10^{235699}<2^{785664}\).

Every paid edge has an omitted endpoint. Its charge is debited from each endpoint's remaining budget, so the total charged is at most the omitted weight. The reverse suffix construction adds each vertex's original weight less the new charges exactly once. Earlier saved suffix values describe the smaller graphs before earlier vertices enter. The prefix uses only allowed vertices, the suffix allows all vertices, and ignoring crossing edges enlarges the bound. The stopping values are valid upper bounds at the first successful cut. They are not estimates of a maximum over counterexamples.

I checked the table and Jacobi cases, including zero residues, the prime-square lifting condition and the squarefree sieve. Each worker overwrites every current prefix entry before reuse. No worker shares a mutable prefix budget with another worker. The small-table product is less than \(2^{31}\), and the larger product uses a 64-bit conversion before multiplication.

The interval computation gives \(10^{12}<968773057019+19714280m\). Substituting \(m=1583,1584\) gives 999980762259 and 1000000476539. Thus \(m\ge1584\). A minor regression-test issue is that the C# interval guard checks only 1500. Its printed value is correct. A stronger standalone guard would reject values below 1584 and explicitly check both invocation limits.

## 4. Square-root truncation

For \(1\le k=|T|\) interval primes, put \(U=4\cdot2500000^3\). All roots of \(F(X)=\prod_{s\in T}(X-s)(X-s(2s-1)^2)\) are positive and at most \(U\). Each prime root is simple since every second root is composite. At \(X=n\) the two factors for \(s\) multiply to \([s^2(s-1)]^2t_s(t_s-4)\).

Write \(a=s^2(s-1)\), \(b=s+2a\). The reversed pair is \((1-bz)^2-4a^2z^2\). Its square root with constant term one is \(1-bz+2z^2E\), where \((1-bz)E+z^2E^2=-a^2\) recursively determines integral coefficients. Multiplication and truncation at degree \(k\) give an integer polynomial \(P\) with \(R=F-P^2\ne0\) and \(\deg R\le k-1\).

The absolute binomial coefficients of \((1-z)^{1/2}\) have sum at most two, giving \(\|P\|_1\le(4U)^k\). Hence \(\|R\|_1\le(2U)^{2k}+(4U)^{2k}<(5U)^{2k}<10^{41k}\). If \(n>2\cdot10^{41k}\), then \(R(n)\ne0\), since after removing the lowest power of \(X\) a zero would require a nonzero constant coefficient smaller in magnitude than \(n\) to be divisible by \(n\). Now \(0<|R(n)|<n^k/2<(n-U)^k\le\sqrt{F(n)}\). The strict middle inequality follows from \(kU<n/2\). Two distinct integer squares, one equal to \(F(n)\), cannot be this close.

For \(k\le1584\) the sufficient threshold is \(2\cdot10^{64944}\). [The preprint, Theorems 2 and 3](https://arxiv.org/pdf/2612.08266#page=2) states \(n>5\cdot10^{65319}\) and forces the core for \(n\le1.3\cdot10^{235698}\). Only Theorem 2 is needed for the submitted perfect-square exclusion once the core is assumed. Theorem 3 does not force the core throughout the larger window \(n<10^{235699}\). I checked these statements against the preprint and did not rebuild its formal certificates.

## 5. Separate strengthening without a numerical preprint premise

Continue to assume \(146965\mid n\) and \(n<10^{235699}\). The exact bit length of \(10^{235699}\) is 782976. Replacing the crude bit ceiling in the interval calculation lowers the constant to 968721855995, giving **at least 1,587** interval primes. With the cited Theorem 2, the preceding square argument now works for **any** nonempty subset of up to 1,587, since \(41\cdot1587=65067\).

Here is a self-contained alternative for the **existence** of an independent list of that length.

1. Use \(c=173000\) in the same weight bound, without exceptions or a size ceiling. Charge the core residuals \(\lceil B/p\rceil-c\lfloor\log_2p\rfloor\) explicitly. Greedily select compatible optional vertices in increasing order. Process edges from these vertices to larger neighbors in increasing order, with 23 processed last. The independent script checks each debit and obtains
   \[
   10^{12}<977271837354+173000\log_2 n.
   \]
   Hence \(n>2^{131376}>2\cdot10^{41\cdot964}\). No nonempty subset of at most 964 interval primes can have square product.
2. If \(n>2\cdot10^{65067}\), any 1,587 interval primes already work. Otherwise \(\log_2 n<220000\). The interval constant drops to 957998289147, forcing at least 2,131 interval primes. Choose any 1,590 of them.
3. Consider the binary vector space of subsets whose discriminant products are squares, with symmetric difference as addition. If it has dimension at least three, a three-dimensional subspace has seven nonzero subsets, each of size at least 965. A coordinate occurs in either zero or four of these subsets, because each coordinate is a linear functional. This contradicts \(7\cdot965>4\cdot1590\). The space has dimension at most two, so the 1,590 square classes have rank at least 1,588. Choose 1,587 independent ones.
4. Every nonempty subproduct of this chosen list has squarefree part different from one. Its exceptional reciprocal sum is at most \(1587/50000<1/20\), so the verified \(d\)-exclusion makes its squarefree part greater than \(10^8\).

This last argument gives existence of such a list without a preprint lower bound. In the smaller-size case it does not assert independence for every choice of 1,587 primes. No claim of external acceptance or priority is made.
