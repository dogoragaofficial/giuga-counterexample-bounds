# Independent review of the Giuga prime-product certificate

16 December 2026 · Internal review

**Verdict.** I found no gap in the implication from the original power sum to \(B_{735000}>10^{295}\) and \(B_{740000}>10^{41}\), where \(B_y\) multiplies the distinct prime divisors above \(y\). It applies to every composite solution, with no prior lower bound on its size or assumptions on the prefix. The same calculation gives \(P^+(n)\ge740189\) by a short extra argument below. Neither the conjecture nor the existence of a counterexample is settled.

## Reproducibility

I ran the submitted **verify_740000.py** with assertions enabled in Python 3.11 using gmpy2. All 53 output lines matched **expected.txt**. The script's SHA-256 was

    b80b170ebf166f0c37af63f421b72a3d65f22ddbe3eda41c2162010bb4ebd316

The two accompanying checks parse the seven embedded files as data and do not import the submitted Python code. They take the path to the original certificate directory. With Python 3.11 and gmpy2 installed, run both in order from this audit directory.

    python3.11 -B audit740_crt.py ../Giuga-740000
    python3.11 -B audit740_bounds.py ../Giuga-740000

Compare with **crt_checks.txt** and **bounds_checks.txt**. The second check uses bit lengths from **expected.txt** that the first check reconstructs. The independent scripts require gmpy2. It is optional in the original verifier. I did not repeat the original in its slower pure-Python mode or build an external Lean project.

The polynomial files and both rule files matched the four corresponding files in the [authors' Zenodo archive](https://doi.org/10.5281/zenodo.24840798) byte for byte. I checked the archive against the published MD5 c231a90c0ab335ed765cc71f0e01ed1d. The record lists version 1.0.0 and CC BY 4.0. Each polynomial property used here is rechecked locally. [Grau and Sánchez Galán, Theorem 4 and §S3.3](https://arxiv.org/pdf/2612.08266) report the prior threshold 721282. No numerical theorem from that preprint is a premise here.

## Main failure modes checked

**Reduction.** For composite \(n>1\) satisfying \(\sum_{a=1}^{n-1}a^{n-1}\equiv-1\pmod n\), append the zero term \(a=n\) modulo each \(p\mid n\). There are \(n/p\) complete blocks. The nonzero residues in a block are cyclic, giving sum zero unless \(p-1\mid n-1\), in which case their sum is \(-1\). This forces \(p-1\mid n-1\) and \(n/p\equiv1\bmod p\). These force squarefreeness, so they also suffice by the Chinese remainder theorem. An even squarefree composite has an odd factor with even predecessor, impossible here. No \(p\mid n\) can divide \(q-1\) for another \(q\mid n\). The positive integer \(\sum_{p\mid n} n/p-1\) is a multiple of \(n\), proving \(\sum_{p\mid n}1/p>1\). All such sums are over prime divisors.

**Omissions from a congruence system.** I independently combined the residues \(p\bmod p^2\) and \(1\bmod\ell\) in a balanced Chinese remainder tree. This directly gives \(a\), divisible by \(g\), and then \(c=a/g\) and \(N=g\ell\). All 30 ordinary Euclidean runs, using one full division at a time, matched every count, maximum quotient and modulus bit length. The largest quotient overall was 47,438,781, giving \(4(A+1)=189755128<2^{32}\).

For \(M=g^2\ell\) and the submitted \(E\), the prime-square factors and the predecessor part \(\gcd(\ell,\lambda(n))\) are coprime. Both divide \(n-a\), so \(M\mid d(n-a)\) for \(d=M/E\). In particular \(dn/M\equiv dc/N\bmod1\). If \(0<2d<N\), take the first convergent \(u/v\) of \(c/N\) with \(v>2d\). Coprimality implies \(du-kv\ne0\) for every integer \(k\), and \(v\le2d(A+1)\). The error bound \(1/v^2\) works up to the exact final convergent. Hence \(\|dc/N\|>1/(2v)\ge1/(4d(A+1))\). For \(N/2\le d<N\), use \(1/N\). For \(d\ge N\), the distance may be zero, but \(M/d^2\le1/\ell\) makes the desired bound automatic. Thus \(n>M/(2^{32}d^2)\), equivalent to \(2\log_2 E-\log_2 n<\log_2 M+32\). It does not require the primes in a design to be mutually compatible.

**Shared credits.** The independent check factors every layer index as \(r^k\), groups exponents separately for each bit and base, and verifies that the levels are precisely \(1,\ldots,k_{\max}\). The masks for \(r\) on opposite sides have no common bit. Selection of any listed trigger gives \(r^k\mid\lambda(n)\). For a layer of mask \(v\), all listed shares together cost at most \(10000v\), even if every trigger is present. Different powers of the same prime count separate factors of the gcd. There were 397, 933 and 947 layers with several triggers in the three designs. The code counts their aggregate allowance only once per layer.

**Polynomials.** I checked primality of the two test moduli by trial division and computed \(\gcd(F,X^p-X)=1\) in each finite field. This independently excludes integer roots. For each of 25,356 and 25,351 retained conditions I formed \(F(a+r^s Z)\) directly by Horner substitution and checked all coefficients modulo \(r^{sk}\). Each row has a distinct base prime. The two possible credits for a single base cannot both arise because \(r\mid q-1\) excludes joint selection of \(r,q\). A prime may trigger different bases, whose powers are coprime. The two polynomial inequalities are weighted separately.

**Signs and rounding.** The absolute coefficient sums at \(X=10^{65319}\) have bit lengths 2312805 and 2331733. The lower integer bound for \(\log_2 X\) is 216985. For \(n\ge X\), the absolute coefficient bound divided by \(n^{10}\) is nonincreasing. The value 216985 enters the constant with a negative sign, which safely increases that upper bound. The coefficient on \(\log_2 n\) in the final upper sum is positive, \(\mu+10z(\alpha+\beta)\), including the \(\mu\) term when \(n\le X\). The two branches include equality. I independently checked logarithm floors via the series for \(\operatorname{atanh}\) with a rational remainder bound. Positive terms round upward and credits round downward.

**Graph and tails.** Trial division gave 59,531 primes through 740000. The 14 other prefixes have maximum scaled reciprocal bound 997401481131 at \(\{5,7\}\) with scale \(10^{12}\). Counting some primes both in the graph and in the tail only enlarges that upper bound. For \(\{5,7,13\}\), fixed weights remain signed. Optional negative weights can be discarded. I generated fresh prices by alternating augmenting paths on the doubled graph. Their incident totals are bounded by twice each weight, so one may subtract half the total prices. All four rational upper bounds agreed exactly with the submitted numerators and denominators.

The following are upper bounds for the **whole** reciprocal sum under the respective proposed product ceilings. Each includes the original tail and is rounded upward to a multiple of \(10^{-12}\).

| Cutoff | \(n\le10^{65319}\) | \(n\ge10^{65319}\) |
|---:|---:|---:|
| 735000 | 0.999877519646 | 0.999999510178 |
| 740000 | 0.999887601161 | 0.999999735838 |

These contradict the strict lower bound one. Above the cutoff only the reciprocal term and the positive log term are retained. The bound \(t/y+b c_0/10^6\) therefore covers every omitted prime, even when it exceeds the sieve range. A single sufficiently large factor can satisfy both product requirements.

## Additional consequences checked separately

* With the identical graph bounds one can use \(B_{735000}\le2^{982}\) or \(B_{740000}\le740000^7\) as contradiction hypotheses. The first implies at most 50 tail primes and a binary logarithm at most 982. The second implies at most six, since every tail prime strictly exceeds 740000, and a binary logarithm below 137. Even using the rounded graph bounds the whole sums are at most 0.999999979754 and 0.999999736150 respectively. Hence \(B_{735000}>2^{982}\) and \(B_{740000}>740000^7\).
* Suppose \(P^+(n)<740189\). There are only 14 primes strictly between 740000 and 740189. For the other 14 prefixes, adding \(14/740000\) to 0.997401481131 still gives less than one. For the remaining prefix, compatibility with \(5,7,13\) leaves only 740023, 740053, 740059, 740087, 740099 and 740123. Their product is below \(10^{41}\), contradicting the original product bound. Thus \(P^+(n)\ge740189\), with equality still possible by this argument.

These additional deductions are internal review results. I make no claim of external acceptance, formal verification or priority.
