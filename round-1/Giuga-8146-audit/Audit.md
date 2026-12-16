# Independent review of the proposed 8,146-prime bound

16 December 2026 · Internal mathematical review and independent integer computation

**Verdict.** I find no gap in the implication from the original power sum to \(K\ge8146\), or in either size refinement in the submitted note. The claims concern composite \(n>1\) satisfying \(\sum_{a=1}^{n-1}a^{n-1}\equiv-1\pmod n\). They use no numerical result from a preprint. This is a computer-assisted proof checked internally. The review does not certify external acceptance, priority, a formal proof in a proof assistant, or Giuga's conjecture.

## What was checked

I ran both supplied scripts with assertions enabled in Python 3.11. Both outputs matched their respective expected files line by line. The separate script **audit_8146.py** runs without either supplied script or any data files. Run it with **python3.11 -B audit_8146.py** and compare with **audit_output.txt**.

It tests odd integers for primality by trial division and factors each prime's predecessor to generate the forbidden pairs. It records and checks payments against both endpoints, computes the reciprocal numerator by a product tree with the product rule, builds the least common multiple from maximum prime powers, and combines two separate Chinese remainder projections. It verifies both continued fractions by multiplying the partial-quotient matrices back to the original numerator and denominator. All comparisons use integers.

### Reduction and weight bounds

For each \(p\mid n\), append the zero residue at \(a=n\) and sum over \(n/p\) complete blocks. The power sum in a block is zero unless \(p-1\mid n-1\), in which case it is \(-1\) modulo \(p\). This works for \(p=2\) as well. Hence \(n/p\equiv1\bmod p\) and \(p-1\mid n-1\) are necessary at every prime divisor. The first condition prevents repeated prime factors, so the two conditions also suffice by the Chinese remainder theorem. A squarefree even composite would have an odd prime divisor whose even predecessor divides an odd integer. No prime factor divides any other factor's predecessor.

Write \(S\) for the prime set and \(K=|S|\). The positive numerator \(\sum_{p\in S}n/p-1\) is divisible by every \(p\in S\), so \(v=\sum_{p\in S}1/p-1/n\) is a positive integer. Multiplying the Legendre symbols of \(n/p\) at \(p\) gives \((-1)^{\binom m2}=1\) by reciprocity, where \(m\) counts primes \(3\bmod4\). In the expansion of \(\prod(1+(p-1))\) the quadratic terms sum to \(4\binom m2\bmod8\) and higher terms vanish. Every odd denominator is its own inverse modulo eight. This gives \(v\equiv K-1\bmod8\).

Use the submitted notation \(T=321053\), \(L=10^{12}\), \(Y=10^8\), \(w_B(p)=\lceil L(B/p-1)\rceil\) for \(p\le B\). The weight inequality is strict because of \(-B/n\). For the 14 other normal prefixes through 13, each payment is debited from both endpoints and credited once, since at most one endpoint can occur. The maximum is \(304040100572397187/L<T-17012\) at \(\{5,7\}\). For \(K\le8273\) this contradicts \(Tv-K\ge T-8273\).

The remaining prefix is \(\{5,7,13\}\). In the greedy set \(F_B\) each designated payment to a selected outside prime comes from an absent member. The unspent weight of every absent member is therefore lost, even when several outside primes share that member. Dropping nonnegative losses from \(F_B\setminus G\), where \(G=F_T\), is valid.

| \(B\) | \(|F_B|\) | Eligible outside primes | Unpaid weight |
|---:|---:|---:|---:|
| 321053 | 8135 | 7725 | 0 |
| 334000 | 8425 | 8027 | 0 |
| 368000 | 9171 | 8803 | 0 |

At \(T\) the scaled surplus over \((T-8135)L\) is 294888153685. Hence \(v=1\) and \(K\ge8135\) in the range under review. The only possible \(K<8146\) is 8138, and \(K\le8273\) implies \(K\le8266\).

### Excluding 8,138

For \(K=8138\) at most three primes exceed \(Y\), since each costs more than \(0.996\) and the total available loss is less than \(3.295\). For \(t=0,1,2,3\) the submitted strict omission limits \(s<225,190,150,70\), respectively, all hold. The smallest margin over the rounded cost threshold is \(0.007198293685\) for \(t=3\).

The product \(g=\prod_{p\in G}p\) has 40,733 digits. With \(\Delta=\sum_{p\in G}g/p-g\), the continued fraction of \(\Delta/g\) has 78,844 positive partial quotients with maximum 1,088,728. For reduced \(a/d\in(0,1)\) with maximum quotient \(A\), the submitted argument gives \(\|Za/d\|>1/(CZ)\) for integers \(1\le Z<d\), \(C>4(A+1)\). Indeed, for \(2Z<d\) choose the first convergent \(h/b\) with \(b>2Z\). Then \(b\le2Z(A+1)\) and \(Zh-jb\ne0\) for every integer \(j\). The error bound \(1/b^2\) gives the result even for the final exact convergent. For \(2Z\ge d\) use \(1/d\).

Let \(V\) be the missing product, \(U_i\) the product of all small additions and the first \(i\) large additions in increasing order, and \(Z_i=VU_i\). All divisor sums in this step are over primes. Subtracting the reciprocal sums gives
\[
\sum_{p\mid V}1/p-\sum_{p\mid U_i}1/p-\Delta/g
=\sum_{j>i}1/q_j-1/n=\eta_i.
\]
Thus \(Z_i|\eta_i|\ge\|Z_i\Delta/g\|\). For \(i<t\), \(0<\eta_i<3/q_{i+1}\) because \(n>q_{i+1}\). At the last step \(\eta_t=-1/n\), including when \(t=0\). The recursion \(z\mapsto3z+8\) starting at \(14b+24\) for each omission limit \(s<b\) keeps \(Z_i<10^{z_i}<g\) at every use of the approximation bound. The final inequality \(g<10^7V^2Z_t\) gives exponents 5881, 10347, 20955 and 28059, all below 40732. This excludes 8138.

### Size refinements

Set \(H=\gcd(g,n)\), \(U=n/H\), \(V=g/H\), \(\Lambda=\lambda(g)\), \(D=\Lambda/\lambda(H)\), \(N=g\Lambda\), with \(\lambda(x)=\operatorname{lcm}_{p\mid x}(p-1)\) on squarefree inputs. Normality gives \(\gcd(g,\Lambda)=1\). The residue \(c\) with \(c\Delta\equiv1\bmod g\), \(cg\equiv1\bmod\Lambda\) is coprime to \(N\). For \(p\mid H\), \(U\Delta\equiv Ug/p=Vn/p\equiv V\bmod p\). Also \(gU=Vn\equiv V\bmod\lambda(H)\). Therefore \(H\lambda(H)\mid U-cV\) and \(N\mid VD(U-cV)\).

I verified that \(\Lambda\) has 14,176 digits and \(c/N\) has 106,292 positive partial quotients with maximum 54,225. Since \(D\mid\lambda(V)\), \(1\le V^2D\le V^3<N\) in both rows. Taking \(Z=V^2D\) gives
\[
\frac{UVD}{N}\ge\left\|\frac{cV^2D}{N}\right\|>\frac1{10^6V^2D},
\qquad
U>\frac{N}{10^6 V^3D^2},\qquad
n>\frac{gN}{10^6 V^4D^2}.
\]
The two submitted omission tests at \(B=334000,368000\) and all resulting integer powers pass. For \(K=8146\), at most 11 primes exceed \(Y\). The proposed upper exponent under \(P(n)\le10^{3900}\) is \(40733+8\cdot292+11\cdot3900=85969<86300\). For \(K\le8273\), the bound \(n>10^{65500}\) follows by the reduction to \(K\le8266\).

## Optional stronger deductions from the same data

These are additional calculations in the independent checker. The original conclusions above do not require them.

| Assumption | Maximum omissions used | Bound for \(n\) | Bound for largest prime \(P(n)\) |
|---|---:|---:|---:|
| \(K=8146\) | 280 | \(>10^{86566}\) | \(>10^{4762}\) |
| \(K\le8273\) | 903 | \(>10^{66501}\) | \(>10^{332}\) |

For \(K_0=8146,8266\) use the respective cutoffs \(B=334000,368000\). Write \(C_B(r)\) for the sum of the \(r\) least residual weights among the optional members of \(G\), and \(E_B=\sum_{p\in F_B}w_B(p)-(B-K_0)L\). The first values giving \(C_B(r)\ge E_B\) are 281 and 904. Thus \(s\le280,903\), respectively.

Since \(5\mid H\), \(\lambda(H)\) is even. Each predecessor \(p-1\) of an omitted prime multiplies the running least common multiple by at most \((p-1)/2\). Hence \(D\le V/2^s\), including \(s=0\). Let \(W_r\) be the product of the \(r\) largest members of \(G\), with \(W_0=1\). For \(s\le r\), \(V^a/4^s\le W_r^a/4^r\) for \(a=5,6\), since each extra factor \(p^a/4>1\). Apply this to \(n>gN4^s/(10^6V^6)\) to obtain the size column.

For the prime column put \(h=K_0-8135\). The original loss bound at \(T\) gives \(0\le t\le h\) in both rows, with \(h=11,131\) respectively. For each such \(t\), the script finds the largest \(r\) that passes both strict budget inequalities
\[
C_X(r)+0.996Lt<E_X,\qquad X\in\{T,B\}.
\]
Here \(E_T\) also uses \(K_0\), and \(1-X/Y>0.996\) at both cutoffs. Hence \(s\le r\). If \(P(n)\le 10^j\), then \(U\le Y^{r+h-t}10^{jt}\) because there are at most \(s+h\) additions. For the displayed \(j\) in each row the checker verifies, for every \(t\) including zero,
\[
N4^r>10^{6+jt}W_r^5Y^{r+h-t}.
\]
This contradicts \(U>N4^s/(10^6V^5)\). No estimate of the number of primes in an interval enters the check.

## Source comparison and scope

[Hughes, edition 7](https://mathdiscoveries.org/results/giuga) reports 8,138 prime divisors, the 8,135-element greedy example and a compatible-pair argument. See Theorems 2–5, Lemma 11 and Proposition 14. [Grau and Sánchez Galán, supplementary §§S6.1–S6.2](https://arxiv.org/pdf/2612.08266#page=28) give the two-prime identity at value one and use a continued-fraction argument to force at least seven additions to a particular 12,090-prime set. Their Proposition S6 does not directly exclude 8,138 factors. Here the index \(t\) counts only large additions, while omissions and all other additions are controlled separately. The size argument uses the predecessor least common multiple in the comparison modulus.

The external proof-assistant projects have not been independently built here. The proof does not exclude \(K=8146\) without additional restrictions, and it produces no composite witness. No priority claim is made for the refinements.
