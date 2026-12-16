#set document(title: "Giuga’s conjecture | First research round", author: "Math Research")
#let ink=rgb("#142b40")
#let green=rgb("#006a64")
#let fog=rgb("#edf6f3")
#let grey=rgb("#43596b")
#let rules=rgb("#c7d7d9")
#let sans="Calibri"
#set page(paper:"a4",margin:(x:47pt,top:53pt,bottom:48pt),
  header:context [
   #set text(font:sans, size:9pt,weight:"bold",fill:green)
   MATH RESEARCH #h(8pt) / #h(8pt) NUMBER THEORY #h(1fr) #text(fill:grey)[16 DECEMBER 2026]
   #v(3pt)
   #line(length:100%,stroke:0.6pt+rules)
  ],
  footer:context [
   #line(length:100%,stroke:0.6pt+rules)
   #v(3pt)
   #set text(font:sans,size:9pt,fill:grey)
   Giuga’s conjecture #h(6pt) / #h(6pt) Internal research note #h(1fr) #counter(page).display("1") #h(3pt) / #h(3pt) 4
  ])
#set text(font:"Cambria",size:11.6pt,fill:ink,lang:"en")
#set par(leading:0.6em,spacing:0.8em,justify:false)
#set math.equation(numbering:none)
#show math.equation.where(block:true): set block(above:7pt,below:7pt)
#show link: set text(fill:green)
#let head(k,t)={
  text(font:sans,fill:green,weight:"bold",size:10pt,tracking:0.75pt)[#k]
  v(4pt)
  text(font:"Cambria",weight:"bold",size:25pt,fill:ink)[#t]
  v(6pt)
}
#let sec(t)={
 v(8pt)
 block(above:6pt,below:7pt)[#text(font:sans,size:14pt,weight:"bold",fill:green)[#t]]
}
#let boxnote(body)=block(width:100%,fill:fog,stroke:(left:2.2pt+green),inset:(x:12pt,y:9pt),above:9pt,below:9pt)[#body]
#let gridtab(cols,..cells)={
 set text(font:sans,size:10.7pt)
 set par(leading:0.35em)
 table(columns:cols, stroke:(x,y)=>(bottom:0.45pt+rules),fill:(x,y)=>if y==0 {ink} else if calc.odd(y){rgb("#f3f7f8")} else {white},inset:(x:7pt,y:6pt),align:left+horizon,..cells)
}
#let th(x)=text(fill:white,weight:"bold",size:10pt)[#x]
#let src(url,txt)=link(url)[#underline[#txt]]
#head("01   /   FIRST RESEARCH ROUND","Giuga’s conjecture on primality")
#text(size:13pt)[The conjecture remains open. Our computer-assisted argument requires any composite counterexample to have *at least 8,146 distinct prime factors* and *a prime factor of at least 740,189*.]

For integers $n>1$, does the following congruence force $n$ to be prime?
$ sum_(a=1)^(n-1) a^(n-1) equiv -1 quad (mod n) $
Every prime satisfies it by Fermat’s little theorem. We found neither a composite witness nor a proof that all composites fail. Write $K=omega(n)$ for the number of distinct prime factors, $P$ for the largest, and $C=146965=5 dot 7 dot 13 dot 17 dot 19$.
#sec("Results from this round")
#gridtab((39%,61%),
 th[Assumption on a composite solution],th[Necessary consequences],
 [Any size, with or without $C$], [$K >= 8146$ and $P >= 740189$],
 [$n <= 10^66501$], [$K >= 8274$],
 [$K = 8146$], [$n>10^86566$ and $P>10^4762$],
 [$C ∣ n$ and $n < 10^235699$], [$P < root(3,n) / 1000$ and at least 1,587 prime factors in $[50000,2500000)$.],
)
#boxnote[*Verification.* #src("https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/actions/runs/49842883119",[Lean checked]) the #src("https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds/blob/46e6a301675de1809bfd3f5a69fb1defb255fd18/GiugaLean/Bounds.lean",[two bounds in the first row]). The count uses standard axioms only. The largest-prime proof also relies on 24 native computations. The other rows are outside this formalization. We make no priority claim.]
#sec("How these results compare with the literature")
The #src("https://www.unsolvedmath.com/problems/OPG-37411",[problem record]) lists the conjecture as open. We found no verified resolution or stronger subsequent bounds in the sources checked through 16 December 2026.

*Published work.* #src("https://doi.org/10.1080/00029890.1996.12004697",[Borwein, Borwein, Borwein and Girgensohn (1996)]) give the local criterion and a 13,800-digit bound. #src("https://math.colgate.edu/~integers/n67/n67.pdf",[Borwein, Maitland and Skerritt (2013), Theorem 12]) raise this to 19,908 digits and at least 4,771 distinct prime factors.

*Unrefereed work.* #src("https://mathdiscoveries.org/static/papers/giuga/2026-12-07-v7/giuga-2026-12-07-v7-paper.pdf",[Hughes, edition 7]) reports $K >= 8138$. #src("https://arxiv.org/pdf/2612.08266v1",[Grau and Sánchez Galán, Theorems 2–4]) report $P>721282$ and $n>5 dot 10^65319$ for every counterexample. If $C ∤ n$, they report the much larger bound $n>1.3 dot 10^235698$. Their results thus force $C ∣ n$ up to the latter threshold. We did not rebuild the external formal proofs.
#sec("What changed")
Hughes’s 8,138-prime example passes a relaxed set of tests. We compare any putative solution with an explicit reference set and use the exact reciprocal identity to rule out the entire 8,138-factor case. This raises the factor count while leaving the preprint’s general size bound unchanged.

#pagebreak()
#head("02   /   FACTOR COUNT","Why 8,138 factors cannot work")
#sec("The local conditions constrain the whole prime set")
Append the zero term at $a=n$. For each prime $p ∣ n$, split the sum into $n/p$ complete residue blocks modulo $p$. Each block sums to zero unless $p-1 ∣ n-1$, when it sums to $-1$. Thus
$ n/p equiv 1 quad (mod p(p-1)) quad "for every prime" p ∣ n. $
Conversely these conditions force squarefreeness, so they suffice by the Chinese remainder theorem. A composite solution is odd. Its prime set $S$ cannot contain both $p$ and $q$ when $p ∣ q-1$. Also $v=sum_(p in S) 1/p - 1/n$ is a positive integer since $n v$ is divisible by every $p in S$.

Let $m$ count the factors that are 3 modulo 4. Multiplying the Legendre symbols of $n/p$ at $p$ gives $(-1)^binom(m,2)=1$ by quadratic reciprocity. Expand $n=product_(p in S)(1+(p-1))$ modulo 8. The quadratic terms contribute $4 binom(m,2) equiv 0$. Odd residues are self-inverse, so $v equiv K-1$ modulo 8.
#sec("A count of the changes a counterexample can afford")
Suppose $K<=8145$. Put $T=321053$. Give each odd prime up to $T$ weight $T/p-1$, rounded up to a multiple of $10^(-12)$. Pairing weight on incompatible primes bounds the weight a solution can retain. Of 15 possible choices of factors through 13, only $\{5,7,13\}$ survives.

Greedily retain primes from 5 through $T$ unless incompatible with an earlier choice. The resulting set $G$ has 8,135 members. Each eligible outside prime up to $T$ has its weight fully covered by incompatible members of $G$. Selecting it forces those members out. The unused weight of each missing member is therefore lost. The bound gives $v=1$ and $K>=8135$. Parity leaves *only 8,138*.

At $K=8138$, the reference weight is less than $T-8135+0.295$ while the solution requires more than $T-8138$. The total loss is therefore below 3.295. Each factor above $10^8$ costs more than 0.996, so their count $t$ is at most three. Sorting the unused weights bounds the number of omissions for each value of $t$.
#gridtab((40%,15%,15%,15%,15%),
 th[Number of factors above $10^8$], th[$t=0$], th[$t=1$], th[$t=2$], th[$t=3$],
 [Omissions from $G$ are fewer than], [225], [190], [150], [70],
 [Final upper exponent for $g$], [5,881], [10,347], [20,955], [28,059],
)
#sec("The exact identity gives a contradiction")
Let $g=product_(p in G)p$, $epsilon=sum_(p in G)1/p-1$, and $V$ be the missing product. Multiply $V$ by the new primes up to $10^8$ and then by the first $i$ larger additions in increasing order to get $Z_i$. The continued fraction of $epsilon$ gives $norm(Z epsilon)>1/(10^7 Z)$ for $1<=Z<g$, with the norm denoting distance to an integer.

Write the large additions as $q_1<dots<q_t$. Subtract the reciprocal sums and clear the missing and added denominators by $Z_i$. Then
$ norm(Z_i epsilon) <= Z_i abs(sum_(j>i) 1/q_j - 1/n). $
For $i<t$, the absolute value is below $3/q_(i+1)$. The next prime is below $3 dot 10^7 Z_i^2$, so $Z_(i+1)<10^8 Z_i^3$. At the end $norm(Z_t epsilon)<=Z_t/n=V^2/g$. Thus $g<10^7 V^2 Z_t$. The table gives the four upper exponents. All contradict $g>10^40732$. Full details are in #text(font:sans,weight:"bold")[Giuga-8146/Proof.md, §§1–3].

#pagebreak()
#head("03   /   JOINT CONGRUENCES","The size and largest-prime bounds")
#sec("Retaining the predecessor divisibilities")
To sharpen the result for small $K$, write $H=gcd(g,n)$, $n=H U$ and $g=H V$. Set $lambda(x)=op("lcm")_(p ∣ x)(p-1)$ over prime divisors. Let $Lambda=lambda(g)$, $D=Lambda/lambda(H)$ and $N=g Lambda$. Because $G$ contains no incompatible pair, $g$ and $Lambda$ are coprime. Choose $c$ by
$ c(g epsilon) equiv 1 quad (mod g), quad c g equiv 1 quad (mod Lambda). $
At each prime in $H$ we have $U(g epsilon) equiv V$ modulo that prime. Also $g U=V n equiv V$ modulo $lambda(H)$. Combining them gives $N ∣ V D(U-c V)$. The largest continued-fraction quotient for $c/N$ is 54,225. Applying the distance estimate at $V^2D<N$ gives
$ n > (g N)/(10^6 V^4 D^2). $
Since $5 ∣ H$, adjoining a missing prime’s predecessor $p-1$ multiplies the running least common multiple by at most $(p-1)/2$. Thus $D<=V/2^s$ for $s$ omissions. Repeating the weight calculation at 334,000 and 368,000 bounds $s$. We retained the penalty for each large addition and checked both directions of the finite calculation, fixing first $s$ and then $t$.
#gridtab((27%,24%,24%,25%),
 th[Case],th[Omissions at most],th[Size],th[Largest factor],
 [$K=8146$], [280], [$n>10^86566$], [$P>10^4762$],
 [$K<=8273$], [903], [$n>10^66501$], [$P>10^332$],
)
#sec("A product bound valid for every factor count")
Let $B_y$ be the product of prime factors of $n$ greater than $y$, with the empty product equal to one. The second certificate gives
$ B_735000 > 2^982, quad B_740000 > 740000^7. $
It combines 30 systems of congruences, two polynomials of degree ten and the incompatible-prime calculation. Each system uses $n equiv p$ modulo $p^2$ for selected primes and $n equiv 1$ modulo selected powers dividing prime predecessors. Write $M$ for the proposed modulus and $E$ for the part actually forced by the primes of $n$. A continued-fraction estimate gives $2 log_2 E-log_2 n<log_2 M+32$. The program checks the powers of primes credited to each polynomial and every shared contribution from prime predecessors.

The proof splits at $10^65319$ and covers both sides. A large prime above the cutoff contributes at most its reciprocal and a term proportional to its logarithm in the weighted estimate. Bounding their product controls both terms. Under either proposed product ceiling, even after allowing for every prime above the cutoff, the upper bound on the reciprocal sum is strictly below one. This contradicts $v>=1$. The #src("https://doi.org/10.5281/zenodo.24840798",[authors’ four polynomial and rule files]) were checked against their archive and their needed properties verified locally.
#boxnote[*Why 740,189?* Only 14 primes lie strictly between 740,000 and 740,189. For the 14 other small-prime choices, adding all 14 still leaves the reciprocal bound below one. For $\{5,7,13\}$ only six are compatible. Their product is below $10^41$, contradicting the second bound. Equality at 740,189 remains possible under this test.]

#pagebreak()
#head("04   /   THE FIVE-PRIME CASE","What the two largest primes reveal")
Let $n=M p q$ with the two largest primes $p<q$. Put $A=v M - sum_(r ∣ M) M/r$ over primes $r$, and $t_s=(n/s-1)/(s(s-1))$ for each prime $s ∣ n$. The local criterion makes $t_s$ a positive integer. The exact reciprocal identity gives $A p q=M(p+q)-1$, so
$ A p-M=t_q dot (q-1), quad A q-M=t_p dot (p-1), $
$ (A p-M)(A q-M)=M^2-A. $
The other primes require $A p q equiv -1$ modulo $M$ and $M p q equiv 1$ modulo $lambda(M)$. In particular,
$ (A+M)^2-4 M^3 equiv M^4(p-q)^2 quad (mod lambda(M)). $
The factorization is in #src("https://www.math.stonybrook.edu/~moira/mat331-spr10/papers/1996%20BorweinGiuga%27s%20Conjecture%20on%20Primality.pdf#page=7",[Borwein et al., Theorem 3]). The value-one case with the two divisibilities appears in #src("https://arxiv.org/pdf/2612.08266v1#page=28",[Grau and Sánchez Galán, §S6.1 (S7)]). The difficulty is to restrict all possible choices of $M$.
#sec("Excluding small quotients across an entire family")
Assume $146965 ∣ n$ and $n<10^235699$. Define $Delta_s=t_s dot (t_s-4)$. For any other prime $r ∣ n$, the identity $n=s[1+t_s s(s-1)]$ forces
$ Delta_s equiv [t_s dot (2s-1)]^2 quad (mod r). $
If $r ∣ t_s-4$, reduction modulo $r^2$ gives $t_s equiv 4-8r$ modulo $r^2$. The discriminant then contains exactly one factor of $r$. These tests restrict the other primes for each possible quotient.

For $s ∤ C$, the five fixed primes leave 5,049,305 quotients through $10^9$. Weighted reciprocal bounds exclude all of them. For $s ∣ C$, the elementary bound $n>10^36$ suffices. The second scan excludes 1,899,475 surviving squarefree parameters from 2 through $10^8$.
#boxnote[*Consequence.* Every $t_s>10^9$, giving $P<root(3,n) / 1000$. There exist 1,587 factors in $[50000,2500000)$ for which every nonempty product of their discriminants has squarefree part greater than $10^8$. The squarefree part is what remains after stripping off the largest square divisor.]

To see why a product cannot easily be a square, write each discriminant, up to a square factor, as $(n-s)(n-s(2s-1)^2)$. The corresponding polynomial product has a simple prime root. Truncating its formal square root yields an integer square too close to the product for both to be squares when $n$ is sufficiently large.

The existence statement uses an elementary size bound and a count of square relations. With the cited preprint’s Theorem 2, the conclusion holds for *every* selection of up to 1,587 interval primes. That stronger quantifier uses the cited size theorem.
#sec("First gap and next calculation")
At exactly 8,146 factors, the estimate allows at most 11 primes above $10^8$. Each step on page 2 replaces the exponent $z$ by $3z+8$. This bound becomes too weak before step 11. The next calculation is to constrain the final pair jointly using the product residue modulo $M$, the discriminant modulo $lambda(M)$ and both quotient tests. A uniform bound over the allowed missing primes is still needed.

#text(font:sans,size:10pt,fill:grey)[The #src("https://github.com/jumbleoptionslotm1934-art/giuga-counterexample-bounds",[repository]) contains the proofs, source code, transcripts, internal audits and reproduction instructions. The two main bounds were formalized with AI assistance.]
