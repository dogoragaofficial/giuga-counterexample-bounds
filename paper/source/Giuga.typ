#set document(title: "Prime factors of a possible counterexample to Giuga’s conjecture", author: "Mathias Lin", keywords: ("Giuga’s conjecture", "primality", "Lean 4", "number theory"))
#let ink=rgb("#192f43")
#let bodyink=rgb("#1c2933")
#let teal=rgb("#006a63")
#let sea=rgb("#eaf5f2")
#let slate=rgb("#486274")
#let hair=rgb("#bfd1d4")
#let sans="Calibri"
#let face="Libertinus Serif"
#let running=("Formal verification edition","The question","Arithmetic preliminaries","Factor count","Factor count","Factor count","Factor count","Largest prime factor","Largest prime factor","Largest prime factor","Largest prime factor","Largest prime factor","Largest prime factor","Largest prime factor","Formal verification","First proof · Factor count","First proof · Largest prime","Prior work","Additional estimates","Additional estimates","Reproducibility","Lean proof guide","Worked example","Archived checks","Strengthened Lean proof","Conditional estimates","Conditional estimates","Quotient sieve in Lean","Bibliography")
#set page(paper:"a4",margin:(x:56pt,top:69pt,bottom:57pt),
 header-ascent:19pt,footer-descent:12pt,
 header:context {
   let p=counter(page).get().first()
   set text(font:sans, size:8.7pt, weight:"bold",tracking:0.6pt)
   text(fill:teal)[NUMBER THEORY]
   h(1fr)
   text(fill:slate)[#upper(running.at(p - 1, default: "Research manuscript"))]
   v(4pt)
   line(length:100%,stroke:0.55pt+hair)
 },
 footer:context {
   let p=counter(page).get().first()
   line(length:100%,stroke:0.55pt+hair)
   v(4pt)
   set text(font:sans, size:9.1pt,fill:slate)
   link(<title>)[Giuga’s conjecture]
   h(9pt)
   text(fill:teal)[·]
   h(9pt)
   [18 December 2026]
   h(1fr)
   text(fill:ink, weight:"bold")[#p]
   h(3pt)
   [ \/ ]
   h(3pt)
   [#counter(page).final().first()]
 })
#set text(font:face,size:11.65pt,lang:"en",fill:bodyink,ligatures:true)
#set par(leading:0.57em,spacing:0.76em,justify:false)
#set heading(numbering:none)
#show heading.where(level:1): it => {
  block(above:0pt,below:18pt,width:100%,sticky:true)[
    #set par(leading:0.48em)
    #text(font:face,size:22.3pt,weight:"bold",fill:ink)[#it.body]
  ]
}
#show heading.where(level:2): it => block(above:18pt,below:9pt,sticky:true)[#text(font:sans,weight:"bold",size:14.5pt,fill:teal)[#it.body]]
#show link: set text(fill:teal)
#show strong: set text(fill:ink)
#show math.equation.where(block:true): set block(above:12pt,below:12pt)
#show math.equation.where(block:true): set text(size:12.4pt,fill:ink)
#show quote.where(block:true): it => block(fill:sea,stroke:(left:2.1pt+teal),inset:(x:13pt,y:11pt),width:100%,above:10pt,below:10pt,breakable:false)[#it.body]
#show raw: set text(font:"DejaVu Sans Mono",size:9.6pt,fill:ink)
#show raw.where(block:true): it => block(inset:(x:11pt,y:8pt),width:100%,fill:rgb("#f1f5f6"),stroke:(left:1.5pt+hair))[#set par(leading:0.45em);#it]
#set figure(gap:0pt)
#show figure: set block(above:10pt,below:10pt)
#set table(inset:(x:8.5pt,y:7pt),align:left+horizon,stroke:(x,y)=>(bottom:0.45pt+hair),fill:(x,y)=>if y==0 {ink} else if calc.even(y){rgb("#f1f6f7")}else{white})
#show table: set text(font:sans,size:11.3pt,fill:ink)
#show table: set par(leading:0.34em)
#show table.cell.where(y:0): set text(fill:white,weight:"bold")
#show table.cell.where(y:0): it => {show math.equation: set text(fill:white); it}
#let windowplot=block(width:100%,inset:(x:12pt,y:10pt),above:9pt,below:9pt,fill:rgb("#f3f7f7"))[
  #set text(font:sans,size:9pt,fill:slate)
  #let col(i) = if (11,26,29,43,49,61).contains(i) {teal} else if (5,7,13).any(p=>calc.rem(740000 + 2*i,p)==0){rgb("#c0986e")} else {rgb("#c5d3d9")}
  #grid(columns: (1fr,)*47, gutter:1.75pt,..range(94).map(i=>rect(fill:col(i),height:9pt,width:100%)))
  #v(5pt)
  #box(fill:teal,width:7pt,height:7pt)  6 survivors #h(1fr) #box(fill:rgb("#c0986e"),width:7pt,height:7pt)  34 incompatible #h(1fr) #box(fill:rgb("#c5d3d9"),width:7pt,height:7pt)  54 removed by trial division
]

#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
#show heading.where(level:1): it => block(width:100%,below:12pt)[
  #set par(leading:0.40em)
  #text(font:face,weight:"bold",size:26.4pt,fill:ink)[Prime factors of a possible#linebreak() counterexample to Giuga’s conjecture]
  #v(9pt)
  #line(length:37pt,stroke:2pt+teal)
]
= Prime factors of a possible counterexample to Giuga's conjecture
<title>
#text(font:sans, size:11pt,fill:slate)[#strong[Mathias Lin]  ·  AI-assisted research manuscript  ·  18 December 2026]

== Abstract
<abstract>
Every prime $n$ passes Giuga's power-sum test

$ sum_(a = 1)^(n - 1) a^(n - 1) equiv - 1 med \( mod med n \) . $

We prove that a composite $n > 1$ passing this test must have at least #strong[8,146 distinct prime factors], with the largest at least #strong[740,189]. Hughes gave a lower bound of 8,138 factors. Grau and Sánchez Galán proved the largest must exceed 721,282. If any of $5 \, 7 \, 13$ is absent, at least 434 prime factors exceed 740,000 and the largest is at least #strong[746,231].

We bound the number of primes missing from a reference set and use the exact reciprocal sum to rule out 8,138 factors. If all three small primes divide $n$ and the largest factor is below 740,189, simultaneous congruences and polynomial estimates force ten factors into an interval that admits at most six.

Lean's kernel verifies #strong[both main bounds] using only the three standard axioms. The #link(<upgrade>)[strengthened proof] replaces all 20 compiled checks used for the largest prime in the archived second proof. A separate conditional upper bound on $P$ in #link(<discounts>)[Appendix C.2] still uses one compiled check.

#quote(block: true)[
#strong[Scope.] Both main bounds hold at every size. Whether a composite number can pass the test remains open.
]

== How to read this paper
<how-to-read-this-paper>
#link(<local>)[Sections 2--5] treat the count and #link(<tail>)[§§6--10] the largest prime. #link(<comparison>)[Section 11] compares the proofs and #link(<contribution>)[§11.3] identifies what changes from earlier work. #link(<replay>)[Appendix B] links the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969")[proof archive], #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/runs/49867143379")[successful build] and #link(<proofmap>)[Lean declarations]. #link(<sizes>)[Appendices A] and #link(<quadratic>)[C] give further results with their verification status.

AI agents developed the proofs, code and text under Mathias Lin's direction. The paper has not undergone external peer review.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 1. The question and the theorems
<question>
For an integer $n > 1$, consider the congruence

$ sum_(a = 1)^(n - 1) a^(n - 1) equiv - 1 med \( mod med n \) . #h(1.7em) \( 1 \) $

If $n$ is prime, Fermat's little theorem makes every summand equal to $1$ modulo $n$. There are $n - 1$ summands. In 1950 Giuseppe Giuga asked whether the converse holds. Write $S$ for the set of prime divisors of $n$, $K = omega \( n \) = abs(S)$ and $P = P \( n \) = max S$.

#quote(block: true)[
#strong[Theorem 1.] If $n > 1$ is composite and satisfies (1), then $K gt.eq 8146$ and $P gt.eq 740189$.
]

#quote(block: true)[
#strong[Theorem 2.] Under the same hypotheses, if at least one of $5 \, 7 \, 13$ does not divide $n$, then at least $434$ distinct prime divisors exceed $740000$ and $P gt.eq 746231$.
]

In particular, Theorem 1 makes no assumption about divisibility by $146965 = 5 dot.op 7 dot.op 13 dot.op 17 dot.op 19$. Theorem 2 uses only the first three of these five primes.

== Why the exact conditions matter
<why-the-exact-conditions-matter>
The number $30$ illustrates a gap between tests. Its factors satisfy

$ 1 / 2 + 1 / 3 + 1 / 5 = 1 + 1 / 30 . $

Yet $30$ fails (1). Modulo $3$, its terms occur in blocks whose sum is zero because the exponent $29$ is odd. The required residue is $- 1$. Even an exact reciprocal identity can miss a necessary condition. Conversely, replacing the equality by a lower bound loses information that can exclude a whole factor count.

== Earlier benchmarks
<earlier-benchmarks>
#link(<references>)[Borwein and coauthors] developed the compatible-prime method. In 2013 Borwein, Maitland and Skerritt obtained $K gt.eq 4771$. #link("https://mathdiscoveries.org/results/giuga")[Hughes, edition 7] gives $K gt.eq 8138$ and a set of that size passing seven relaxed tests. #link("https://arxiv.org/pdf/2612.08266v1")[Grau and Sánchez Galán] give $P > 721282$. We use methods from these works and the #link("https://hexagonmath.org/pdf/2612.00263v1")[Hexagon manuscript]. Their reported numerical bounds are comparison points. Neither theorem assumes them, and we make no claim of historical priority.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 2. From a power sum to a set of primes
<local>
Throughout, $n$ is a composite solution of (1). A set of primes is #strong[normal] if no member divides another member minus one. For example, a normal set containing $3$ cannot contain $7$.

== Local conditions
<local-conditions>
Fix $p divides n$ prime. Add the term $a = 0$ and divide the resulting range into $n \/ p$ complete blocks modulo $p$. In the cyclic group of nonzero residues, a generator $u$ gives a geometric sum with ratio $u^(n - 1)$. The sum vanishes unless $p - 1 divides n - 1$, in which case every term is $1$ and the block sums to $- 1$ modulo $p$. The residue in (1) is nonzero, so

$ p - 1 divides n - 1 \, #h(2em) n \/ p equiv 1 med \( mod med p \) . #h(1.7em) \( 2 \) $

The second condition excludes $p^2 divides n$. Thus $n$ is squarefree and $n = product_(p in S) p$. If $n$ were even, it would have an odd prime divisor whose even predecessor divided the odd integer $n - 1$. Also, $p divides q - 1$ for $p \, q in S$ would force $p$ to divide both $n$ and $n - 1$. Hence $S$ is a normal set of odd primes. Conversely, (2) for every prime divisor implies (1) by the same block sum and the Chinese remainder theorem.

== Two global identities
<two-global-identities>
For each $p in S$, only one term of $sum_(q in S) n \/ q$ survives modulo $p$, and it equals $1$ there. The sum exceeds $1$ since $n$ is composite. Squarefreeness therefore gives a positive integer $v$ with

$ sum_(p in S) n / p = v n + 1 \, #h(2em) sum_(p in S) 1 / p = v + 1 / n > 1 . #h(1.7em) \( 3 \) $

We also need the congruence attributed to Mavrotheris in #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Giuga/UnconditionalAndDigits.lean#L207")[Hughes's formalization]. Let $b$ count primes in $S$ congruent to $3$ modulo $4$. Each Legendre symbol $(frac(n \/ p, p))$ equals $1$. Pairing the symbols in their product by quadratic reciprocity gives $\( - 1 \)^(binom(b, 2)) = 1$.

Expand $n = product_(p in S) \( 1 + \( p - 1 \) \)$ modulo $8$. The terms of degree at least three vanish. The quadratic terms sum to $4 binom(b, 2) equiv 0$. Thus $n equiv 1 + sum_(p in S) \( p - 1 \)$. Multiplying the first identity in (3) by $n$ and using that every odd square is $1$ modulo $8$ yields $sum_(p in S) p equiv v + n$. Subtraction gives

$ K equiv v + 1 med \( mod med 8 \) . #h(1.7em) \( 4 \) $
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 3. Which small primes must occur?
<prefix>
Suppose for contradiction that $K < 8146$. We first force $5 \, 7 \, 13$ into $S$. The same elementary observation will later control a much larger weighted graph.

== A bound from incompatible pairs
<a-bound-from-incompatible-pairs>
Take a finite pool of possible primes with nonnegative weights $w \( p \)$. Join $p < q$ only when $p divides q - 1$. Assign each edge a nonnegative amount so that the incident amounts at each vertex sum to at most its weight. A normal selection omits at least one endpoint of every edge. Charge each edge to one omitted endpoint. The total charged there cannot exceed that endpoint's weight. Consequently,

$ sum_(p med upright("selected")) w \( p \) lt.eq sum_(p med upright("in pool")) w \( p \) - sum_e a_e . #h(1.7em) \( 5 \) $

For instance, weights $8 \, 3 \, 4$ at $3 \, 7 \, 13$ allow amounts $3 \, 4$ on the two edges from $3$. A selection can take $3$ alone or the other two, so the bound $15 - 7 = 8$ is sharp.

== The four excluded cases
<the-four-excluded-cases>
Let $S_0$ be the primes of $S$ below $x_0$, and $S_1 = S \\ S_0$. Put $J = 10^5$ and $m_0 = floor.l J \( 1 - sum_(p in S_0) 1 \/ p \) floor.r$. For a cutoff $x_1$ use all primes $x_0 lt.eq p < x_1$ compatible with $S_0$, with weight $ceil.l x_1 J \/ p ceil.r - J$. Call the right side of (5) $Phi$. Each prime of $S_1$ at or above $x_1$ contributes at most $J$ to $x_1 J sum_(p in S_1) 1 \/ p$. From (3),

$ x_1 m_0 < x_1 J sum_(p in S_1) 1 / p lt.eq J abs(S_1) + Phi . $

#figure(
  align(center)[#table(
    columns: 7,
    align: (left,right,right,right,right,right,right,),
    table.header([$S_0$], [$x_0$], [$x_1$], [$m_0$], [Edges], [$Phi$], [Minimum $K$],),
    [${ 3 }$], [5], [92,000], [66,666], [2,608], [5,224,792,108], [9,086],
    [$diameter$], [7], [87,000], [100,000], [6,356], [7,790,291,032], [9,098],
    [${ 5 }$], [13], [68,000], [80,000], [2,816], [4,527,661,514], [9,125],
    [${ 5 \, 7 }$], [17], [97,000], [65,714], [2,910], [5,462,399,893], [9,121],
  )]
  , kind: table
  )

The last column is $abs(S_0) + floor.l \( x_1 m_0 - Phi \) \/ J floor.r + 1$. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Giuga")[four edge lists] and #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Prefix.lean")[prefix proof] check these cases. They exhaust the alternatives to $5 \, 7 \, 13 in S$. Indeed, first decide $3$, then $5$, then $7$, then $13$. Once $5$ occurs, $11$ is forbidden. We call ${ 5 \, 7 \, 13 }$ the #strong[core].
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 4. The cost of changing the reference set
<count>
Set $B = 321053$, $L = 10^12$, $Y = 10^8$ and $w \( p \) = max \( 0 \, ceil.l L B \/ p ceil.r - L \)$. Let $t$ count factors above $Y$. By (3), $L B v < sum_(p in S) L B \/ p$. Each prime contributes at most $L + w \( p \)$, and for $p > Y$ it contributes less than $0.004 L$. Hence

$ L B v + 996000000000 thin t < L K + sum_(p in S) w \( p \) . #h(1.7em) \( 6 \) $

== The reference set and its unused weights
<the-reference-set-and-its-unused-weights>
Scan the primes from $5$ through $B$ in increasing order. Retain $q$ if no retained $p$ divides $q - 1$. The resulting set $G$ starts with $5 \, 7 \, 13 \, 17 \, 19$ and ends at $B$. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/check_second.py")[integer calculation] gives

$ abs(G) = 8135 \, #h(2em) W = sum_(p in G) w \( p \) = 312918294888153685 . $

There are 7,725 primes $q > 13$ through $B$ outside $G$ compatible with the core. Assign their weights to incompatible members of $G$. Give each $p in G$ capacity $w \( p \)$. Visit $p > 13$ in increasing order, moving $23$ to the end. For each $p$ visit eligible outside primes $q = 1 + 2 j p$ in increasing order. Transfer the smaller of the remaining capacity and the unpaid weight. Every outside balance reaches zero.

Write $r_p$ for the unused capacity at $p$ and $s = abs(G \\ S)$. A selected outside prime receives transfers only from absent reference primes. Since a present reference prime uses its own weight, the total is at most $W - sum_(p in G \\ S) r_p$. For any $a gt.eq 0$, it follows that

$ sum_(p in S) w \( p \) + a s lt.eq W + sum_(p in G) max \( 0 \, a - r_p \) . #h(1.7em) \( 7 \) $

== One inequality for all four cases
<one-inequality-for-all-four-cases>
With $a = 0$, (6) and (7) give $K > B v - W \/ L$. Since $K < 8146$, we have $v = 1$ and $K gt.eq 8135$. Now (4) leaves only $K = 8138$. At $a = 8607879666$ the sum of shortfalls in (7) is $288353282935$. Substitution gives

$ a s + 996000000000 thin t < 3583241436620 . $

As $115 a lt.eq 996000000000$ and $417 a > 3583241436620$, we conclude

$ s + 115 t lt.eq 416 \, #h(2em) t lt.eq 3 . #h(1.7em) \( 8 \) $
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 5. Why 8,138 factors cannot work
<approx>
Equation (8) limits how many reference primes may be replaced. It does not cap the size of the replacements. The missing ingredient is the tiny discrepancy $1 \/ n$ in (3). To use it, define

$ g = product_(p in G) p \, #h(2em) Delta = sum_(p in G) g / p - g \, #h(2em) epsilon.alt = Delta / g . $

Thus the reciprocal sum of $G$ is $1 + epsilon.alt$. Direct integer arithmetic gives $10^40732 < g < 10^40733$ and $0 < Delta < g$. For each $p in G$ we have $Delta equiv g \/ p equiv.not 0 med \( mod med p \)$, so $gcd \( g \, Delta \) = 1$. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-8146/expected.txt")[Euclidean calculation] takes 78,844 divisions, with largest quotient $1 \, 088 \, 728$.

== An approximation lemma
<an-approximation-lemma>
Write $norm(x)$ for the distance from $x$ to the nearest integer. Suppose $0 < a < d$ are coprime integers and every quotient in the Euclidean algorithm for $d \, a$ is at most $q_max$. For $1 lt.eq z < d$ and $C > 4 \( q_max + 1 \)$,

$ lr(‖frac(z a, d)‖) > frac(1, C z) . #h(1.7em) \( 9 \) $

#strong[Proof.] If $2 z gt.eq d$, coprimality gives distance at least $1 \/ d$. Otherwise, in the ordinary continued fraction for $a \/ d$, take the first convergent $h \/ b$ with $b > 2 z$. It exists since the final denominator is $d$. The denominator recurrence gives $b lt.eq 2 z \( q_max + 1 \)$. The convergent error is at most $1 \/ b^2$, even at the exact final convergent.

For any integer $j$, the integer $z h - j b$ is nonzero since $gcd \( h \, b \) = 1$ and $0 < z < b$. The triangle inequality now gives

$ lr(|frac(z a, d) - j|) gt.eq 1 / b - z / b^2 > frac(1, 2 b) gt.eq frac(1, 4 z \( q_max + 1 \)) . $

This proves (9). In particular $C = 10^7$ works for $epsilon.alt$.

== The role of the denominator
<the-role-of-the-denominator>
An omission of $p$ subtracts $1 \/ p$ from the reference sum. An addition of $q$ adds $1 \/ q$. Multiply the net change by the product of the primes changed so far and the result is an integer. The remaining discrepancy must therefore account for the distance in (9). If every remaining prime were enormous, their reciprocals would be too small to do so. We next quantify that observation.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 5.1. Completing the reciprocal sum
<completion>
Let $cal(M) = G \\ S$ and $m = product_(p in cal(M)) p$. Initially let $A$ contain the additions in $S \\ G$ up to $Y$, and let $R$ contain those above $Y$. We will move one prime at a time from $R$ into $A$. At every stage put $u = product_(p in A) p$ and $z = m u$. Empty products are one. Since $v = 1$, subtracting the reciprocal sums gives

$ eta = sum_(p in cal(M)) 1 / p - sum_(p in A) 1 / p - epsilon.alt = sum_(q in R) 1 / q - 1 / n . #h(1.7em) \( 10 \) $

Multiplying the first two sums by $z$ clears their denominators. For $z < g$, (9) yields $z abs(eta) gt.eq ‖z epsilon.alt‖ > 1 \/ \( 10^7 z \)$.

#strong[If primes remain], take $q = min R$. Then $0 < eta < 3 \/ q$, because $q < n$ and at most three terms remain. Thus $q < 3 dot.op 10^7 z^2$. Moving $q$ into $A$ changes $z$ to $z' = z q$, so $10^4 z' lt.eq \( 10^4 z \)^3$.

#strong[At the last step], $R$ is empty, $eta = - 1 \/ n$ and $n = g u \/ m$. Therefore $z abs(eta) = m^2 \/ g$, giving $g < 10^7 m^2 z$ if $z < g$. Induction on the number of remaining primes gives at every stage

$ g lt.eq 10^7 m^2 \( 10^4 z \)^(3^(abs(R))) . #h(1.7em) \( 11 \) $

Indeed, the last step proves the base case and the cubic inequality proves the induction step. If $z gt.eq g$ at any stage, (11) already holds there. We never apply (9) outside its range.

== The contradiction
<the-contradiction>
Initially $abs(R) = t$ and $abs(A) + t = s + 3$ since $8138 - 8135 = 3$. Hence $m lt.eq 10^(6 s)$ and $10^4 z lt.eq 10^(14 s + 28)$. Equation (11) bounds $g$ by $10^(e \( s \, t \))$ with $e \( s \, t \) = 7 + 12 s + \( 14 s + 28 \) 3^t$. Each column uses the largest $s$ allowed by (8).

#figure(
  align(center)[#table(
    columns: 5,
    align: (left,right,right,right,right,),
    table.header([Number $t$ above $10^8$], [0], [1], [2], [3],),
    [Maximum omissions $s$], [416], [301], [186], [71],
    [Maximum exponent $e \( s \, t \)$], [10,851], [16,345], [25,927], [28,453],
  )]
  , kind: table
  )

This gives $g lt.eq 10^28453$, contradicting $g > 10^40732$. Thus $K gt.eq 8146$, proving the first assertion of Theorem 1.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 6. When a small prime is missing
<tail>
We now start afresh from (2) and (3), with no restriction on $K$. Write $Q = 740000$, $L_0 = { p in S : p lt.eq Q }$ and $T = S \\ L_0$. For any positive integer $a$, set $f_a \( p \) = ceil.l a \/ p ceil.r$. The observation that converts a reciprocal bound into a count is

$ Q sum_(p in L_0) f_a \( p \) lt.eq k a quad arrow.r.double quad Q < k + abs(T) . #h(1.7em) \( 12 \) $

Indeed, the low primes contribute at most $k \/ Q$ to the reciprocal sum and each remaining prime contributes at most $1 \/ Q$. Their sum is strictly greater than one.

== Six cases cover every missing core prime
<six-cases-cover-every-missing-core-prime>
Take $a = 10^12$. For each row below, include the required primes, delete the forbidden ones and remove primes incompatible with a required prime. Work only with odd primes through $Q$. Partition the remaining optional primes into groups as follows.

Take the smallest unassigned prime $p$ as a center. Scan unassigned primes $q = 1 + 2 j p$ in increasing order. Add $q$ to the group whenever its weight fits within the remaining amount $f_a \( p \)$ after earlier additions. Repeat with the next center. A normal selection takes the center or a subset of its neighbors. Either way its weight is at most $f_a \( p \)$. The last column adds the center weights to those of the required primes.

#figure(
  align(center)[#table(
    columns: 3,
    align: (left,left,right,),
    table.header([Required], [Forbidden], [Upper bound on $sum_(p in L_0) f_a \( p \)$],),
    [$3$], [None], [999,413,908,787],
    [$5$], [$3 \, 7$], [979,765,942,488],
    [$5 \, 7$], [$3 \, 13$], [990,498,168,486],
    [$7$], [$3 \, 5 \, 11$], [973,270,800,996],
    [$7 \, 11$], [$3 \, 5$], [992,434,331,946],
    [None], [$3 \, 5 \, 7$], [998,925,428,173],
  )]
  , kind: table
  )

The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondPrimeStars.lean")[six certificates] give $Q dot.op 999413908787 lt.eq 739567 a$. Thus (12) forces $abs(T) gt.eq 434$. But the open interval $\( 740000 \, 746231 \)$ contains only 433 possible primes. Of its 3,115 odd integers, exactly 433 are coprime to the product of the odd integers from 3 through 863. Every prime there passes this #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondWindow.lean")[sieve]. Therefore $P gt.eq 746231$, proving Theorem 2.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 7. A short interval with only six choices
<window>
Suppose now that $P < 740189$. Theorem 2 forces $5 \, 7 \, 13$ to divide $n$. Thus every member of $T$ lies strictly between $740000$ and $740189$ and is compatible with every core prime.

== A finite upper bound
<a-finite-upper-bound>
There are 94 odd positions $740001 + 2 i$, $0 lt.eq i < 94$. Remove the 34 positions congruent to $1$ modulo at least one of $5 \, 7 \, 13$. Among the rest, remove multiples of any integer in the following list.

$ 3 \, med 5 \, med 7 \, med 11 \, med 13 \, med 19 \, med 31 \, med 41 \, med 67 \, med 73 \, med 107 \, med 127 \, med 223 \, med 307 \, med 499 \, med 643 \, med 659 . $

This removes 54 more positions. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondPrimeWindow.lean")[six survivors] are

$ 740023 \, quad 740053 \, quad 740059 \, quad 740087 \, quad 740099 \, quad 740123 . $

#windowplot

Only inclusion matters. Even if a survivor were composite, this would still be a valid upper bound. Distinctness and the product of the six numbers give

$ abs(T) lt.eq 6 \, #h(2em) product_(q in T) q lt.eq 164305037735108302080504317756955479 < 2^117 . #h(1.7em) \( 13 \) $

== The lower bound we need
<the-lower-bound-we-need>
To contradict (13) we will prove the premise of (12) with $k = 739991$. It gives $abs(T) > 9$. The key is to use the product bound at the same time as the reciprocal sum. In the rest of the proof all logarithms are to base two. Squarefreeness gives

$ log n = sum_(p in L_0) log p + sum_(q in T) log q < sum_(p in L_0) log p + 117 . #h(1.7em) \( 14 \) $

The next two sections derive three inequalities that restrict the same set $L_0$. One uses many congruences at once. The other two use divisibility of polynomial values. Each inequality assigns nonnegative quantities to the selected primes. We call these quantities #strong[credits] because they will offset part of the reciprocal weights in the final sum.

#link(<graph>)[Section 10] combines the three inequalities. A reader interested first in the deduction can go directly there and return to check how each credit is justified.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 8. Combining the local congruences
<crt>
Fix a nonempty finite set $cal(P)$ of primes. Write $gamma = product_(p in cal(P)) p$ and $delta = sum_(p in cal(P)) gamma \/ p$. Choose an integer $ell gt.eq 2$ coprime to $gamma$. Put $M = gamma^2 ell$ and $N = gamma ell$. The Chinese remainder theorem determines $0 < c < N$ by

$ c delta equiv 1 med \( mod med gamma \) \, #h(2em) c gamma equiv 1 med \( mod med ell \) . $

The inverses exist because $delta equiv gamma \/ p equiv.not 0 med \( mod med p \)$ for $p in cal(P)$. In particular $gcd \( c \, N \) = 1$. At each $p in cal(P)$, $c \( gamma \/ p \) equiv 1 med \( mod med p \)$, so $gamma c equiv p med \( mod med p^2 \)$.

== Keeping only the congruences that apply
<keeping-only-the-congruences-that-apply>
Let $lambda = "lcm"_(p in S) \( p - 1 \)$. Some primes of $cal(P)$ may be absent from $S$. Define

$ E = (product_(p in cal(P) ∩ S) p)^2 gcd \( ell \, lambda \) \, #h(2em) tau = M \/ E . $

By (2), $n equiv p med \( mod med p^2 \)$ at every selected $p$ and $n equiv 1 med \( mod med lambda \)$. Thus $E$ divides both $M$ and $n - gamma c$, giving $tau n \/ M equiv tau c \/ N$ modulo $1$.

Among the twenty #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Systems.lean")[systems] the largest Euclidean quotient for $N \, c$ is $q_max = 47 \, 438 \, 781$. Thus $2^32 > 4 \( q_max + 1 \)$ in (9). If $tau < N$, then $tau n \/ M gt.eq ‖tau c \/ N‖ > 1 \/ \( 2^32 tau \)$. If $tau gt.eq N$, then $M \/ tau^2 lt.eq 1 \/ ell < n$. Both cases give $E^2 < 2^32 M n$, or

$ 2 log E < log n + log M + 32 . #h(1.7em) \( 15 \) $

== Weighted combinations
<weighted-combinations>
Each of two data sets contains ten such systems, with weights $j = 1 \, 2 \, 4 \, dots.h \, 512$ summing to $J_(*) = 1023$. Let $"bits" \( m \) = 1 + floor.l log m floor.r$ for $m > 0$. Put $B_(*) = sum_j j \( "bits" \( M_j \) + 32 \)$. Multiplying (15) by $j$ and adding yields

$ 2 sum_j j log E_j lt.eq J_(*) log n + B_(*) . $

For a concrete example, in the high design the system of weight $512$ uses 16,513 primes. Its modulus $M$ has 622,177 bits. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-740000/expected.txt")[full table of systems] records these sizes, the division counts and the largest quotients. We must now express the left side in terms of individual primes without counting the same condition twice.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 8.1. Assigning the congruence credits
<layers>
A prime $p$ occurring in a system's $cal(P)_j$ contributes $2 log p$ to $log E_j$ whenever $p divides n$. The second part of $E_j$ is less direct. Several selected primes can make the same prime power divide $lambda$, but that power is available only once.

== Counting a predecessor contribution once
<counting-a-predecessor-contribution-once>
For each prime power $r^k divides ell_j$, regard the $k$th copy of $r$ as contributing $log r$ if $r^k divides lambda$. For example, if both $p - 1$ and $q - 1$ are divisible by $8$, they jointly guarantee three copies of $2$ in the least common multiple. Adding both guarantees separately would give six.

Write $F = 65536$, $W_(*) = 10000$, $D = F J_(*) W_(*)$ and $b_r = floor.l F log r floor.r$. For each $r^k$ the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Funding.lean")[allocation tables] provide nonnegative integers $a_(r^k \, p)$, allowed to be nonzero only if $r^k divides p - 1$. They satisfy

$ sum_p a_(r^k \, p) lt.eq W_(*) sum_(j : med r^k divides ell_j) j . #h(1.7em) \( 16 \) $

If none of the selected primes triggers the condition, its allocated sum over $L_0$ is zero. Otherwise the entire right side is available, even if several primes trigger it. The integer assigned to a prime $p$ satisfies

$ z_p lt.eq 2 W_(*) b_p sum_(j : med p in cal(P)_j) j + sum_(r^k) b_r a_(r^k \, p) . $

Summing over $L_0$ gives $sum z_p lt.eq F W_(*) sum_j j log E_j$. The weighted form of (15) now yields

$ 2 sum_(p in L_0) z_p lt.eq K_(*) + D log n \, #h(2em) K_(*) = F W_(*) B_(*) . #h(1.7em) \( 17 \) $

== Two sets of inputs
<two-sets-of-inputs>
The split point is $X = 10^65319$. The small design uses $B_(*) = 515608396$, and the high design uses $B_(*) = 624888203$. We use the first when $n lt.eq X$ and the second when $n gt.eq X$. Both alternatives are covered, including equality. In particular, we have not assumed an external lower bound on $n$.

The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SystemCheck.lean")[archived system checks] verify the residues and Euclidean divisions. #link(<upgrade>)[Appendix B.4] gives the kernel proof. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Average.lean")[aggregation proof] passes from individual systems to (17) using integer powers, so the proof does not depend on floating-point estimates.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 9. Two polynomial inequalities
<poly>
The other two credits come from degree-ten integer polynomials $F_0 \, F_1$ of Grau Ribas and Sánchez Galán. Their #link("https://doi.org/10.5281/zenodo.24840798")[coefficient and rule files] are preserved in the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-740000/verify_740000.py")[integer verifier]. We give the checks that make those data sufficient. No assumption about how the polynomials were discovered is needed.

== Divisibility from a shifted polynomial
<divisibility-from-a-shifted-polynomial>
Fix $i in { 0 \, 1 }$. Write $F_i \( a + Z \) = sum_(j = 0)^10 c_j Z^j$. If a prime $r$ satisfies $r^(s \( k - j \)) divides c_j$ for every $j < k$, then

$ n equiv a med \( mod med r^s \) quad arrow.r.double quad r^(s k) divides F_i \( n \) . #h(1.7em) \( 18 \) $

Indeed $Z = n - a$ supplies a factor $r^(s j)$ in each term. For $j < k$ the coefficient supplies the difference. For $j gt.eq k$ the power of $Z$ suffices.

A rule with base $r$ may use $\( a \, s \, k \) = \( r \, 2 \, b \)$ if $r in S$, or $\( 1 \, e \, b' \)$ if $q in S$ and $r^e divides q - 1$, with $e gt.eq 1$. Both substitutions follow from (2). The corresponding contributions are $2 b log r$ and $e b' log r$. They cannot both occur, since $r divides q - 1$ excludes $r \, q in S$. The tables use distinct prime bases within each polynomial. Their guaranteed powers therefore multiply.

== Why the polynomial values are nonzero
<why-the-polynomial-values-are-nonzero>
For $F_0$ use $p = 61$, and for $F_1$ use $p = 127$. In each case the only root modulo $p$ is $1$. Every coefficient of $F_i \( 1 + p Z \)$ is divisible by $p^10$, and the quotient polynomial has no root modulo $p$. An integer root would give a root of that quotient. These #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondRoots.lean")[two residue checks per polynomial] require $2 \( 61 + 127 \) = 376$ evaluations. Thus the product in (18), accumulated over the applicable bases, is at most $abs(F_i \( n \))$.

== Bounding the size
<bounding-the-size>
Write $F_i \( x \) = sum_j c_(i j) x^j$. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Heights.lean")[height checks] give $sum_j abs(c_(i j)) X^j < 2^(H_i)$ with $H_0 = 2312805$, $H_1 = 2331733$ and $floor.l log X floor.r = 216985$. Set $d_(*) = 0$ below the split and $d_(*) = 10$ above it. For $n gt.eq X$ divide by $n^10$ and use that $n^(j - 10)$ is nonincreasing. For $n lt.eq X$ use the triangle inequality directly. In either case,

$ log abs(F_i \( n \)) lt.eq H_i - 216985 d_(*) + d_(*) log n . #h(1.7em) \( 19 \) $
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 10. The graph forces ten large factors
<graph>
Use the pool of 34,117 odd primes through $Q$ compatible with $5 \, 7 \, 13$, including the three primes themselves. It contains $L_0$. With $D = 65536 dot.op 1023 dot.op 10000$, set $U = 10^16 D$ and $h_i = D \( H_i - 216985 d_(*) \)$.

The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphChecks.lean")[graph checks] verify the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphSmallData.lean")[small] and #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphHighData.lean")[high] tables. Both give nonnegative integers $u_p \, x_p \, y_p \, z_p$ at each vertex. Here $u_p gt.eq D log p$. The values $x_p \, y_p$ are lower bounds for the polynomial contributions of §9 in units of $1 \/ D$ of a bit, and $z_p$ is from §8.1. Thus over $L_0$,

$ sum x_p lt.eq h_0 + d_(*) D log n \, #h(2em) sum y_p lt.eq h_1 + d_(*) D log n \, $

$ 2 sum z_p lt.eq K_(*) + D log n . #h(1.7em) \( 20 \) $

Lower bounds on credited logarithms and upper bounds on charged logarithms are essential here. The finite checks use integer comparisons of powers of two. For instance $p^D lt.eq 2^(u_p)$ certifies the upper bound directly.

== What the graph certifies
<what-the-graph-certifies>
Take nonnegative integer multipliers $alpha \, beta \, mu$ and put

$ theta = mu + d_(*) \( alpha + beta \) \, #h(2em) C_(*) = mu K_(*) + alpha h_0 + beta h_1 . $

Each edge $e$ joins an incompatible pair and has a nonnegative weight $w_e$. Each vertex has a nonnegative remainder $s_p$. The certificates check at each vertex

$ 2 \( f_U \( p \) + theta u_p \) lt.eq 2 \( alpha x_p + beta y_p + 2 mu z_p \) + s_p + sum_(e ∋ p) w_e . #h(1.7em) \( 21 \) $

They also check $2 C_(*) + sum_(upright("pool")) s_p + sum_e w_e lt.eq N_(*)$. Summing (21) over $L_0$ counts each edge at most once by normality. By (20) the three weighted credits together contribute at most $C_(*) + theta D log n$ before doubling. Consequently

$ 2 sum_(p in L_0) f_U \( p \) lt.eq N_(*) + 2 theta (D log n - sum_(p in L_0) u_p) . $

By (14) the expression in parentheses is at most $117 D$. All the dependence on the unknown size of $n$ has disappeared. We obtain

$ 2 sum_(p in L_0) f_U \( p \) lt.eq N_(*) + 234 theta D . #h(1.7em) \( 22 \) $
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 10.1. Evaluating the two bounds
<arithmetic>
Here are the integers needed to finish the proof. The first table uses the normalization of #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Product.lean")[the Lean development]. The multipliers act on scaled integer credits. They should not be divided by the denominator in the earlier unscaled formulation.

#figure(
  align(center)[#table(
    columns: 3,
    align: (left,right,right,),
    table.header([Parameter], [Small design, $n lt.eq X$], [High design, $n gt.eq X$],),
    [$d_(*)$], [0], [10],
    [$alpha$], [176,118,353], [117,395,258],
    [$beta$], [0], [50,094,732],
    [$mu$], [81,577,077], [629,993,662],
    [$theta$], [81,577,077], [2,304,893,562],
    [$B_(*)$], [515,608,396], [624,888,203],
  )]
  , kind: table
  )

For clarity the next table gives the exact numerators without grouping digits. Both rows have denominator $2 U = 13408665600000000000000000000$.

#figure(
  align(center)[#table(
    columns: (15%,42.5%,42.5%),
    align: (left,right,right,),
    table.header([Design], [$N_(*)$], [$N_(*) + 234 theta D$],),
    [Small], [13407034777034876480536220160], [13407047574959906066415260160],
    [High], [13408129933023418621100648182], [13408491527923511096246888182],
  )]
  , kind: table
  )

Multiply the last column by $Q$, divide by $2 U$ and round up. The results are $739911$ and $739991$, respectively. In either case (22) gives

$ Q sum_(p in L_0) f_U \( p \) lt.eq 739991 U . $

Applying (12) proves $740000 < 739991 + abs(T)$. Thus at least ten distinct prime factors must lie above $740000$ under the assumed cutoff. The six-element list in (13) cannot contain them.

#quote(block: true)[
#strong[Conclusion.] The assumption $P < 740189$ is impossible. Together with §5.1 this proves Theorem 1. Section 6 already established Theorem 2 without any upper bound on $P$.
]

The inference of ten factors depends on the product estimate in (13). A single much larger prime can invalidate that estimate. This argument therefore gives no unconditional assertion that every solution has ten prime factors above $740000$.
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= 11. What the two formal proofs establish
<comparison>
The archive contains #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Bounds.lean")[a first derivation] and #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondBounds.lean")[a second derivation]. Sections 2--10 follow the second derivation. #link(<firstcount>)[Section 11.1] and #link(<firstprime>)[§11.2] present the first. The two routes share the power-sum reduction, several lemmas and numerical data. Agreement checks the deductions from those inputs. It does not provide two independent sources for the inputs.

== Two ways to exclude 8,138
<two-ways-to-exclude-8138>
The first proof bounds the sum of the smallest unused capacities at four ranks. With $t = 0 \, 1 \, 2 \, 3$ it allows $224 \, 189 \, 149 \, 69$ omissions respectively. It sorts the large additions and tracks an integer numerator as each prime is added.

The second proof uses just the one price in (7). Its corresponding limits are $416 \, 301 \, 186 \, 71$. The weaker estimates suffice because (11) still puts the product far below its actual size. This explains why one derivation permits 69 omissions in the last case and the other permits 71.

== Two ways to reach 740,189
<two-ways-to-reach-740189>
For the core case the first proof establishes that the product of the prime factors above $740000$ exceeds $10^41$. The six possible factors in §7 have product below that threshold. The second proof puts their sharper 117-bit bound directly into the weighted inequalities and obtains the contradiction $10 lt.eq abs(T) lt.eq 6$.

#figure(
  align(center)[#table(
    columns: (25%, 25%, 25%, 25%),
    align: (left,left,left,left,),
    table.header([Conclusion], [First (archive)], [Second (archive)], [This edition],),
    [$K gt.eq 8146$], [Standard axioms], [Standard axioms], [Standard axioms],
    [$P gt.eq 740189$], [24 compiled checks], [20 compiled checks], [Standard axioms],
    [Theorem 2], [Not included], [Standard axioms], [Standard axioms],
  )]
  , kind: table
  )

The standard axioms are propositional extensionality, classical choice and soundness of quotients. The archived proofs use Lean's `native_decide` for the compiled checks, which rely on the compiler and runtime. The second route removes four such dependencies. The #link(<upgrade>)[strengthened proof] removes the remaining 20 from Theorem 1.

The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/CompareProofs.lean")[comparison program] checks the precise hypotheses and conclusions, including how variables are bound. An isolated import test rejects a dependency of the second proof on the first proof's final theorems. Neither combined result depends on an unfinished proof placeholder. See #link(<walkthrough>)[one worked row] and the #link(<certificates>)[archived compiled checks].
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 11.1. Four thresholds and an integer recurrence
<firstcount>
Retain $K = 8138$, $v = 1$ and the notation of §§4--5. Write $rho = sum_(p in G \\ S) r_p$ and $Psi \( a \) = sum_(p in G) max \( 0 \, a - r_p \)$. The allocation bound before (7) and the strict inequality (6) give

$ rho + 996000000000 thin t < 3294888153685 < 3295000000000 . $

If $s gt.eq b$, summing $r_p gt.eq a - max \( 0 \, a - r_p \)$ over the omissions gives $rho gt.eq b a - Psi \( a \)$. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Count.lean")[four threshold checks] give the following bounds. Each exceeds the remaining allowance for its row, forcing $s < b$. For example, when $t = 3$ the relaxed allowance is $307000000000$. The last row rules out 70 omissions, leaving at most 69.

#figure(
  align(center)[#table(
    columns: 4,
    align: (right,right,right,right,),
    table.header([$t$], [$b$], [Threshold $a$], [Lower bound on $b a - Psi \( a \)$],),
    [0], [225], [33,511,136,579], [3,448,839,149,974],
    [1], [190], [26,591,033,361], [2,405,133,123,298],
    [2], [150], [20,794,053,029], [1,444,283,254,780],
    [3], [70], [8,607,879,666], [314,198,293,685],
  )]
  , kind: table
  )

== Keeping the numerator integral
<keeping-the-numerator-integral>
Use $cal(M) \, m \, A \, R \, z$ from §5.1. Put $j = z \( sum_(p in cal(M)) 1 \/ p - sum_(p in A) 1 \/ p \)$, an integer. Writing $V_R = product_(q in R) q$ gives $n = g z V_R \/ m^2$. Clearing denominators in (10) gives

$ \( j g - z Delta \) V_R + m^2 = z g sum_(q in R) V_R \/ q . $

Process $R$ in increasing order. Removing its first prime $q$ replaces $\( z \, j \)$ by $\( z q \, j q - z \)$. While $R$ is nonempty, $q abs(j g - z Delta) lt.eq 3 z g$ by (10). For $z < g$, (9) gives $g < 10^7 z abs(j g - z Delta)$, hence $z q lt.eq 10^8 z^3$. When $R$ is empty, the cleared identity gives $abs(j g - z Delta) = m^2$.

Initially $m lt.eq 10^(6 b)$ and $z lt.eq 10^(14 b + 24)$ since at most $b + 3$ small primes were added. Starting at $e_0 = 14 b + 24$, the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Recurrence.lean")[recurrence] $e_(i + 1) = 3 e_i + 8$ bounds $z$ by $10^(e_i)$ after $i$ steps. The four values of $7 + 12 b + e_t$ are $5881 \, 10347 \, 20955 \, 28059$. Since $e_i lt.eq e_t < 40732$, induction gives $z < 10^40732 < g$ at each step, justifying (9). Its final use gives $g < 10^(7 + 12 b + e_t)$, a contradiction.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 11.2. A product bound before the interval test
<firstprime>
Set $Q = 740000$, $T = { q in S : q > Q }$ and $V_T = product_(q in T) q$. Suppose first that $5 \, 7 \, 13$ all divide $n$. We show $V_T > 10^41$ without assuming an upper bound on $P$.

If $V_T lt.eq 10^41$, then $abs(T) lt.eq 6$ because $Q^7 > 10^41$. Also $V_T < 2^137$. Thus the factors in $T$ contribute at most $6 \/ Q$ to the reciprocal sum and less than 137 to $log n$. The second estimate replaces 117 in (14).

== Accounting for the extra twenty bits
<accounting-for-the-extra-twenty-bits>
The proof uses the same congruence and polynomial inequalities as §§8--10. To justify nonvanishing it #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/NoRoots.lean")[checks every residue] modulo $2000081$ for $F_0$ and modulo $2000029$ for $F_1$. Neither scan finds a root. An integer root would reduce to a root in the corresponding scan.

With the parameters of §10.1, the graph estimate immediately before (22) now gives

$ 2 sum_(p in L_0) f_U \( p \) lt.eq N_(*) + 274 theta D . $

Multiplying the right side by $Q \/ \( 2 U \)$ and rounding up gives $739911$ for $n lt.eq X$ and $739994$ for $n gt.eq X$. In both cases the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Product.lean")[product argument] yields

$ sum_(p in S) 1 / p lt.eq 739994 / 740000 + 6 / 740000 = 1 . $

This contradicts (3) and proves the product bound.

== Returning to the interval
<returning-to-the-interval>
Now assume $P < 740189$. #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Interval.lean")[Trial division] leaves fourteen candidates in $\( 740000 \, 740189 \)$. With the core present, normality leaves the six in §7. Hence $V_T lt.eq 740188^6 < 10^41$, contradicting the bound just proved.

If a core prime is missing, the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Other.lean")[six cases] of §6 already bound the low reciprocal sum by $999500000000 \/ 10^12$. Even allowing all fourteen candidates gives at most $0.9995 + 14 \/ 740000 < 1$, again contradicting (3). This proves $P gt.eq 740189$ in every case.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= 11.3. What changes from earlier work
<contribution>
== Ruling out the last possible count
<ruling-out-the-last-possible-count>
#link("https://mathdiscoveries.org/results/giuga")[Hughes's seventh edition] gives a set of 8,138 primes satisfying seven relaxed tests. This shows a limit of those tests. It does not produce a composite satisfying (1). For a hypothetical solution with $K < 8146$, §4 forces $v = 1$ and $8135 lt.eq K < 8146$. By (4), $K equiv 2 med \( mod med 8 \)$. Exactly one count remains, namely 8,138.

The #link("https://hexagonmath.org/2612.00263v1")[Hexagon manuscript] already bounds changes to a reference set by weighted allocations and uses Euclidean division. #link("https://arxiv.org/pdf/2612.08266v1#page=28")[Grau and Sánchez Galán, §S6.2], use continued fractions with a cubic recurrence. Their requirement of seven primes outside a particular set of 12,090 primes cannot simply be added to Hughes's count. His example already contains #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/priority-check/hughes-output.txt")[133 primes outside that set].

Here the joint inequality $s + 115 t lt.eq 416$ links omissions to the number of additions above $10^8$. We absorb smaller additions into the initial denominator, so the recurrence runs at most three times. This excludes the remaining count using (3). The step from 8,138 to 8,146 then follows from the residue restriction.

== A test the earlier estimates miss
<a-test-the-earlier-estimates-miss>
#link("https://arxiv.org/pdf/2612.08266v1#page=3")[Grau and Sánchez Galán, Theorem 4], give $P > 721282$. Sections 8--10 combine local congruences with polynomial estimates and account for incompatible prime pairs. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/priority-check/README.md#an-integer-example-separating-the-tests")[comparison data] illustrate how the extra restrictions matter.

A set of 13,490 primes with maximum 740,123 passes the particular earlier height inequalities tested. A #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/priority-check/high-512.json")[mixed congruence test] excludes it. The set already fails (2) at $37$, where the cofactor is $2$ modulo $37$. Its purpose is to distinguish the tests.

For the primes in that example, the integers defined as in §8 for that mixed system satisfy $E^2 > 2^55980 dot.op 2^32 M n$, whereas an actual solution requires $E^2 < 2^32 M n$. With the original archive, the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/priority-check/check.py")[comparison program] checks this gap and the earlier inequalities.

This comparison is outside Lean. It does not establish historical priority or exclude other uses of earlier methods.
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= Appendix A. Additional size restrictions
<sizes>
#strong[Lean proof.] The kernel checks both enlarged budgets, the common-factor argument and the finite comparisons. The three conclusions follow directly from the stated hypotheses in `FinalAppendixA.lean`.

#figure(
  align(center)[#table(
    columns: 2,
    align: (left,left,),
    table.header([Assumption], [Consequences],),
    [$K = 8146$], [$n > 10^86566$ and $P > 10^4762$],
    [$K lt.eq 8273$], [$n > 10^66501$ and $P > 10^332$],
  )]
  , kind: table
  )

In particular $n lt.eq 10^66501$ would require $K gt.eq 8274$. To see why, assume $K lt.eq 8273$. Sections 3 and 4 still force the core and $v = 1$. Thus (4) gives $K lt.eq 8266$. Retain the original $G \, g \, Delta$ of §§4--5.

== Using the predecessors as well as the primes
<using-the-predecessors-as-well-as-the-primes>
Put $H = gcd \( g \, n \)$, $V = g \/ H$, $U' = n \/ H$. For squarefree $x$ write $lambda \( x \) = "lcm"_(p divides x) \( p - 1 \)$, with the lcm of an empty family equal to one. Define $Lambda = lambda \( g \)$, $D' = Lambda \/ lambda \( H \)$ and $N = g Lambda$. Normality of $G$ gives $gcd \( g \, Lambda \) = 1$. Choose $0 < c < N$ with

$ c Delta equiv 1 med \( mod med g \) \, #h(2em) c g equiv 1 med \( mod med Lambda \) . $

For $p divides H$, $U' Delta equiv U' g \/ p = V n \/ p equiv V med \( mod med p \)$. Also $g U' = V n equiv V med \( mod med lambda \( H \) \)$. Hence $H lambda \( H \) divides U' - c V$, giving $N divides V D' \( U' - c V \)$.

The largest quotient in the Euclidean algorithm for $N \, c$ is $54225$. For the ranges verified below $V^2 D' < N$. Applying (9) with $C = 10^6$ gives

$ frac(U' V D', N) gt.eq lr(‖frac(c V^2 D', N)‖) > frac(1, 10^6 V^2 D') . $

The prime $5$ belongs to $H$, so $lambda \( H \)$ is even. Each of the $s$ omitted primes $p$ increases the lcm by a factor at most $\( p - 1 \) \/ 2$. Thus $D' lt.eq V \/ 2^s$. Writing $W_s$ for the product of the $s$ largest members of $G$, with $W_0 = 1$, gives

$ n > frac(g N 4^s, 10^6 W_s^6) \, #h(2em) U' > frac(N 4^s, 10^6 W_s^5) . #h(1.7em) \( 23 \) $
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= Appendix A.1. Finite comparisons
<sizechecks>
To use (23), we need limits on $s$ and on the number $t$ of additions above $10^8$. Repeat the construction of §4 with the larger cutoff $B'$ in the table below. The greedy set $G_(B')$ still contains $G$. Continue to count omissions only from $G$.

For $b = 321053$ and $b = B'$, let $w_b \( p \) = max \( 0 \, ceil.l L b \/ p ceil.r - L \)$, with $L = 10^12$. Use the same allocation order as before, and let $C_b \( s \)$ be the sum of the $s$ smallest unused capacities among the members of $G$ other than $5 \, 7 \, 13$. At the larger cutoff, capacities are calculated on the enlarged set before this restriction. For the applicable ceiling $K_0$, put

$ E_b = sum_(p in G_b) w_b \( p \) - \( b - K_0 \) L . $

Since $1 - b \/ 10^8 > 0.996$ at both cutoffs, the allocation proof yields

$ C_b \( s \) + 996000000000 thin t < E_b . #h(1.7em) \( 24 \) $

#figure(
  align(center)[#table(
    columns: 4,
    align: (right,right,right,right,),
    table.header([$K_0$], [$B'$], [$E_(B')$], [First $s$ with $C_(B') \( s \) gt.eq E_(B')$],),
    [8,146], [334,000], [17,065,904,161,620], [281],
    [8,266], [368,000], [204,459,800,493,080], [904],
  )]
  , kind: table
  )

For $0 lt.eq s lt.eq 903$, $V^2 D' lt.eq V^3 lt.eq 321053^(3 s) < N$ as required above. Write $h = K_0 - 8135$. There are at most $s + h$ additions, and (24) at the original cutoff gives $t lt.eq h$. If $P lt.eq 10^j$ then

$ U' lt.eq 10^(j t + 8 \( s + h - t \)) . $

For each $s$ admitted by both tests, choose the largest feasible $t$. This maximizes the upper bound since $j > 8$. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-8146/verify_refinements.py")[integer verifier] tests $g N 4^s > 10^(e + 6) W_s^6$ and $N 4^s > 10^(6 + j t + 8 \( s + h - t \)) W_s^5$. It uses $\( e \, j \) = \( 86566 \, 4762 \)$ in the first row and $\( 66501 \, 332 \)$ in the second. The first test proves the bound for $n$ by (23). The second contradicts the assumed upper bound on $U'$. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-8146/expected_refinements.txt")[recorded output] covers 281 and 904 omission counts, respectively.

These comparisons restrict small values of $K$. They give no unconditional lower bound of $10^66501$ for $n$ when $K$ is unrestricted.
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= Appendix B. Reproducing the computations
<replay>
The companion files form part of this computer-assisted proof. A certificate is a list of concrete integers together with checks that they satisfy the stated inequalities. The proof uses the validity of those checks. The search that found the integers need not be optimal. Readers can verify the supplied integers directly.

== A short numerical check
<a-short-numerical-check>
Download the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/archive/4701e7c39ff330b94535b0a96b0bc94034a51969.zip")[fixed source archive] and extract it. Open a terminal in its root folder. With Python 3.11 and assertions enabled, run

```text
python3 -B GiugaLean/check_second.py
python3 -B round-1/Giuga-8146/verify_refinements.py
python3 -B round-1/Giuga-740000/verify_740000.py
```

The first command reproduces the omission limits, the two sieves, the six star bounds, the last graph comparisons and the polynomial root checks. It takes the graph numerators as inputs. The other commands reconstruct the earlier integer calculations, including the 78,844 Euclidean divisions and the graph estimates. Their outputs are archived for the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-8146/expected_refinements.txt")[factor count] and #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/Giuga-740000/expected.txt")[largest prime]. The older scripts use a different partition of the small primes from the formal proof.

== Replaying the archived proofs
<replaying-the-archived-proofs>
Use the pinned Lean and mathlib 4.35.0 environment, Git, elan and Python. In a Linux shell, starting at the same archive root, run

```text
cd GiugaLean
sha256sum --strict -c SHA256SUMS
lake exe cache get
lake env python3 -B compare_proofs.py --jobs 2
```

Initial setup requires network access. Use `--jobs 1` if memory is limited. The comparison builds 79 project modules and a separate isolation test. The two proof paths use 64 and 69 modules respectively, with 55 shared. Check the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/comparison.txt")[transcript] for matching statements, the exact axiom lists and all ten auxiliary checks. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/actions/runs/49867143379")[public build] passed these checks on 16 December 2026.

#strong[Statement check.] The original formal sum is over the integers from $1$ to $n - 1$, with residue $n - 1$. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondStatement.lean")[equivalence proof] permits the term at zero because $n - 1 > 0$, and identifies the residue with $- 1$ modulo $n$. As $n > 1$, its prime set is nonempty. Existence of a prime divisor at least $740189$ is equivalent to the same lower bound on its maximum.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= Appendix B.1. Finding each Lean proof
<proofmap>
Each link opens the declaration at the revision used in this paper. Prefix the name in the last column with `Giuga.` for the first proof or `Giuga.Second.` for the second. The first six rows cover Theorem 1.

#figure(
  align(center)[#table(
    columns: (23%, 15%, 28%, 34%),
    align: (left,left,left,left,),
    table.header([Claim], [Proof], [Lean file], [Declaration],),
    [$K gt.eq 8146$], [First], [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/FactorCount.lean#L42")[FactorCount.lean]], [`power_sum_8146`],
    [$K gt.eq 8146$], [Second], [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondCount.lean#L47")[SecondCount.lean]], [`count`],
    [$P gt.eq 740189$], [First], [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/LargestPrime.lean#L30")[LargestPrime.lean]], [`power_sum_740189`],
    [$P gt.eq 740189$], [Second], [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondPrime.lean#L63")[SecondPrime.lean]], [`prime`],
    [Both bounds], [First], [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Bounds.lean#L11")[Bounds.lean]], [`counterexample_bounds`],
    [Both bounds], [Second], [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondBounds.lean#L17")[SecondBounds.lean]], [`counterexample_bounds`],
    [Theorem 2, count], [Second], [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondBounds.lean#L33")[SecondBounds.lean]], [`many_large_factors`],
    [Theorem 2, $P$], [Second], [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondBounds.lean#L45")[SecondBounds.lean]], [`noncore_prime`],
  )]
  , kind: table
  )

Both rows for Theorem 2 require that at least one of $5 \, 7 \, 13$ fails to divide $n$. The first counts at least 434 distinct prime factors strictly above 740,000. The second uses that count to conclude $P gt.eq 746231$.

== Checking one result
<checking-one-result>
After the setup in #link(<replay>)[Appendix B], run the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/verify.py")[verifier] from `GiugaLean`. Use the file name without `.lean` as the target. For example, to check the second count proof alone, run

```text
lake env python3 -B verify.py --target SecondCount --jobs 2
```

For both combined theorems and the two conditional results, run

```text
lake env python3 -B verify.py --target Bounds,SecondBounds --jobs 2
```

Each invocation builds the requested modules and their dependencies. Use #link(<replay>)[the full comparison] to check agreement of the two theorem statements, compare their exact axiom lists and test whether the second proof imports the first proof's conclusions.
]
#pagebreak()
#[
#set text(size:13.15pt)
#set par(leading:0.75em,spacing:1.08em)
= Appendix B.2. A graph vertex by hand
<walkthrough>
Take $p = 103$ in the small design of §10.1. It is the fifteenth prime in the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Pool.lean#L16")[first pool block]. Its #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphSmallData.lean#L7")[row] has $x_p = y_p = z_p = s_p = 0$ and lists only edge zero. We can verify (21) using this edge alone.

Read the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphSmallData.lean#L143")[first edge] from the right, following the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Graph.lean#L55-L58")[decoder]. The first two groups of five hexadecimal digits, `00011` and `00067`, give $17$ and $103$. The next 24 digits, `006baf19b1cef4e129d8c8be`, give the weight $w_e$ below. Since $103 - 1 = 6 dot.op 17$, a normal set can use at most one endpoint.

For the reciprocal charge, $U = 10^16 D$ gives

$ f_U \( 103 \) = 65090609708737864077669903 \, #h(2em) 103 f_U \( 103 \) - U = 9 . $

To check the logarithm with short numbers, start with $103 = 2^6 dot.op 1.609375$. Square the mantissa and double the exponent. Round the lower endpoint down and the upper endpoint up to six decimal places. Whenever both reach $2$, halve both, round outwards again and increase the exponent by one. The first step gives $2^13$ times an interval from $1.295043$ to $1.295044$. After sixteen steps,

$ 1.367143 dot.op 2^438206 lt.eq 103^65536 lt.eq 1.421427 dot.op 2^438206 . $

Thus $u_103 = 438207 dot.op 1023 dot.op 10000 = 4482857610000$ suffices. With $theta = 81577077$, both sides of (21) agree exactly.

$ 2 \( f_U \( 103 \) + theta u_103 \) = 130181950814316590167279806 = w_e . $

If $103$ occurs in $L_0$, its row uses all of $w_e$ and $17$ is absent. If $17$ occurs, the row for $103$ contributes nothing to the sum. If neither occurs, this edge contributes nothing. In all three cases the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Product.lean#L78-L103")[summation argument] needs only one copy of $w_e$.

This verifies one row. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphChecks.lean#L43-L53")[full checks] test all 34,117 rows, 16,943 edges and the total budget for the small design. The high design requires a separate check. To reproduce this row, run `python -B tools/check_vertex.py` from the current paper repository.
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= Appendix B.3. Checks in the archived proofs
<certificates>
A reader can follow the argument from each vertex inequality to (22) by hand. To verify the numerical bound one must also check every row. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/comparison.txt#L285-L289")[dependency report] lists the compiled computations on which each theorem depends. Searching every source file for a tactic also counts uses outside these theorems.

#figure(
  align(center)[#table(
    columns: (68%,16%,16%),
    align: (left,right,right,),
    table.header([Finite check for the largest prime], [First], [Second],),
    [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphChecks.lean")[Graph edges, rows and budgets]], [6], [6],
    [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/FundingLogs.lean")[Layer order], #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/FundingReplay.lean")[allocations and credits]], [6], [6],
    [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SystemsProof.lean")[Mixed congruence systems]], [2], [2],
    [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/GraphPoly.lean")[Polynomial credits at vertices]], [2], [2],
    [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/TableTests.lean#L191-L201")[Rule tests and pairwise coprimality]], [4], [4],
    [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondGraph.lean")[Equality of prime lists]], [2], [0],
    [#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/SecondRoots.lean#L131-L139")[Absence of polynomial roots]], [2], [0],
    [#strong[Total compiled checks]], [#strong[24]], [#strong[20]],
  )]
  , kind: table
  )

A zero means that the archived second proof verifies the property in Lean's kernel. The other entries depend on #link("https://lean-lang.org/doc/reference/latest/Axioms/")[compiled evaluation]. A single check can cover thousands of rows.

== What is reused
<what-is-reused>
#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Prefix.lean#L108-L154")[Hughes's four certificates] exclude the first four cases in the count argument. Lean checks the concrete inputs and the lemma that turns each successful test into a bound. Neither proof of $K gt.eq 8146$ depends on compiled evaluation.

For the largest prime, the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/generate_tables.py#L41-L50")[conversion] disables triggers above 740,000 and repacks the remaining rules. It retains 24,616 and 24,614 rows, respectively. Lean checks conditions on these rows and the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Polynomial.lean#L299-L312")[polynomial inequality] that follows. The proof requires the stated properties of the data. The search that found them need not be optimal.

== Checking the transcription
<checking-the-transcription>
In the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds")[paper repository], run `python -B tools/check_tables.py --taylor`. It compares all 22 coefficients and 49,230 retained rules and tests 232,766 divisibilities by binomial expansion. This separate arithmetic check does not verify the logarithmic weights or graph credits. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/main/REPRODUCING.md")[reproduction guide] also explains how to compare the bundled files with both upstream archives.
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= Appendix B.4. The strengthened Lean proof
<upgrade>
The theorem `Giuga.Strengthened.counterexample_bounds` in #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/main/GiugaLean/StrengthenedBounds.lean")[`StrengthenedBounds.lean`] proves both bounds in Theorem 1 from (1) and compositeness. It has the same statement as the archived second proof and uses only the three standard axioms listed in #link(<comparison>)[§11].

== Checking the weighted inequalities
<checking-the-weighted-inequalities>
#strong[Polynomial rules.] For each base the kernel checks coprimality with the product of earlier bases. This gives pairwise coprimality in each table. The kernel also verifies the divisibility and logarithm bounds for each Taylor expansion.

#strong[Predecessor layers.] Exponents decrease within each group of equal bases. A new base must be coprime to the product of all previous groups. The proof checks divisibility and the total payment for every layer.

#strong[Graph data.] The proof matches array indices to the original edge list, checks each edge and verifies both budgets in blocks of at most 256 records. A balanced index recovers the edges at each vertex. The kernel checks their payments and the credits from polynomial rules, predecessor layers and mixed congruence systems.

== The twenty mixed congruence systems
<the-twenty-mixed-congruence-systems>
For each system in #link(<crt>)[§8], split the list of primes in two and compute the product $gamma$ and sum $delta$ recursively. A singleton $p$ gives $\( p \, 1 \)$. Two blocks combine by the identity

$ \( gamma_1 \, delta_1 \) \, \( gamma_2 \, delta_2 \) mapsto \( gamma_1 gamma_2 \, delta_1 gamma_2 + gamma_1 delta_2 \) . $

The test $gcd \( gamma \, delta \) = 1$ proves pairwise coprimality. A prime dividing two entries would divide every term of $delta$. Lean also checks both congruences for $c$ and the bit bound for $M$.

A reverse Euclidean step sends $\( y \, r \)$ to $\( q y + r \, y \)$ with $0 lt.eq r < y$. Put $A = 47438781$. Starting at $\( 1 \, 0 \)$, apply the last quotient $2 lt.eq q lt.eq A$ separately. The continued fraction certificate groups the earlier steps into matrices. Each matrix has rows $\( a \, b \)$ and $\( s \, t \)$ of nonnegative integers with $t lt.eq b lt.eq a lt.eq A$, $t lt.eq s lt.eq a$ and $abs(a t - b s) = 1$. By induction on $s$, #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/main/GiugaLean/KernelEuclidCore.lean")[`matrix_sound`] proves that such a block represents valid steps with $1 lt.eq q lt.eq A$. The resulting pair must equal $\( N \, c \)$ exactly. This proves the quotient bound needed in (9).

In #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/main/GiugaLean/KernelSystemsProof.lean")[`KernelSystemsProof.lean`], `Giuga.Systems.Kernel.checkedSmall` and `Giuga.Systems.Kernel.checkedHigh` cover ten systems each. The script `tools/check_credits.py` independently checks the arithmetic.

== Replaying this edition
<replaying-this-edition>
Run the following commands in `GiugaLean` to build in a fresh directory.

```text
lake exe cache get
lake env python3 -B final_replay.py --jobs 2
```

`SupplementAudit.lean` and `FinalAudit.lean` compare statements and print assumptions. The combined theorem `Giuga.Final.all_bounds` also includes the conditional upper bound of #link(<discounts>)[Appendix C.2]. Only that conclusion needs a compiled check.
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= Appendix C. A conditional interval count
<quadratic>
Assume that $n$ is a composite solution of (1) and that

$ 146965 divides n \, #h(2em) n < 10^235699 . $

Then #strong[at least 1,587 distinct prime factors] lie in $I = \[ 50000 \, 2500000 \)$. We also obtain $P < n^(1 \/ 3) \/ 1000$ in #link(<bands>)[Appendix C.1]. Lean now proves the interval count using only standard axioms. The #link(<discounts>)[upper bound] uses one compiled calculation.

== Bounding the contribution of small primes
<bounding-the-contribution-of-small-primes>
Let $cal(D) = { 5 \, 7 \, 13 \, 17 \, 19 }$ be the prime divisors of $146965$. Every prime in $S \\ cal(D)$ is at least $23$ by normality. Put $L = 10^12$ and $kappa = 19048$. For any prime $r$ define

$ w_kappa \( r \) = max \( 0 \, ceil.l L \/ r ceil.r - kappa floor.l log_2 r floor.r \) . $

Thus $L \/ r lt.eq kappa log_2 r + w_kappa \( r \)$. The weight vanishes for $r gt.eq 2500000$ since $21 kappa gt.eq 400000$. On $I$ it is at most $20000000 - 15 kappa = 19714280$.

Take the 2,619 primes from 23 to 49,999 compatible with $cal(D)$. Join $p < q$ when $p divides q - 1$. Process the 1,518 edges in increasing order of $p$, then $q$. Assign each edge the smaller remaining weight of its endpoints and deduct that amount from both. In (5) the total original weight is $595482482779$ and the edge sum is $172910081774$. Adding $sum_(r in cal(D)) ceil.l L \/ r ceil.r = 531235328142$ gives $953807729147$.

Write $m = abs(S ∩ I)$. The fixed primes have already been counted at full reciprocal weight. For the other primes we can bound the logarithmic terms by including all factors of $n$. Since $10^235699$ has 782,976 binary digits and $sum_(r in S) log_2 r = log_2 n$, (3) gives

$ L < L sum_(r in S) 1 / r lt.eq 968721855995 + 19714280 m . $

At $m = 1586$ the right side is $999988704075 < L$. Hence $m gt.eq 1587$. The Lean proof groups the small primes into 1,620 disjoint stars and verifies the same budget. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/GiugaSquareClasses.md")[earlier count of 1,584] used the looser bit ceiling 785,664. To reproduce the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic-audit/review_quadratic.md#5-separate-strengthening-without-a-numerical-preprint-premise")[sharper count], run from the archive root with Python 3.11.

```text
python -B round-1/GiugaQuadratic-audit/quadratic_check.py
```
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= Appendix C.1. Bounding the largest prime
<bands>
The two proofs under the #link(<quadratic>)[Appendix C] hypotheses share the following tests. #link(<discounts>)[Appendix C.2] gives the calculation used in Lean. For any $p in S$, (2) gives $n \/ p equiv 1$ modulo both $p$ and $p - 1$. Thus $j = \( n \/ p - 1 \) \/ \( p \( p - 1 \) \)$ is a positive integer. For $r in S$ other than $p$, reducing $n = p \[ 1 + j p \( p - 1 \) \]$ modulo $r$ gives

$ j equiv.not 0 \, #h(2em) j \( j - 4 \) equiv \[ j \( 2 p - 1 \) \]^2 med \( mod med r \) . $

If $j equiv 4 med \( mod med r \)$, then $2 p equiv 1 med \( mod med r \)$. Since $n equiv r med \( mod med r^2 \)$, the identity $4 n = p \[ 4 - j + j \( 2 p - 1 \)^2 \]$ gives $4 r equiv p \( 4 - j \) med \( mod med r^2 \)$. Hence $j equiv 4 - 8 r med \( mod med r^2 \)$.

== Excluding small quotients
<excluding-small-quotients>
Suppose $p > 10^9$ and $j lt.eq 10^9$. All five primes in $cal(D)$ must pass these tests. Of the billion possible values of $j$, 5,049,305 survive. Allow $L \/ 20$ for the exceptional term $L \/ p$. With $kappa = 31250$, the weight vanishes from $1600000$ onward. The fixed contribution is bounded by

$ sum_(r in cal(D)) ceil.l L \/ r ceil.r + L \/ 20 + 785664 kappa = 605787328142 . $

List the 61,560 compatible primes from 23 to 1,599,999 in increasing order. For each surviving $j$, apply (5) to a prefix restricted to passing primes and separately to an unrestricted suffix. Ignore edges crossing the cut. For each edge deduct the smaller remaining weight from both endpoints. In the prefix visit larger endpoints in increasing order, then their smaller neighbors in increasing order. In the suffix visit smaller endpoints in decreasing order, then their larger neighbors in increasing order.

The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/GiugaSplit.cs")[checked scan] tries cuts every 64 vertices. For every $j$ it finds a bound, including the fixed contribution, of at most $999999999993 < L$, contradicting (3).

Thus $j gt.eq 10^9 + 1$ for $p > 10^9$, so $j \( p - 1 \) gt.eq 10^9 p$ and $n = p + j p^2 \( p - 1 \) > 10^9 p^3$. For $p lt.eq 10^9$, Theorem 1 gives $n gt.eq 2^8146 > 10^36$. Both cases yield $P < n^(1 \/ 3) \/ 1000$.

To reproduce the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/round-1/GiugaQuadratic/output.txt")[full scan] from the root, use Python 3.11 on Windows with the 64-bit .NET Framework 4.x compiler. The Python check examines the closest cases. This command runs both complete sweeps.

```text
python -B round-1/GiugaQuadratic/run_checked.py
```
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= Appendix C.2. The quotient sieve in Lean
<discounts>
We give a second way to exclude $1 lt.eq j lt.eq 10^9$ when $p > 10^9$. Keep $L = 10^12$ and use the weights $w = w_31250$ of #link(<quadratic>)[Appendix C]. For $r gt.eq 1600000$ the weight is zero. This includes the exceptional prime $p$, so we need no separate allowance for it.

== A budget that works for every quotient
<a-budget-that-works-for-every-quotient>
Since $n < 10^235699 < 2^782976$, the sum of the integer parts of $log_2 r$ over $r in S$ is at most $782975$. The five core weights sum to $531234859392$. By (3), the other primes must supply more than

$ L - 31250 dot.op 782975 - 531234859392 = 444297171858 . $

Partition the 61,560 candidate primes into 36,441 disjoint stars. Each star has a center $a$ and possibly no leaves. Every leaf $q$ satisfies $a divides q - 1$, and the sum of the leaf weights is at most $w \( a \)$. Normality forbids choosing both the center and a leaf. Thus each star costs at most $w \( a \)$. If $a$ fails a necessary test from #link(<bands>)[Appendix C.1], we can subtract

$ d \( a \) = w \( a \) - sum_(q med upright(l e a f med o f) med a) w \( q \) . $

The center weights sum to $486292112175$. Therefore the sum of the deductions must be strictly less than $486292112175 - 444297171858 = 41994940317$.

== An exhaustive finite test
<an-exhaustive-finite-test>
Use the 390 largest deductions among centers below 16,000. Write $j = b + 146965 t$, with $0 lt.eq b < 146965$ and $0 lt.eq t < 6805$. First check nonzero residues and square discriminants at the five core primes using $b$. For each surviving pair in range, check the lifts modulo the prime squares using $j$. For any $j$ still possible, add $d \( a \)$ whenever the center fails a test.

The sum always exceeds $41995410067$, a contradiction. Early exit occurs only after this threshold is crossed. Lean's kernel checks coverage, the star inequalities and the implication from the scan. One compiled decision in `AppendixCScanEval.lean` checks the finite search. From the repository root, an independent implementation reproduces it with

```text
python3 -B tools/check_quotients.py GiugaLean
```
]
#pagebreak()
#[
#set text(size:12.35pt)
#set par(leading:0.64em,spacing:0.89em)
= References and research record
<references>
== Mathematical sources
<mathematical-sources>
#strong[\1.] G. Giuga. #emph[Su una presumibile proprietà caratteristica dei numeri primi.] Ist. Lombardo Rend. Sci. #strong[83] (1950), 511--528. The original question.

#strong[\2.] D. Borwein, J. M. Borwein, P. B. Borwein and R. Girgensohn. #link("https://doi.org/10.1080/00029890.1996.12004697")[Giuga's conjecture on primality]. #emph[American Mathematical Monthly] #strong[103] (1996), 40--50. Theorem 1 and §2 give the local and normal-set approach.

#strong[\3.] J. Borwein, C. Maitland and M. Skerritt. #link("https://math.colgate.edu/~integers/n67/n67.pdf")[Computation of an improved lower bound to Giuga's primality conjecture]. #emph[Integers] #strong[13] (2013), A67. See §2 and Theorem 12.

#strong[\4.] T. B. Hughes. #link("https://mathdiscoveries.org/results/giuga")[How many prime factors could a counterexample to Giuga's conjecture have?] Edition 7, 7 December 2026, unrefereed. The reference set, earlier factor count and relaxed examples motivate §§3--5. The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/Giuga")[adapted Lean sources] retain the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/GiugaLean/LICENSE")[Apache 2.0 license].

#strong[\5.] #link("https://hexagonmath.org/pdf/2612.00263v1")[Size and counting bounds for Giuga--Agoh counterexamples, after Borwein, Hughes, Luca, Pomerance and Shparlinski]. #link("https://hexagonmath.org/2612.00263v1")[Hexagon 2612.00263v1], AI-generated preprint submitted by Floris Alderliefste, dated 2 December 2026. See Theorem 1.1 and Lemmas 3.2 and 4.1.

#strong[\6.] J. M. Grau and R. Sánchez Galán. #link("https://arxiv.org/pdf/2612.08266v1")[Size and counting bounds for Giuga's primality conjecture]. Preprint, arXiv:2612.08266v1, 4 December 2026. See Theorems 2--4 and §§S3.3, S6.1--S6.2 for the polynomial and continued-fraction methods.

#strong[\7.] J. M. Grau Ribas and R. Sánchez Galán. #link("https://doi.org/10.5281/zenodo.24840798")[Computational certificates, version 1.0.0], #link("https://creativecommons.org/licenses/by/4.0/")[CC BY 4.0]. The verifier embeds `polynomial_00.hex`, `rules_00.txt`, `size_rebalanced_01.hex` and `rules_01.txt` unchanged. The Lean project converts these data into integer tables and adds witnesses. See the #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/blob/4701e7c39ff330b94535b0a96b0bc94034a51969/SOURCES.md")[attribution record].

== Provenance and review
<provenance-and-review>
#link("https://github.com/dogoragaofficial/giuga-counterexample-bounds")[github.com/dogoragaofficial/giuga-counterexample-bounds]

The #link("https://github.com/dogoragaofficial/giuga-counterexample-bounds/tree/4701e7c39ff330b94535b0a96b0bc94034a51969")[proof snapshot] fixes the baseline for the #link(<upgrade>)[strengthened proof] at revision `4701e7c39ff330b94535b0a96b0bc94034a51969`. Mathias Lin directed the project. AI agents developed the arguments, wrote the code and text, and ran the internal checks. Independent mathematical review and priority remain open.
]
