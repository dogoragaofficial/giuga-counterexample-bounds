# A second proof of the 740,189 bound

[SecondPrime.lean](SecondPrime.lean) proves the following statement for the existing definition in [Giuga.Defs](Giuga/Defs.lean).

```lean
theorem Giuga.Second.prime {n : ℕ} (h : Giuga.IsGiugaCounterexample n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p
```

The contradiction is between **at most six** and **at least ten** prime factors above 740,000. The proof never needs the intermediate claim that their product exceeds $10^{41}$.

## Argument

1. **Start from the power sum.** [SecondPrimeLocal.lean](SecondPrimeLocal.lean) reduces the defining congruence modulo each prime divisor $p$. The formula `pow_sum_zmod_of_dvd` and the nonzero residue $-1$ give both $p-1\mid n-1$ and $(n/p)\bmod p=1$ directly. The finite-set identity `giuga_exists_value` gives $\sum_{p\mid n} n/p = vn+1>n$ for $v\ge1$. The sum runs over the distinct prime divisors. We also use the existing product and minimum-cardinality lemmas.
2. **Turn either price estimate into a count.** In [SecondPrimeWindow.lean](SecondPrimeWindow.lean), let $L$ contain the factors at most 740,000 and let $T$ contain all larger factors. For a positive scale $a$, set $f_a(p)=\lceil a/p\rceil$. The lemma `pressure` proves that
   $$
   740000\sum_{p\in L} f_a(p)\le ka
   \quad\Longrightarrow\quad
   740000 < k+|T|.
   $$
   Indeed, the low cofactors total at most $kn/740000$, and each remaining cofactor is at most $n/740000$. The cofactor argument uses integer arithmetic throughout.
3. **Force the core.** [SecondPrimeStars.lean](SecondPrimeStars.lean) rechecks the six coverage masks and uses the general weighted star lemma `Other.certificate_bound`. At scale $10^{12}$ the largest of the six costs is 999,413,908,787, giving $k=739567$. Thus a missing core prime requires at least **434** factors above 740,000. This is the separate lemma `coreOrMany`, valid without any upper cutoff. If all prime divisors are below 740,189 there are only 94 odd positions in the window. The certificate cases first exclude 3, then force 7, 5 and 13.
4. **Sieve the odd positions.** The new sieve checks $740001+2i$ for $0\le i<94$. It removes 34 numbers whose predecessors are multiples of 5, 7 or 13. Testing 17 fixed trial divisors removes the other 54 rejected positions. Lean checks the entire filter by kernel reduction. The surviving list is $740023,740053,740059,740087,740099,740123$. Only inclusion is required. Distinctness gives $|T|\le6$, and erasing a matching entry at each step proves that the actual tail product divides
   $$
   164305037735108302080504317756955479 < 2^{117}.
   $$
5. **Account for the remaining factors.** [SecondPrimeGraph.lean](SecondPrimeGraph.lean) bounds $n^D$ by a power of two using the low-factor logarithmic weights plus $117D$. The two polynomial inequalities and the mixed congruence inequality then become linear bounds on three credits. Adding the vertex inequalities charges each admissible edge at most once. The logarithm terms cancel because their coefficient is $\mu+\mathrm{degree}\,(\alpha+\beta)$. For either design the remaining bound is
   $$
   2\sum_{p\in L} f_U(p)\le \mathrm{numerator}+2\,\mathrm{coeff}\,(117D),
   \quad D=65536\cdot1023\cdot10000,\quad U=10^{16}D.
   $$
   The two exact budget checks in `tenRequired`, on either side of $10^{65319}$, give $k=739991$. Applying `pressure` again gives $|T|>9$, contradicting step 4.

## What the proof shares

The local import closure excludes `LargestPrime`, `FactorCount`, `Bounds`, `FromPowerSum`, `Other`, `PrimeBridge` and `NoRoots`. Neither headline result is used. The older `Interval` module supplies definitions through `Local`. Its candidate list, interval elimination and product bound are unused. The argument also bypasses `Other.contradiction`, `Product.Certificate`, `Product.graph`, `Product.weighted` and `Product.product`.

The proof shares the original arithmetic, the six star packings and the certificate data for the two graph designs, mixed systems and polynomial rules. It uses `Product.total_le`, `total_subset`, `incident_bound`, `tail_cost`, `Average.aggregate` and `Polynomial.polynomial`. [SecondGraph.lean](SecondGraph.lean) supplies the graph and funding proofs with structural pool equalities. [SecondRoots.lean](SecondRoots.lean) supplies the nonvanishing proofs modulo $61^{11}$ and $127^{11}$. These two substitutions remove the need for the original native pool equalities and both native residue scans.

## Verification

Run the repository checker from `GiugaLean` with the pinned Lean and mathlib 4.35.0 environment.

```sh
lake env python3 verify.py --target SecondPrime --jobs 1
```

The entry point prints `#print axioms Giuga.Second.prime`. The new `SecondPrime*.lean` sources contain no native evaluation, axioms or proof placeholders. The inherited native computations are the two mixed-system checks, six funding checks, six graph checks, two graph-to-polynomial credit checks and four polynomial rule checks. These still rely on Lean's compiler and runtime.

## Further work

The 117-bit estimate leaves some room. The small design alone admits $k=739911$, while the high design requires $k=739991$ with this rounding. To explore a larger cutoff, the first useful tests are tighter high-design credits and the compatibility of the next surviving factors. A separate trust improvement would replace the remaining native computations with kernel-checked certificates in smaller batches.
