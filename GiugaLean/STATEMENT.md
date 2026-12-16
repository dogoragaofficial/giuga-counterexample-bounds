# Two equivalent ways to state the Giuga bounds

[SecondStatement.lean](SecondStatement.lean) changes the hypothesis and the largest-prime conclusion in both directions. The distinct-factor count stays `8146 ≤ n.primeFactors.card`. These equivalences alone do not prove either numerical estimate.

## Lean interface

Inside `namespace Giuga.Second`, the definitions and theorem statements are

```lean
def ClassicalCase (n : ℕ) : Prop :=
  1 < n ∧ ¬ Nat.Prime n ∧
    (∑ k ∈ Finset.range n, (k : ZMod n) ^ (n - 1)) = -1

theorem classical_iff (n : ℕ) : ClassicalCase n ↔ IsGiugaCounterexample n

def MaxBound (n : ℕ) : Prop :=
  ∃ h : n.primeFactors.Nonempty, 740189 ≤ n.primeFactors.max' h

theorem max_iff (n : ℕ) (hn : n ≠ 0) :
    MaxBound n ↔ ∃ p : ℕ, Nat.Prime p ∧ p ∣ n ∧ 740189 ≤ p
```

The only import is [Giuga.Defs](Giuga/Defs.lean). Neither a bound theorem nor a numerical certificate enters this module.

## Why the hypotheses agree

The original definition uses a natural-number congruence with residue `n - 1` and sums over `1, …, n - 1`. The new sum runs over all representatives `0, …, n - 1` in the ring of integers modulo `n`.

1. On natural numbers, `1 < n` and `2 ≤ n` agree by definition. Under this condition the exponent is positive, so adding the term at zero contributes zero. The proof uses `Giuga.sum_Ico_one_eq_sum_range`.
2. `ZMod.natCast_eq_natCast_iff` identifies the original congruence with equality in the ring. The cast preserves finite sums and powers. Since `1 ≤ n`, casting the natural subtraction is valid, and the image of `n - 1` is `0 - 1 = -1`.
3. Every step is reversible. For `n = 0` or `1` both definitions already fail the size condition. No argument about a zeroth power is required.

## Why the conclusions agree

`max'` requires a proof that the set is nonempty. The existential in `MaxBound` supplies exactly that proof. For a nonempty finite set of natural numbers the maximum belongs to the set (`Finset.max'_mem`), so it is itself a witness. Conversely, a prime divisor of nonzero `n` belongs to `n.primeFactors` by `Nat.mem_primeFactors`. It supplies nonemptiness and is at most the maximum by `Finset.le_max'`.

For `n = 1` both conclusions are false. For `n = 0` the factor set is empty even though every prime divides zero, so the nonzero premise matters. A proof `h : ClassicalCase n` supplies it directly from `h.1`.

## Using both equivalences

Given `h : ClassicalCase n`, use `(classical_iff n).mp h` to obtain the original hypothesis. Once a separate argument provides a prime-divisor witness `hp`, use `(max_iff n hn).mpr hp` with `hn : n ≠ 0` to obtain the maximum bound. In the reverse direction, `.mpr` converts the hypothesis and `.mp` recovers the prime witness. The same factor count works in both statements because the integer and its set of prime factors are unchanged.

## Reproducing the check

For a separate clean replay with the pinned dependencies available, run the existing checker from `GiugaLean` with

```sh
lake env python3 verify.py --target SecondStatement --jobs 1
```

The target has two local source modules, `Giuga.Defs` and `SecondStatement`. The final two commands in the file print the axioms of each equivalence separately. Their scope is limited to this change of formulation. Any proof supplying a numerical bound needs its own axiom check.
