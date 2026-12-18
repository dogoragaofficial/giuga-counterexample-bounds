import KernelEuclidCore

/-!
Kernel certificates for long Euclidean expansions.  In forward order, split
the digits before the last one into blocks.  The matrix of a block is the
product of [[q,1],[1,0]] for its digits q, with the first digit on the left.
Each 104-bit word stores a,b,c,d in 26-bit fields, low first.  Word zero is
the first block.  Neither the packing code nor the choice of blocks is trusted.

A passing check proves the two reconstructed endpoints exactly.  The kernel
only checks small determinants and a balanced matrix product, never a long
sequence of divisions on the original endpoints.
-/
namespace Giuga.Euclid.Kernel

structure Mat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Mat.mul (l r : Mat) : Mat :=
  ⟨l.a*r.a + l.b*r.c, l.a*r.b + l.b*r.d,
   l.c*r.a + l.d*r.c, l.c*r.b + l.d*r.d⟩

/-- A successful result preserves the Euclidean invariant on every strict tail. -/
def Valid (A : Nat) : Option Mat → Prop
  | none => True
  | some m => ∀ {x y : Nat}, State A x y →
      State A (m.a*x + m.b*y) (m.c*x + m.d*y)

def join (l r : Option Mat) : Option Mat :=
  match l, r with
  | some u, some v => some (u.mul v)
  | _, _ => none

theorem join_valid {A : Nat} {l r : Option Mat} (hl : Valid A l) (hr : Valid A r) :
    Valid A (join l r) := by
  cases l with
  | none => exact True.intro
  | some u =>
    cases r with
    | none => exact True.intro
    | some v =>
      simp only [Valid, join, Mat.mul] at hl hr ⊢
      intro x y h
      rw [show (u.a*v.a + u.b*v.c)*x + (u.a*v.b + u.b*v.d)*y =
          u.a*(v.a*x + v.b*y) + u.b*(v.c*x + v.d*y) by grind only,
          show (u.c*v.a + u.d*v.c)*x + (u.c*v.b + u.d*v.d)*y =
          u.c*(v.a*x + v.b*y) + u.d*(v.c*x + v.d*y) by grind only]
      exact hl (hr h)

/-- The determinant test is unsigned and works for either parity. -/
def verify (A a b c d : Nat) : Option Mat :=
  if decide (a ≤ A) && decide (b ≤ a) && decide (c ≤ a) &&
      decide (d ≤ b) && decide (d ≤ c) &&
      (decide (a*d + 1 = c*b) || decide (a*d = c*b + 1))
  then some ⟨a,b,c,d⟩ else none

theorem verify_valid (A a b c d : Nat) : Valid A (verify A a b c d) := by
  unfold verify
  split
  · next h =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨ha,hba⟩,hca⟩,hdb⟩,hdc⟩,det⟩ := h
    exact @matrix_sound A a b c d ha hba hca hdb hdc det
  · exact True.intro

def leaf (A z : Nat) : Option Mat :=
  verify A (z &&& 67108863) ((z >>> 26) &&& 67108863)
    ((z >>> 52) &&& 67108863) ((z >>> 78) &&& 67108863)

/-- The first argument after A is tree depth, so the kernel uses structural
recursion only.  Running out of depth fails. -/
def tree (A : Nat) : Nat → Nat → Nat → Option Mat
  | 0, _, _ => none
  | k+1, n, z =>
    if n ≤ 1 then leaf A z else
      let m := n / 2
      let bits := 104*m
      join (tree A k m (z &&& ((1 <<< bits) - 1)))
        (tree A k (n-m) (z >>> bits))

theorem tree_valid (A k n z : Nat) : Valid A (tree A k n z) := by
  induction k generalizing n z with
  | zero => exact True.intro
  | succ k ih =>
    rw [tree]
    split
    · exact verify_valid _ _ _ _ _
    · exact join_valid (ih _ _) (ih _ _)

/-- Test the final quotient separately so the tail entering every block is strict. -/
def matchesPair (x y last : Nat) : Option Mat → Bool
  | none => false
  | some m => decide (m.a*last + m.b = x) && decide (m.c*last + m.d = y)

theorem finish {A x y last : Nat} {p : Option Mat} (hp : Valid A p)
    (hlo : 1 < last) (hhi : last ≤ A) (he : matchesPair x y last p = true) :
    Good A x y := by
  cases p with
  | none => contradiction
  | some m =>
    simp only [matchesPair, Bool.and_eq_true, decide_eq_true_eq] at he
    rw [← he.1, ← he.2]
    simp only [Valid] at hp
    simpa only [Nat.mul_one] using (hp (terminal hlo hhi)).2.2

def check (A x y n code last : Nat) : Bool :=
  decide (0 < n) && decide (1 < last) && decide (last ≤ A) &&
    matchesPair x y last (tree A 18 n code)

/-- With 18 levels, up to 2^17 nonempty blocks fit in a single certificate. -/
theorem of_cert {A x y n code last : Nat}
    (h : check A x y n code last = true) : Good A x y := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  exact finish (tree_valid _ _ _ _) h.1.1.2 h.1.2 h.2

-- The odd-sized split [2,1 | 3 | 1] followed by the terminal 4.
example : Good 4 67 24 :=
  of_cert (n := 3) (code := 0x100000040000010000000000001000000400000300000040000010000008000003)
    (last := 4) (by decide +kernel)

-- The quotient bound is inclusive.
example : Good 47438781 94877563 2 :=
  of_cert (n := 1) (code := 0x10000006d3dbbd) (last := 2) (by decide +kernel)

-- Reject determinant −2, a reversed row comparison, an excessive quotient,
-- a non-strict terminal pair, and an incorrect endpoint, respectively.
example : check 4 14 4 1 0x10000008000003 4 = false := by decide +kernel
example : check 4 4 5 1 0x40000010000000000001 4 = false := by decide +kernel
example : check 3 9 2 1 0x10000004000004 2 = false := by decide +kernel
example : check 4 5 1 1 0x10000004000004 1 = false := by decide +kernel
example : check 4 10 2 1 0x10000004000004 2 = false := by decide +kernel

#print axioms Giuga.Euclid.Kernel.tree_valid
#print axioms Giuga.Euclid.Kernel.of_cert

end Giuga.Euclid.Kernel
