import AppendixAData
import AppendixACF

/-!
Numerical part of Appendix A and its inference from the congruence modulo
H * lambda(H). The two allocation bounds (24), the common-factor
congruence, the bound on lambda(g)/lambda(H), the bound on the omitted
product, and the elementary upper estimate on the added product are
explicit inputs. No proof of these inputs for Giuga counterexamples is
asserted in this module.
-/
namespace Giuga.AppendixA
open Giuga.Reference

set_option exponentiation.threshold 150000
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

/-- U is the product of the added primes, V that of the omitted primes,
H the shared product, lH the predecessor lcm for H and D = lam / lH. -/
structure Split (n U V H lH D s : Nat) : Prop where
  product : H * U = n
  reference : H * V = g
  lcm : lH * D = lam
  congruence : ((H * lH : Nat) : Int) ∣ (U : Int) - (c : Int) * V
  denominator : 0 < V ∧ 0 < D
  saving : 2^s * D ≤ V
  omitted : V ≤ (primes.reverse.take s).prod

private theorem residue {n U V H lH D s : Nat} (h : Split n U V H lH D s) :
    ∃ i : Int, (i * (N : Int) - ((V^2 * D : Nat) : Int) * c).natAbs = U * V * D := by
  obtain ⟨k, hk⟩ := h.congruence
  have he : N = H * lH * (V * D) := by
    unfold N
    rw [← h.reference, ← h.lcm]
    ac_rfl
  refine ⟨-k, ?_⟩
  have he' : -k * (N : Int) - ((V^2 * D : Nat) : Int) * c = -((U * V * D : Nat) : Int) := by
    rw [he]
    simp only [Int.natCast_mul, Nat.pow_two] at hk ⊢
    grind only
  rw [he', Int.natAbs_neg, Int.natAbs_natCast]

/-- Cleared form of both lower bounds in (23), with V in place of W_s. -/
theorem lowerBounds {n U V H lH D s : Nat} (h : Split n U V H lH D s)
    (hv : V^3 < N) :
    g * N * 4^s < 10^6 * n * V^6 ∧ N * 4^s < 10^6 * U * V^5 := by
  have hd : D ≤ V := Nat.le_trans
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide : 0 < 2))) h.saving
  obtain ⟨i, hi⟩ := residue h
  have hsmall : V^2 * D < N :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hd) (by rwa [← Nat.pow_succ])
  have hpos := Nat.mul_pos (show 0 < V^2 from Nat.pow_pos h.denominator.1) h.denominator.2
  have hm := approximation _ i hpos hsmall
  rw [hi] at hm
  have hu : N * 4^s < 10^6 * U * V^5 := by
    calc
      _ < 10^6 * (V^2 * D) * (U * V * D) * 4^s :=
        Nat.mul_lt_mul_of_pos_right hm (Nat.pow_pos (by decide))
      _ = 10^6 * U * V^3 * (2^s * D)^2 := by
        rw [show (4 : Nat)^s = (2^s)^2 by rw [← Nat.pow_mul, Nat.pow_mul' 2 s 2]]
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
      _ ≤ 10^6 * U * V^3 * V^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h.saving _)
      _ = _ := by rw [Nat.mul_assoc, ← Nat.pow_add]
  refine ⟨?_, hu⟩
  have hg : 0 < g := Nat.lt_trans (Nat.pow_pos (by decide)) g_lower
  calc
    _ = g * (N * 4^s) := Nat.mul_assoc _ _ _
    _ < g * (10^6 * U * V^5) := Nat.mul_lt_mul_of_pos_left hu hg
    _ = _ := by
      rw [← h.product, ← h.reference, show V^6 = V^5 * V from Nat.pow_succ _ _]
      ac_rfl

def cost (xs : List Nat) (s t : Nat) : Nat := (xs.take s).sum + 996000000000 * t

def W (s : Nat) : Nat := (primes.reverse.take s).prod

private theorem costMono (xs : List Nat) {s t a b : Nat} (hs : a ≤ s) (ht : b ≤ t) :
    cost xs a b ≤ cost xs s t := by
  obtain ⟨ys, e⟩ := List.take_prefix_take_left (l := xs) hs
  unfold cost
  rw [← e, List.sum_append]
  exact Nat.add_le_add (Nat.le_add_right _ _) (Nat.mul_le_mul_left _ ht)

private theorem WMono {s m : Nat} (hs : s ≤ m) : W s ≤ W m := by
  obtain ⟨ys, e⟩ := List.take_prefix_take_left (l := primes.reverse) hs
  unfold W
  rw [← e, List.prod_append]
  apply Nat.le_mul_of_pos_right
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro p hp
  have hp' : p ∈ primes.reverse.take m := by rw [← e]; exact List.mem_append.mpr (.inr hp)
  exact (bounds p (List.mem_reverse.mp (List.mem_of_mem_take hp'))).1

structure Parameters where
  costs : List Nat
  reserve : Nat
  h : Nat
  e : Nat
  j : Nat

def base (p : Parameters) := p.h * 1000000000000 + 294888153685

/-- Each pair (m,u) covers all counts from the next unseen index up to m.
If one budget excludes u+1 additions at the left endpoint, monotonicity
excludes that many throughout the range. At the other endpoint we use
the full W_m in both denominators. -/
def check (p : Parameters) : Nat → List (Nat × Nat) → Bool
  | a, [] => decide (p.reserve ≤ cost p.costs a 0)
  | a, (m,u) :: rest =>
    decide ((base p ≤ cost baseCosts a (u+1) ∨ p.reserve ≤ cost p.costs a (u+1)) ∧
      W m ^ 3 < N ∧
      10 ^ (p.e+6) * W m ^ 6 < g * N * 4^a ∧
      10 ^ (6+(p.j-8)*u+8*(m+p.h)) * W m ^ 5 < N * 4^a) &&
    check p (m+1) rest

private theorem finiteBound {p : Parameters} {s t a : Nat} {rs : List (Nat × Nat)}
    (hs : a ≤ s) (hb : cost baseCosts s t < base p)
    (ho : cost p.costs s t < p.reserve) (hc : check p a rs = true) :
    W s ^ 3 < N ∧ 10 ^ (p.e+6) * W s ^ 6 < g * N * 4^s ∧
    10 ^ (6+(p.j-8)*t+8*(s+p.h)) * W s ^ 5 < N * 4^s := by
  induction rs generalizing a with
  | nil =>
    have h := of_decide_eq_true hc
    exact (Nat.not_le_of_lt ho (Nat.le_trans h (costMono _ hs (Nat.zero_le _)))).elim
  | cons r rs ih =>
    obtain ⟨m,u⟩ := r
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at hc
    by_cases hsm : s ≤ m
    · obtain ⟨hcut, hv, hn, hu⟩ := hc.1
      have htu : t ≤ u := by
        apply Nat.le_of_not_gt
        intro ht
        rcases hcut with he | he
        · exact Nat.not_le_of_lt hb (Nat.le_trans he (costMono _ hs ht))
        · exact Nat.not_le_of_lt ho (Nat.le_trans he (costMono _ hs ht))
      have hw := WMono hsm
      have ha := Nat.pow_le_pow_right (by decide : 0 < 4) hs
      refine ⟨Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hw _) hv, ?_, ?_⟩
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _))
          (Nat.lt_of_lt_of_le hn (Nat.mul_le_mul_left _ ha))
      · have hj := Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left (p.j-8) htu) 6)
          (Nat.mul_le_mul_left 8 (Nat.add_le_add_right hsm p.h))
        exact Nat.lt_of_le_of_lt
          (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 10) hj)
            (Nat.pow_le_pow_left hw _))
          (Nat.lt_of_lt_of_le hu (Nat.mul_le_mul_left _ ha))
    · exact ih (Nat.lt_of_not_ge hsm) hc.2

def case8146 : Parameters := ⟨costs334000, 17065904161620, 11, 86566, 4762⟩
def case8266 : Parameters := ⟨costs368000, 204459800493080, 131, 66501, 332⟩

theorem checked8146 : check case8146 0 cuts334000 = true := by decide +kernel
theorem checked8266 : check case8266 0 cuts368000 = true := by decide +kernel

/-- Two instances of (24) and the upper bound on the product of the
additions if all primes are at most 10^j. The exponent is written without
natural subtraction on the variable t. -/
structure Budget (p : Parameters) (s t U P : Nat) : Prop where
  original : cost baseCosts s t < base p
  enlarged : cost p.costs s t < p.reserve
  upper : P ≤ 10^p.j → U ≤ 10^((p.j-8)*t + 8*(s+p.h))

private theorem conclude {n U V H lH D s t P : Nat} {p : Parameters}
    {rs : List (Nat × Nat)}
    (h : Split n U V H lH D s) (b : Budget p s t U P) (hc : check p 0 rs = true) :
    10^p.e < n ∧ 10^p.j < P := by
  obtain ⟨hv, hn, hu⟩ := finiteBound (Nat.zero_le s) b.original b.enlarged hc
  have hw : V ≤ W s := h.omitted
  obtain ⟨hl, hr⟩ := lowerBounds h (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left hw _) hv)
  constructor
  · apply Nat.lt_of_not_ge
    intro he
    rw [Nat.add_comm p.e 6, Nat.pow_add] at hn
    exact Nat.not_le_of_lt (Nat.lt_trans hn hl)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) (Nat.pow_le_pow_left hw _))
  · apply Nat.lt_of_not_ge
    intro he
    rw [Nat.add_assoc 6, Nat.pow_add] at hu
    exact Nat.not_le_of_lt (Nat.lt_trans hu hr)
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ (b.upper he)) (Nat.pow_le_pow_left hw _))

theorem size8146 {n U V H lH D s t P : Nat}
    (h : Split n U V H lH D s) (b : Budget case8146 s t U P) :
    10^86566 < n ∧ 10^4762 < P :=
  conclude h b checked8146

theorem size8266 {n U V H lH D s t P : Nat}
    (h : Split n U V H lH D s) (b : Budget case8266 s t U P) :
    10^66501 < n ∧ 10^332 < P :=
  conclude h b checked8266

#print axioms checked8146
#print axioms checked8266
#print axioms lowerBounds
#print axioms size8146
#print axioms size8266
end Giuga.AppendixA
