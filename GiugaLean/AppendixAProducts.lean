import AppendixA
import Count

/-!
Product estimates used in Appendix A. Here M contains omissions in decreasing
order, while the list R of additions need not be sorted. This reduces the
input to the two budget inequalities, the common congruence and the
factorization / predecessor-lcm identities.
-/
namespace Giuga.AppendixA
open Giuga.Reference
set_option exponentiation.threshold 150000
set_option maxHeartbeats 10000000
set_option maxRecDepth 50000

private theorem shiftTake (x : Nat) (xs : List Nat)
    (hd : (x :: xs).Pairwise (· > ·)) (hp : ∀ p ∈ x :: xs, 0 < p) (k : Nat) :
    (xs.take k).prod ≤ ((x :: xs).take k).prod := by
  induction k generalizing x xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simpa using (show 1 ≤ x from hp x List.mem_cons_self)
    | cons y ys =>
      obtain ⟨hl, ht⟩ := List.pairwise_cons.mp hd
      rw [List.take_succ_cons, List.take_succ_cons, List.prod_cons, List.prod_cons]
      exact Nat.mul_le_mul (Nat.le_of_lt (hl y List.mem_cons_self))
        (ih y ys ht (List.forall_mem_cons.mp hp).2)

private theorem topProduct {xs ys : List Nat}
    (hs : xs.Sublist ys) (hd : ys.Pairwise (· > ·)) (hp : ∀ p ∈ ys, 0 < p) :
    xs.prod ≤ (ys.take xs.length).prod := by
  induction hs with
  | slnil => simp
  | cons x _ ih =>
    exact Nat.le_trans (ih (List.pairwise_cons.mp hd).2 (List.forall_mem_cons.mp hp).2)
      (shiftTake x _ hd hp _)
  | cons_cons x _ ih =>
    rw [List.length_cons, List.take_succ_cons, List.prod_cons, List.prod_cons]
    exact Nat.mul_le_mul_left x (ih (List.pairwise_cons.mp hd).2 (List.forall_mem_cons.mp hp).2)

theorem omittedBound {M : List Nat} (hs : M.Sublist primes.reverse) :
    M.prod ≤ W M.length :=
  topProduct hs (List.pairwise_reverse.mpr sorted)
    (fun p hp => (bounds p (List.mem_reverse.mp hp)).1)

def extend (l : Nat) (M : List Nat) := (M.map (fun p => p-1)).foldl Nat.lcm l

private theorem lcmSaving (M : List Nat) (l : Nat) (hl : 0 < l) (he : 2 ∣ l)
    (hm : ∀ p ∈ M, 2 ≤ p ∧ 2 ∣ p-1) :
    2^M.length * extend l M ≤ l * M.prod := by
  induction M generalizing l with
  | nil => simp [extend]
  | cons p ps ih =>
    obtain ⟨⟨hp, hev⟩, ht⟩ := List.forall_mem_cons.mp hm
    have hg : 2 ≤ Nat.gcd l (p-1) :=
      Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hl) (Nat.dvd_gcd he hev)
    have bound : 2 * Nat.lcm l (p-1) ≤ l * p := by
      apply Nat.le_trans (Nat.mul_le_mul_right _ hg)
      rw [Nat.gcd_mul_lcm]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have hi := ih (Nat.lcm l (p-1)) (Nat.lcm_pos hl (by omega))
      (Nat.dvd_trans he (Nat.dvd_lcm_left _ _)) ht
    rw [List.length_cons, List.prod_cons, Nat.pow_succ', Nat.mul_assoc]
    change 2 * (2^ps.length * extend (Nat.lcm l (p-1)) ps) ≤ _
    apply Nat.le_trans (Nat.mul_le_mul_left _ hi)
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ bound

private theorem evenPredecessors :
    primes.all (fun p => decide (2 ∣ p-1)) = true := by decide +kernel

theorem savingBound {M : List Nat} {l D : Nat} (hs : M.Sublist primes.reverse)
    (hl : 0 < l) (he : 2 ∣ l) (hd : extend l M = l * D) :
    2^M.length * D ≤ M.prod := by
  have hm : ∀ p ∈ M, 2 ≤ p ∧ 2 ∣ p-1 := by
    intro p hp
    have h := List.mem_reverse.mp (hs.subset hp)
    exact ⟨(prime p h).1, of_decide_eq_true (List.all_eq_true.mp evenPredecessors _ h)⟩
  have hc := lcmSaving M l hl he hm
  rw [hd, Nat.mul_left_comm] at hc
  exact Nat.le_of_mul_le_mul_left hc hl

theorem additionsBound (R : List Nat) {j : Nat} (hj : 8 ≤ j)
    (hp : ∀ q ∈ R, q ≤ 10^j) :
    R.prod ≤ 10^((j-8) * Count.largeCount R + 8 * R.length) := by
  induction R with
  | nil => simp [Count.largeCount]
  | cons q qs ih =>
    have hi := ih (List.forall_mem_cons.mp hp).2
    have hq := (List.forall_mem_cons.mp hp).1
    rw [List.length_cons, List.prod_cons]
    by_cases h : 100000000 < q
    · have he : Count.largeCount (q :: qs) = Count.largeCount qs + 1 := by
        simp [Count.largeCount, h]
      rw [he, Nat.mul_succ, Nat.mul_succ, show
          (j-8) * Count.largeCount qs + (j-8) + (8 * qs.length + 8) =
          j + ((j-8) * Count.largeCount qs + 8 * qs.length) by omega, Nat.pow_add]
      exact Nat.mul_le_mul hq hi
    · have he : Count.largeCount (q :: qs) = Count.largeCount qs := by
        simp [Count.largeCount, h]
      rw [he, Nat.mul_succ, show
          (j-8) * Count.largeCount qs + (8 * qs.length + 8) =
          8 + ((j-8) * Count.largeCount qs + 8 * qs.length) by omega, Nat.pow_add]
      exact Nat.mul_le_mul (show q ≤ 10^8 from Nat.le_of_not_gt h) hi

/-- Remaining inputs. The inequalities involving cost are exactly the two
cutoff bounds (24), with s = M.length and t = Count.largeCount R. -/
structure Inputs (p : Parameters) (n P H l D : Nat) (M R : List Nat) : Prop where
  common : H * R.prod = n
  reference : H * M.prod = g
  sublist : M.Sublist primes.reverse
  even : 2 ∣ l
  lcm : extend l M = lam
  ratio : l * D = lam
  congruence : ((H * l : Nat) : Int) ∣ (R.prod : Int) - (c : Int) * M.prod
  length : R.length ≤ M.length + p.h
  primes_le : ∀ q ∈ R, q ≤ P
  original : cost baseCosts M.length (Count.largeCount R) < base p
  enlarged : cost p.costs M.length (Count.largeCount R) < p.reserve

private theorem assemble {p : Parameters} {n P H l D : Nat} {M R : List Nat}
    (h : Inputs p n P H l D M R) (hj : 8 ≤ p.j) :
    Split n R.prod M.prod H l D M.length ∧
      Budget p M.length (Count.largeCount R) R.prod P := by
  have hpos : 0 < l * D := h.ratio.symm ▸ (by decide +kernel : 0 < lam)
  have hl : 0 < l := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.zero_mul] at hpos; exact Nat.lt_irrefl _ hpos)
  have hd : 0 < D := Nat.pos_of_ne_zero (fun e => by rw [e, Nat.mul_zero] at hpos; exact Nat.lt_irrefl _ hpos)
  have hv : 0 < M.prod := List.prod_pos_iff_forall_pos_nat.mpr
    (fun q hq => (bounds q (List.mem_reverse.mp (h.sublist.subset hq))).1)
  refine ⟨⟨h.common, h.reference, h.ratio, h.congruence, ⟨hv, hd⟩,
    savingBound h.sublist hl h.even (h.lcm.trans h.ratio.symm), omittedBound h.sublist⟩,
    h.original, h.enlarged, ?_⟩
  intro hp
  exact Nat.le_trans (additionsBound R hj (fun q hq => Nat.le_trans (h.primes_le q hq) hp))
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_left 8 h.length) _))

theorem products8146 {n P H l D : Nat} {M R : List Nat}
    (h : Inputs case8146 n P H l D M R) : 10^86566 < n ∧ 10^4762 < P :=
  (assemble h (by decide)).elim size8146

theorem products8266 {n P H l D : Nat} {M R : List Nat}
    (h : Inputs case8266 n P H l D M R) : 10^66501 < n ∧ 10^332 < P :=
  (assemble h (by decide)).elim size8266

#print axioms products8146
#print axioms products8266
end Giuga.AppendixA
