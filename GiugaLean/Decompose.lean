import Count
import Reference
import Recurrence

/-!
# Passing from a prime list to the recurrence

Split the reference list G and the candidate list S by membership, then sort
the large additions. The cofactor sums of the two original lists imply the
two cleared reciprocal identities used by `Giuga.Recurrence`.
-/
namespace Giuga.Decompose
open Recurrence

theorem scaled_sum {xs : List Nat} (h : ∀ p ∈ xs, 0 < p) (k : Nat) :
    Count.cofactorSum (k * xs.prod) xs = k * num xs := by
  induction xs generalizing k with
  | nil => simp [Count.cofactorSum, num]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp h
    have hc : k * p * ps.prod / p = k * ps.prod :=
      Nat.div_eq_of_eq_mul_left hp (by grind only)
    rw [List.prod_cons, ← Nat.mul_assoc]
    change k * p * ps.prod / p + Count.cofactorSum (k * p * ps.prod) ps = _
    rw [hc, ih ht, num, Nat.mul_add, Nat.mul_assoc]

theorem num_eq_sum {xs : List Nat} (h : ∀ p ∈ xs, 0 < p) :
    num xs = Count.cofactorSum xs.prod xs := by
  simpa only [Nat.one_mul] using (scaled_sum h 1).symm

theorem perm {xs ys : List Nat} (h : xs.Perm ys) :
    xs.prod = ys.prod ∧ num xs = num ys := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons p _ ih => simp only [List.prod_cons, num, ih.1, ih.2, and_self]
  | swap p q ps =>
    simp only [List.prod_cons, num]
    constructor <;> grind only
  | trans _ _ h1 h2 => exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem intersection {G S : List Nat} (hG : G.Nodup) (hS : S.Nodup) :
    (G.filter (fun p => decide (p ∈ S))).Perm (S.filter (fun p => decide (p ∈ G))) := by
  apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hG)
    (List.filter_sublist.nodup hS)).mpr
  intro p
  simp [and_comm]

private theorem sorted (xs : List Nat) : xs.mergeSort.Pairwise (· ≤ ·) := by
  have ht : ∀ a b c : Nat, decide (a ≤ b) = true → decide (b ≤ c) = true →
      decide (a ≤ c) = true := by simp; omega
  have ht' : ∀ a b : Nat, (decide (a ≤ b) || decide (b ≤ a)) = true := by simp; omega
  exact List.Pairwise.imp (fun h => of_decide_eq_true h)
    (List.pairwise_mergeSort (le := fun a b => decide (a ≤ b)) ht ht' xs)

def buildFrom {G S : List Nat} {n s t g delta : Nat}
    (hG : G.Nodup) (hb : ∀ p ∈ G, 0 < p ∧ p ≤ 321053)
    (hg : G.prod = g) (hsur : Count.cofactorSum g G = g + delta)
    (hGlen : G.length = 8135)
    (hd : S.Nodup) (hp : ∀ p ∈ S, 0 < p) (hprod : S.prod = n)
    (hid : Count.cofactorSum n S = 1 * n + 1) (hlen : S.length = 8138)
    (hs : s = (G.filter (fun p => decide (p ∉ S))).length)
    (ht : t = Count.largeCount S) : Input s t g delta := by
  let common := G.filter (fun p => decide (p ∈ S))
  let missing := G.filter (fun p => decide (p ∉ S))
  let added := S.filter (fun p => decide (p ∉ G))
  let small := added.filter (fun p => decide (p ≤ 100000000))
  let big := added.filter (fun p => decide (100000000 < p))
  let tail := big.mergeSort
  have hGM : (common ++ missing).Perm G := by
    simpa [common, missing] using List.filter_append_perm (fun p => decide (p ∈ S)) G
  have hCA : (common ++ added).Perm S := by
    apply List.Perm.trans ((intersection hG hd).append_right added)
    simpa [added] using List.filter_append_perm (fun p => decide (p ∈ G)) S
  have hAT : (small ++ tail).Perm added := by
    apply List.Perm.trans (List.Perm.append_left small (List.mergeSort_perm big _))
    have hperm := List.filter_append_perm (fun p => decide (p ≤ 100000000)) added
    have heq : (fun p : Nat => !decide (p ≤ 100000000)) = (fun p => decide (100000000 < p)) := by
      funext p
      by_cases h : 100000000 < p
      · simp [h, Nat.not_le.mpr h]
      · simp [h, Nat.le_of_not_gt h]
    rw [heq] at hperm
    exact hperm
  have hST := (List.Perm.append_left common hAT).trans hCA
  have hbig : big = S.filter (fun p => decide (100000000 < p)) := by
    unfold big added
    rw [List.filter_filter]
    apply List.filter_congr
    intro p _
    by_cases h : p ∈ G
    · have hlt : ¬ 100000000 < p := by have := (hb p h).2; omega
      simp [hlt]
    · simp [h]
  have htail : tail.length = t := by
    rw [ht, Count.largeCount, ← hbig]
    exact (List.mergeSort_perm big _).length_eq
  have hm : missing.length = s := hs.symm
  have hsmall : small.length + t = s + 3 := by
    have h₁ := hGM.length_eq
    have h₂ := hST.length_eq
    simp only [List.length_append, htail, hm, hlen, hGlen] at h₁ h₂
    omega
  refine {
    common := common
    missing := missing
    small := small
    tail := tail
    missingLen := hm
    smallLen := hsmall
    tailLen := htail
    missingBounds := fun p h => hb p (List.mem_filter.mp h).1
    smallBounds := ?_
    tailPos := ?_
    sorted := sorted big
    reference := ((perm hGM).1.trans hg).symm
    surplus := ?_
    reciprocal := ?_
  }
  · intro p h
    obtain ⟨hadded, hle⟩ := List.mem_filter.mp h
    exact ⟨hp p (List.mem_filter.mp hadded).1, of_decide_eq_true hle⟩
  · intro p h
    have h' : p ∈ big := List.mem_mergeSort.mp h
    rw [hbig] at h'
    exact hp p (List.mem_filter.mp h').1
  · rw [(perm hGM).2, num_eq_sum (fun p h => (hb p h).1), hg, hsur]
  · rw [(perm hST).2, (perm hST).1, num_eq_sum hp, hprod, hid, Nat.one_mul]

/-- The actual reference list discharges all the fixed inputs to `buildFrom`. -/
def build {S : List Nat} {n s t : Nat}
    (hd : S.Nodup) (hp : ∀ p ∈ S, 0 < p) (hprod : S.prod = n)
    (hid : Count.cofactorSum n S = 1 * n + 1) (hlen : S.length = 8138)
    (hs : s = (Reference.primes.filter (fun p => decide (p ∉ S))).length)
    (ht : t = Count.largeCount S) : Input s t Reference.g Reference.delta :=
  buildFrom Reference.distinct Reference.bounds Reference.product_eq
    Reference.cofactor_eq Reference.primes_length hd hp hprod hid hlen hs ht

end Giuga.Decompose
