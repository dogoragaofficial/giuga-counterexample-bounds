import Local

/-!
A second prime threshold when the reciprocal estimates force many large
prime factors. The sieve only certifies an upper bound on the number of
primes in the open interval. It does not need to prove that any survivor
is prime.
-/
namespace Giuga.Second

private def windowOdds : List Nat :=
  (List.range 3115).map (fun i => 740001 + 2 * i)

/-- The odd trial divisors from 3 to 863. Divisibility by any of these
eliminates the candidate, whether or not the divisor itself is prime. -/
private def divisors : List Nat :=
  (List.range 431).map (fun i => 3 + 2 * i)

private def survivors : List Nat :=
  windowOdds.filter (fun p => p.gcd divisors.prod == 1)

/-- A prime above every entry of a positive list is coprime to its product.
Checking one gcd per candidate avoids thousands of separate divisions. -/
private theorem passes {p : Nat} (hp : Interval.Prime p) {ds : List Nat}
    (bounds : ∀ d ∈ ds, 0 < d ∧ d < p) : Nat.Coprime p ds.prod := by
  induction ds with
  | nil => exact Nat.coprime_one_right _
  | cons d ds ih =>
    obtain ⟨⟨hd, hlt⟩, hds⟩ := List.forall_mem_cons.mp bounds
    rw [List.prod_cons]
    refine Nat.Coprime.mul_right ?_ (ih hds)
    change p.gcd d = 1
    have hpos := Nat.gcd_pos_of_pos_right p hd
    have hle := Nat.le_of_dvd hd (Nat.gcd_dvd_right p d)
    have hnot : ¬ 2 ≤ p.gcd d := fun h =>
      hp.2 _ h (by omega) (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left p d))
    omega

private theorem window_size : survivors.length = 433 := by decide +kernel

/-- If at least 434 distinct factors exceed 740,000, one of them must
reach 746,231. The lower endpoint and upper endpoint are both excluded
from the finite sieve. -/
theorem wideWindow {n : Nat} {ps : List Nat} (h : Local.Factors n ps)
    (many : 434 ≤ (Interval.tail ps).length) : ∃ p ∈ ps, 746231 ≤ p := by
  apply Classical.byContradiction
  intro hneg
  have cover : Interval.tail ps ⊆ survivors := by
    intro p hp
    obtain ⟨hm, ht⟩ := List.mem_filter.mp hp
    have hlo : 740000 < p := of_decide_eq_true ht
    have hhi : p < 746231 := Nat.lt_of_not_ge (fun hge => hneg ⟨p, hm, hge⟩)
    have ho := h.odd p hm
    refine List.mem_filter.mpr ⟨?_, beq_iff_eq.mpr (passes (h.prime p hm) ?_)⟩
    · exact List.mem_map.mpr ⟨(p - 740001) / 2, List.mem_range.mpr (by omega), by omega⟩
    · intro d hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hd
      have := List.mem_range.mp hi
      omega
  have distinct : (Interval.tail ps).Nodup := h.nodup.sublist List.filter_sublist
  have hlen := distinct.length_le_of_subset cover
  rw [window_size] at hlen
  omega

end Giuga.Second

#print axioms Giuga.Second.wideWindow
