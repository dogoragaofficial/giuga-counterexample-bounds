import OtherProof
import Other0
import Other1
import Other2
import Other3
import Other4
import Other5

/-!
For the 14 noncritical small-prime choices, six star packings suffice.
This alternative to the original graph calculation uses the slightly
weaker price bound 999500000000 / 10^12. Adding the maximum contribution
from the 14 possible larger primes still leaves the reciprocal sum below 1.
-/
namespace Giuga.Other

set_option exponentiation.threshold 500000
set_option maxHeartbeats 10000000

private theorem cover0 : covers [3] [] Case0.mask = true := by decide +kernel
private theorem cover1 : covers [5] [3, 7] Case1.mask = true := by decide +kernel
private theorem cover2 : covers [5, 7] [3, 13] Case2.mask = true := by decide +kernel
private theorem cover3 : covers [7] [3, 5, 11] Case3.mask = true := by decide +kernel
private theorem cover4 : covers [7, 11] [3, 5] Case4.mask = true := by decide +kernel
private theorem cover5 : covers [] [3, 5, 7] Case5.mask = true := by decide +kernel

theorem noncore {n : Nat} {ps : List Nat} (h : Local.Factors n ps)
    (hnc : ¬ Interval.Core ps) :
    paid (ps.filter (fun p => p ≤ 740000)) ≤ 999500000000 := by
  by_cases h3 : 3 ∈ ps
  · exact Nat.le_trans (certificate_bound cover0 Case0.certified h
      (by simp [h3]) (by simp)) (by decide)
  by_cases h5 : 5 ∈ ps
  · by_cases h7 : 7 ∈ ps
    · have h13 : 13 ∉ ps := fun hp => hnc ⟨h5, h7, hp⟩
      exact Nat.le_trans (certificate_bound cover2 Case2.certified h
        (by simp [h5, h7]) (by simp [h3, h13])) (by decide)
    · exact Nat.le_trans (certificate_bound cover1 Case1.certified h
        (by simp [h5]) (by simp [h3, h7])) (by decide)
  by_cases h7 : 7 ∈ ps
  · by_cases h11 : 11 ∈ ps
    · exact Nat.le_trans (certificate_bound cover4 Case4.certified h
        (by simp [h7, h11]) (by simp [h3, h5])) (by decide)
    · exact Nat.le_trans (certificate_bound cover3 Case3.certified h
        (by simp [h7]) (by simp [h3, h5, h11])) (by decide)
  · exact Nat.le_trans (certificate_bound cover5 Case5.certified h
      (by simp) (by simp [h3, h5, h7])) (by decide)

/-- Every branch missing at least one of 5, 7, 13 already satisfies the bound. -/
theorem largest_noncore {n : Nat} {ps : List Nat} (h : Local.Factors n ps)
    (hnc : ¬ Interval.Core ps) : ∃ p ∈ ps, 740189 ≤ p := by
  apply Classical.byContradiction
  intro hneg
  exact contradiction h (noncore h hnc) (fun p hp =>
    Nat.lt_of_not_ge (fun hge => hneg ⟨p, hp, hge⟩))

/-- The remaining premise concerns only products on the critical branch. -/
theorem largest {n : Nat} {ps : List Nat} (h : Local.Factors n ps)
    (hprod : Interval.Core ps → 10^41 < (Interval.tail ps).prod) :
    ∃ p ∈ ps, 740189 ≤ p := by
  by_cases hc : Interval.Core ps
  · apply Classical.byContradiction
    intro hneg
    have hsmall : ∀ p ∈ ps, p < 740189 :=
      fun p hp => Nat.lt_of_not_ge (fun hge => hneg ⟨p, hp, hge⟩)
    exact Nat.lt_asymm (hprod hc)
      (Interval.small_core_product h.nodup h.prime h.compat hsmall hc)
  · exact largest_noncore h hc

end Giuga.Other
