import SecondPrimeWindow
import OtherProof
import Other0
import Other1
import Other2
import Other3
import Other4
import Other5

/-!
Recover the three required factors in order 7, 5, 13. Only the six raw
star packings and the general mask soundness theorem are needed here.
-/
namespace Giuga.Second
open Product Other

set_option exponentiation.threshold 500000
set_option maxHeartbeats 10000000

private theorem mask₀ : covers [3] [] Case0.mask = true := by decide +kernel
private theorem mask₁ : covers [5] [3, 7] Case1.mask = true := by decide +kernel
private theorem mask₂ : covers [5, 7] [3, 13] Case2.mask = true := by decide +kernel
private theorem mask₃ : covers [7] [3, 5, 11] Case3.mask = true := by decide +kernel
private theorem mask₄ : covers [7, 11] [3, 5] Case4.mask = true := by decide +kernel
private theorem mask₅ : covers [] [3, 5, 7] Case5.mask = true := by decide +kernel

private theorem starFees (xs : List Nat) :
    total xs (fee 1000000000000) = paid xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => rw [total_cons, paid, ih]; rfl

/-- Without any upper cutoff, a missing core prime forces at least
434 prime factors above 740000. -/
theorem coreOrMany {n : Nat} {ps : List Nat} (h : Local.Factors n ps)
    (hr : n < total ps (fun p => n/p)) :
    Interval.Core ps ∨ 434 ≤ (tail ps).length := by
  by_cases cheap : paid (low ps) ≤ 999413908787
  · right
    have cap : 740000 * total (low ps) (fee 1000000000000) ≤ 739567 * 1000000000000 := by
      rw [starFees]
      omega
    have := pressure h hr (by decide : 0 < 1000000000000) cap
    omega
  left
  have expensive := Nat.lt_of_not_ge cheap
  have reject : ∀ {yes no : List Nat} {m k : Nat}, covers yes no m = true →
      Good m k → k ≤ 999413908787 →
      (∀ p ∈ yes, p ∈ ps) → (∀ p ∈ no, p ∉ ps) → False := by
    intro yes no m k covering good budget present absent
    exact Nat.not_le_of_lt expensive
      (Nat.le_trans (certificate_bound covering good h present absent) budget)
  have h3 : 3 ∉ ps := fun hp =>
    reject mask₀ Case0.certified (by decide) (by simp [hp]) (by simp)
  have h7 : 7 ∈ ps := by
    apply Classical.byContradiction
    intro hn7
    by_cases h5 : 5 ∈ ps
    · exact reject mask₁ Case1.certified (by decide) (by simp [h5]) (by simp [h3, hn7])
    · exact reject mask₅ Case5.certified (by decide) (by simp) (by simp [h3, h5, hn7])
  have h5 : 5 ∈ ps := by
    apply Classical.byContradiction
    intro hn5
    by_cases h11 : 11 ∈ ps
    · exact reject mask₄ Case4.certified (by decide) (by simp [h7, h11]) (by simp [h3, hn5])
    · exact reject mask₃ Case3.certified (by decide) (by simp [h7]) (by simp [h3, hn5, h11])
  refine ⟨h5, h7, Classical.byContradiction fun hn13 => ?_⟩
  exact reject mask₂ Case2.certified (by decide) (by simp [h5, h7]) (by simp [h3, hn13])

theorem forceCore {n : Nat} {ps : List Nat} (h : Local.Factors n ps)
    (hr : n < total ps (fun p => n/p)) (hw : tail ps ⊆ oddWindow) :
    Interval.Core ps := by
  have hn : (tail ps).Nodup := h.nodup.sublist List.filter_sublist
  have hlen := hn.length_le_of_subset hw
  rw [oddWindow, List.length_map, List.length_range] at hlen
  exact (coreOrMany h hr).resolve_right (by omega)

end Giuga.Second
