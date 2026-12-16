import FundingData
import SystemsProof

/-!
Validate the order, exponent and logarithm conditions for the two concrete
mixed designs. The two pairwise checks use the
compiled evaluator. Logarithm inequalities are deduced from positive bases,
not from floating-point measurements.
-/
namespace Giuga.Funding

open Giuga.Average Giuga.Systems

set_option maxHeartbeats 10000000
set_option exponentiation.threshold 65536

local instance (a b : Layer) : Decidable (Layer.order a b) := by
  unfold Layer.order
  infer_instance

private theorem layer_bounds {as : List Layer}
    (h : as.all (fun a => decide (0 < a.k) && decide (0 < a.r)) = true) :
    (∀ a ∈ as, 0 < a.k) ∧ (∀ a ∈ as, 2 ^ log a.r ≤ a.r ^ L) := by
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨fun a ha => (h a ha).1, fun a ha => LogFloor.rawLower_bound (h a ha).2⟩

theorem small_order : smallLayers.Pairwise Layer.order := by native_decide
theorem high_order : highLayers.Pairwise Layer.order := by native_decide

private theorem small_pos :
    smallLayers.all (fun a => decide (0 < a.k) && decide (0 < a.r)) = true :=
  by decide +kernel

private theorem high_pos :
    highLayers.all (fun a => decide (0 < a.k) && decide (0 < a.r)) = true :=
  by decide +kernel

theorem small_powers : ∀ a ∈ smallLayers, 0 < a.k := (layer_bounds small_pos).1
theorem high_powers : ∀ a ∈ highLayers, 0 < a.k := (layer_bounds high_pos).1

theorem small_white : ∀ a ∈ smallLayers, 2 ^ log a.r ≤ a.r ^ L := (layer_bounds small_pos).2
theorem high_white : ∀ a ∈ highLayers, 2 ^ log a.r ≤ a.r ^ L := (layer_bounds high_pos).2

theorem small_black : ∀ u ∈ smallRows, ∀ p ∈ u.C, 2 ^ log p ≤ p ^ L :=
  fun u hu p hp => LogFloor.rawLower_bound ((checkedSmall u hu).pos p hp)
theorem high_black : ∀ u ∈ highRows, ∀ p ∈ u.C, 2 ^ log p ≤ p ^ L :=
  fun u hu p hp => LogFloor.rawLower_bound ((checkedHigh u hu).pos p hp)

end Giuga.Funding
