import FundingReplay
import FundingLogs
import GraphChecks

/-! Complete mixed-system funding certificates for the two branches. -/
namespace Giuga.Funding

open Giuga.Product Giuga.Average Giuga.Systems

theorem all_small : ∃ rows as lg, Tables small Graph.Small.w rows as lg :=
  ⟨smallRows, smallLayers, log, checkedSmall,
    by decide +kernel, by decide +kernel, small_order, small_powers,
    small_white, small_black, small_alloc Graph.Small.pool_nodup, small_credits⟩

theorem all_high : ∃ rows as lg, Tables high Graph.High.w rows as lg :=
  ⟨highRows, highLayers, log, checkedHigh,
    by decide +kernel, by decide +kernel, high_order, high_powers,
    high_white, high_black, high_alloc Graph.High.pool_nodup, high_credits⟩

end Giuga.Funding
#print axioms Giuga.Funding.all_small
#print axioms Giuga.Funding.all_high
