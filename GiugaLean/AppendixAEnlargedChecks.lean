import AppendixAEnlargedCosts

/-!
Numerical witnesses for both cutoffs. The kernel checks the capacity
and divisibility of every repriced row and compares the sorted slack
prefix with the exact packed costs used by AppendixA.lean.
-/
namespace Giuga.AppendixA.Enlarged

set_option maxHeartbeats 60000000
set_option maxRecDepth 100000

theorem cert8146 : Certificate 334000 8146 84968636611 case8146 := by
  constructor <;> decide +kernel

theorem cert8266 : Certificate 368000 8266 313802422681 case8266 := by
  constructor <;> decide +kernel

end Giuga.AppendixA.Enlarged

#print axioms Giuga.AppendixA.Enlarged.cert8146
#print axioms Giuga.AppendixA.Enlarged.cert8266
