import AppendixCScanCore

/-! This is the single compiled decision in the Appendix C.1 proof.
It checks all residues and all quotient blocks, with no external input. -/
namespace Giuga.AppendixC.Sieve
theorem scanned : run (core.map prepare) (solo.map prepareRow) = true := by
  native_decide

end Giuga.AppendixC.Sieve
#print axioms Giuga.AppendixC.Sieve.scanned
