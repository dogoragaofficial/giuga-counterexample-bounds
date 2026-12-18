import KernelBlackCore
import KernelEuclid
import KernelSystemChecks

/-!
A hand-sized system for the release replay. For the entries 2 and 3,
g = 6 and d = 5. Take ell = 5 and c = 11. Then N = 30, M = 180, and
30 / 11 has continued fraction [2,1,2,1,2]. Each initial pair of
digits [2,1] contributes the matrix with rows (3,2) and (1,1).
The negative tests change individual certificate conditions.
-/
namespace Giuga.SystemTests
open Giuga.Systems.Kernel

private def packed := 2 + (3 <<< 20 : Nat)
private def sample : Average.Row := ⟨Systems.unpack 2 packed, 5, 11, 1, 8⟩
private def block : Nat := 3 + (2 <<< 26) + (1 <<< 52) + (1 <<< 78)
private def code := block + (block <<< 104)

example : Average.Checked sample :=
  assemble (g := 6) (d := 5)
    (Black.sound (n := 2) (z := packed) (by decide +kernel))
    (by decide +kernel)
    (Euclid.Kernel.of_cert (n := 2) (code := code) (last := 2) (by decide +kernel))

-- Incorrect product, reciprocal numerator, duplicate entries and a zero.
example : Black.check 2 packed 7 5 = false := by decide +kernel
example : Black.check 2 packed 6 7 = false := by decide +kernel
example : Black.check 2 (3 + (3 <<< 20)) 9 6 = false := by decide +kernel
example : Black.check 2 (3 <<< 20) 0 3 = false := by decide +kernel

-- One residue wrong at a time, then the bit bound and the upper bound on c.
example : arithmetic { sample with c := 1 } 6 5 = false := by decide +kernel
example : arithmetic { sample with c := 17 } 6 5 = false := by decide +kernel
example : arithmetic { sample with bits := 7 } 6 5 = false := by decide +kernel
example : arithmetic { sample with c := 41 } 6 5 = false := by decide +kernel

-- The two blocks are accepted exactly at the entry bound. Test a malformed
-- determinant, a smaller bound, an endpoint mismatch and invalid termination.
example : Euclid.Kernel.check 3 30 11 2 code 2 = true := by decide +kernel
example : Euclid.Kernel.check 4 30 11 2 (code+1) 2 = false := by decide +kernel
example : Euclid.Kernel.check 2 30 11 2 code 2 = false := by decide +kernel
example : Euclid.Kernel.check 3 31 11 2 code 2 = false := by decide +kernel
example : Euclid.Kernel.check 3 19 7 2 code 1 = false := by decide +kernel
example : Euclid.Kernel.check 3 30 11 0 code 2 = false := by decide +kernel

end Giuga.SystemTests
