import KernelSystemNumbers
import Euclid

/-!
Test the two congruences, separation of the moduli and size conditions
on the original rows. The caller must prove that the two supplied numbers
are the product and unreduced reciprocal sum for the actual list.
The Euclidean bound is supplied separately as a proof of Good.
-/
namespace Giuga.Systems.Kernel
open Giuga.Average

set_option exponentiation.threshold 1000000
set_option maxHeartbeats 8000000
set_option Elab.async false

def arithmetic (u : Row) (g d : Nat) : Bool :=
  decide (g.gcd u.ell = 1) &&
  decide (0 < u.ell) &&
  decide ((u.c * d) % g = 1 % g) &&
  decide ((u.c * g) % u.ell = 1 % u.ell) &&
  decide (g * (g * u.ell) < 2 ^ u.bits) &&
  decide (u.c ≤ g * u.ell)

theorem assemble {u : Row} {g d : Nat}
    (black : u.C.prod = g ∧ Mixed.delta u.C g = d ∧
      (∀ p ∈ u.C, 0 < p) ∧ u.C.Pairwise Nat.Coprime)
    (arith : arithmetic u g d = true)
    (cf : Euclid.Good 47438781 (g * u.ell) u.c) : Checked u := by
  obtain ⟨hg, hd, pos, cop⟩ := black
  simp only [arithmetic, Bool.and_eq_true, decide_eq_true_eq] at arith
  obtain ⟨⟨⟨⟨⟨sep, hp⟩, first⟩, second⟩, size⟩, hle⟩ := arith
  refine ⟨cop, pos, ?_, hp, ?_, ?_, ?_, ?_⟩
  · rw [hg]
    exact sep
  · rw [hg, hd]
    exact first
  · rw [hg]
    exact second
  · rw [Row.M, hg]
    exact size
  · unfold Row.N
    rw [hg]
    exact Euclid.distance cf hle (by decide)

theorem small0Arithmetic : arithmetic small0 small0G small0D = true := by decide +kernel
theorem small1Arithmetic : arithmetic small1 small1G small1D = true := by decide +kernel
theorem small2Arithmetic : arithmetic small2 small2G small2D = true := by decide +kernel
theorem small3Arithmetic : arithmetic small3 small3G small3D = true := by decide +kernel
theorem small4Arithmetic : arithmetic small4 small4G small4D = true := by decide +kernel
theorem small5Arithmetic : arithmetic small5 small5G small5D = true := by decide +kernel
theorem small6Arithmetic : arithmetic small6 small6G small6D = true := by decide +kernel
theorem small7Arithmetic : arithmetic small7 small7G small7D = true := by decide +kernel
theorem small8Arithmetic : arithmetic small8 small8G small8D = true := by decide +kernel
theorem small9Arithmetic : arithmetic small9 small9G small9D = true := by decide +kernel
theorem high0Arithmetic : arithmetic high0 high0G high0D = true := by decide +kernel
theorem high1Arithmetic : arithmetic high1 high1G high1D = true := by decide +kernel
theorem high2Arithmetic : arithmetic high2 high2G high2D = true := by decide +kernel
theorem high3Arithmetic : arithmetic high3 high3G high3D = true := by decide +kernel
theorem high4Arithmetic : arithmetic high4 high4G high4D = true := by decide +kernel
theorem high5Arithmetic : arithmetic high5 high5G high5D = true := by decide +kernel
theorem high6Arithmetic : arithmetic high6 high6G high6D = true := by decide +kernel
theorem high7Arithmetic : arithmetic high7 high7G high7D = true := by decide +kernel
theorem high8Arithmetic : arithmetic high8 high8G high8D = true := by decide +kernel
theorem high9Arithmetic : arithmetic high9 high9G high9D = true := by decide +kernel

end Giuga.Systems.Kernel
#print axioms Giuga.Systems.Kernel.assemble
#print axioms Giuga.Systems.Kernel.small0Arithmetic
#print axioms Giuga.Systems.Kernel.high9Arithmetic
