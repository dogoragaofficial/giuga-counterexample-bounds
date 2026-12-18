import KernelBlackCore
import KernelSystemNumbers

namespace Giuga.Systems.Kernel
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem high0Black :
    high0.C.prod = high0G ∧ Mixed.delta high0.C high0G = high0D ∧
    (∀ p ∈ high0.C, 0 < p) ∧ high0.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high1Black :
    high1.C.prod = high1G ∧ Mixed.delta high1.C high1G = high1D ∧
    (∀ p ∈ high1.C, 0 < p) ∧ high1.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high2Black :
    high2.C.prod = high2G ∧ Mixed.delta high2.C high2G = high2D ∧
    (∀ p ∈ high2.C, 0 < p) ∧ high2.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high3Black :
    high3.C.prod = high3G ∧ Mixed.delta high3.C high3G = high3D ∧
    (∀ p ∈ high3.C, 0 < p) ∧ high3.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high4Black :
    high4.C.prod = high4G ∧ Mixed.delta high4.C high4G = high4D ∧
    (∀ p ∈ high4.C, 0 < p) ∧ high4.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high5Black :
    high5.C.prod = high5G ∧ Mixed.delta high5.C high5G = high5D ∧
    (∀ p ∈ high5.C, 0 < p) ∧ high5.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high6Black :
    high6.C.prod = high6G ∧ Mixed.delta high6.C high6G = high6D ∧
    (∀ p ∈ high6.C, 0 < p) ∧ high6.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high7Black :
    high7.C.prod = high7G ∧ Mixed.delta high7.C high7G = high7D ∧
    (∀ p ∈ high7.C, 0 < p) ∧ high7.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high8Black :
    high8.C.prod = high8G ∧ Mixed.delta high8.C high8G = high8D ∧
    (∀ p ∈ high8.C, 0 < p) ∧ high8.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem high9Black :
    high9.C.prod = high9G ∧ Mixed.delta high9.C high9G = high9D ∧
    (∀ p ∈ high9.C, 0 < p) ∧ high9.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

end Giuga.Systems.Kernel

#print axioms Giuga.Systems.Kernel.high0Black
#print axioms Giuga.Systems.Kernel.high1Black
#print axioms Giuga.Systems.Kernel.high2Black
#print axioms Giuga.Systems.Kernel.high3Black
#print axioms Giuga.Systems.Kernel.high4Black
#print axioms Giuga.Systems.Kernel.high5Black
#print axioms Giuga.Systems.Kernel.high6Black
#print axioms Giuga.Systems.Kernel.high7Black
#print axioms Giuga.Systems.Kernel.high8Black
#print axioms Giuga.Systems.Kernel.high9Black
