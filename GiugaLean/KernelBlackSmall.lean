import KernelBlackCore
import KernelSystemNumbers

namespace Giuga.Systems.Kernel
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem small0Black :
    small0.C.prod = small0G ∧ Mixed.delta small0.C small0G = small0D ∧
    (∀ p ∈ small0.C, 0 < p) ∧ small0.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small1Black :
    small1.C.prod = small1G ∧ Mixed.delta small1.C small1G = small1D ∧
    (∀ p ∈ small1.C, 0 < p) ∧ small1.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small2Black :
    small2.C.prod = small2G ∧ Mixed.delta small2.C small2G = small2D ∧
    (∀ p ∈ small2.C, 0 < p) ∧ small2.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small3Black :
    small3.C.prod = small3G ∧ Mixed.delta small3.C small3G = small3D ∧
    (∀ p ∈ small3.C, 0 < p) ∧ small3.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small4Black :
    small4.C.prod = small4G ∧ Mixed.delta small4.C small4G = small4D ∧
    (∀ p ∈ small4.C, 0 < p) ∧ small4.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small5Black :
    small5.C.prod = small5G ∧ Mixed.delta small5.C small5G = small5D ∧
    (∀ p ∈ small5.C, 0 < p) ∧ small5.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small6Black :
    small6.C.prod = small6G ∧ Mixed.delta small6.C small6G = small6D ∧
    (∀ p ∈ small6.C, 0 < p) ∧ small6.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small7Black :
    small7.C.prod = small7G ∧ Mixed.delta small7.C small7G = small7D ∧
    (∀ p ∈ small7.C, 0 < p) ∧ small7.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small8Black :
    small8.C.prod = small8G ∧ Mixed.delta small8.C small8G = small8D ∧
    (∀ p ∈ small8.C, 0 < p) ∧ small8.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

theorem small9Black :
    small9.C.prod = small9G ∧ Mixed.delta small9.C small9G = small9D ∧
    (∀ p ∈ small9.C, 0 < p) ∧ small9.C.Pairwise Nat.Coprime := by
  apply Black.sound
  decide +kernel

end Giuga.Systems.Kernel

#print axioms Giuga.Systems.Kernel.small0Black
#print axioms Giuga.Systems.Kernel.small1Black
#print axioms Giuga.Systems.Kernel.small2Black
#print axioms Giuga.Systems.Kernel.small3Black
#print axioms Giuga.Systems.Kernel.small4Black
#print axioms Giuga.Systems.Kernel.small5Black
#print axioms Giuga.Systems.Kernel.small6Black
#print axioms Giuga.Systems.Kernel.small7Black
#print axioms Giuga.Systems.Kernel.small8Black
#print axioms Giuga.Systems.Kernel.small9Black
