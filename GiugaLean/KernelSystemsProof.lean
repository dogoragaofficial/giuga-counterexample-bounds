import KernelBlack
import KernelSystemChecks
import KernelCF

/-!
The archived proof checks the same two lists with compiled evaluation.
For each original row, combine its product and reciprocal sum, modular
arithmetic and Euclidean certificate. SupplementAudit compares both
resulting theorem types with the archived versions.
-/
namespace Giuga.Systems.Kernel
open Giuga.Average

theorem checkedSmall : ∀ u ∈ smallRows, Checked u := by
  rw [smallRows]
  refine List.forall_mem_cons.mpr ⟨assemble small0Black small0Arithmetic small0Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small1Black small1Arithmetic small1Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small2Black small2Arithmetic small2Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small3Black small3Arithmetic small3Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small4Black small4Arithmetic small4Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small5Black small5Arithmetic small5Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small6Black small6Arithmetic small6Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small7Black small7Arithmetic small7Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small8Black small8Arithmetic small8Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble small9Black small9Arithmetic small9Good, ?_⟩
  simp

theorem checkedHigh : ∀ u ∈ highRows, Checked u := by
  rw [highRows]
  refine List.forall_mem_cons.mpr ⟨assemble high0Black high0Arithmetic high0Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high1Black high1Arithmetic high1Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high2Black high2Arithmetic high2Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high3Black high3Arithmetic high3Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high4Black high4Arithmetic high4Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high5Black high5Arithmetic high5Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high6Black high6Arithmetic high6Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high7Black high7Arithmetic high7Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high8Black high8Arithmetic high8Good, ?_⟩
  refine List.forall_mem_cons.mpr ⟨assemble high9Black high9Arithmetic high9Good, ?_⟩
  simp

end Giuga.Systems.Kernel

#print axioms Giuga.Systems.Kernel.checkedSmall
#print axioms Giuga.Systems.Kernel.checkedHigh
