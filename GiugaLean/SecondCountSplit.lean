import SecondCountTail

/-!
Split off the large factors of the candidate first. No ordered tail or
per-case omission cap is required.
-/
namespace Giuga.Second

private theorem product_limit {xs : List Nat} {b : Nat} (h : ∀ p ∈ xs, p ≤ b) :
    xs.prod ≤ b ^ xs.length := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp h
    rw [List.prod_cons, List.length_cons, Nat.pow_succ, Nat.mul_comm p]
    exact Nat.mul_le_mul (ih ht) hp

/-- Check only the slope of the one budget line at the four possible
integer abscissae. No individual slack order statistics enter here. -/
theorem exponent_limit {s t : Nat} (cut : s + 115 * t ≤ 416) :
    7 + 12 * s + (14 * s + 28) * 3 ^ t ≤ 28453 := by
  have check : ∀ i : Fin 4,
      7 + 12 * (416 - 115 * i.val) + (14 * (416 - 115 * i.val) + 28) * 3 ^ i.val ≤
        28453 := by decide
  have hs : s ≤ 416 - 115 * t := by omega
  apply Nat.le_trans _ (check ⟨t, by omega⟩)
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 12 hs) _)
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hs) _))

private theorem size_limit {M A : List Nat} {t : Nat}
    (hm : ∀ p ∈ M, p ≤ 321053) (hu : ∀ p ∈ A, p ≤ 100000000)
    (hlen : A.length + t = M.length + 3) (cut : M.length + 115 * t ≤ 416) :
    10 ^ 7 * M.prod ^ 2 * (10 ^ 4 * (M.prod * A.prod)) ^ (3 ^ t) ≤ 10 ^ 28453 := by
  have hm' : M.prod ≤ 10 ^ (6 * M.length) := by
    rw [Nat.pow_mul]
    exact product_limit (fun p hp => Nat.le_trans (hm p hp) (by decide))
  have hu' : A.prod ≤ 10 ^ (8 * A.length) := by
    rw [Nat.pow_mul]
    exact product_limit hu
  have hbase : 10 ^ 4 * (M.prod * A.prod) ≤ 10 ^ (14 * M.length + 28) := by
    calc
      _ ≤ 10 ^ 4 * (10 ^ (6 * M.length) * 10 ^ (8 * A.length)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul hm' hu')
      _ = 10 ^ (4 + (6 * M.length + 8 * A.length)) := by rw [Nat.pow_add, Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 10 ^ 7 * (10 ^ (6 * M.length)) ^ 2 * (10 ^ (14 * M.length + 28)) ^ (3 ^ t) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm' 2))
        (Nat.pow_le_pow_left hbase _)
    _ = 10 ^ (7 + 6 * M.length * 2 + (14 * M.length + 28) * 3 ^ t) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by
      rw [show 6 * M.length * 2 = 12 * M.length by omega]
      exact exponent_limit cut)

/-- A list satisfying the critical count and the single budget cut forces
a small reference product.  All reference data are abstract parameters. -/
theorem small_reference {G S : List Nat} {g d : Nat}
    (hg : G.prod = g) (hd : total G = g + d) (ha : Spacing g d)
    (hG : G.Nodup) (hbound : ∀ p ∈ G, 0 < p ∧ p ≤ 321053) (hsize : G.length = 8135)
    (hS : S.Nodup) (hp : Positive S) (hid : total S = S.prod + 1)
    (hk : S.length = 8138)
    (cut : (G.filter (fun p => decide (p ∉ S))).length + 115 * Count.largeCount S ≤ 416) :
    g ≤ 10 ^ 28453 := by
  let L := S.filter (fun p => !decide (100000000 < p))
  let T := S.filter (fun p => decide (100000000 < p))
  let C := L.filter (fun p => decide (p ∈ G))
  let A := L.filter (fun p => !decide (p ∈ G))
  let M := G.filter (fun p => decide (p ∉ S))
  have hLT : (L ++ T).Perm S := by
    simpa [L, T] using List.filter_append_perm (fun p => !decide (100000000 < p)) S
  have hCA : (C ++ A).Perm L := List.filter_append_perm (fun p => decide (p ∈ G)) L
  have hST := (hCA.append_right T).trans hLT
  have hcommon : C.Perm (G.filter (fun p => decide (p ∈ S))) := by
    have hc : C.Nodup := List.filter_sublist.nodup (List.filter_sublist.nodup hS)
    apply (List.perm_ext_iff_of_nodup hc (List.filter_sublist.nodup hG)).mpr
    intro p
    by_cases h : p ∈ G
    · have hsmall : ¬ 100000000 < p := by have := (hbound p h).2; omega
      simp [C, L, h, hsmall]
    · simp [C, h]
  have hGM : (C ++ M).Perm G := by
    apply List.Perm.trans (hcommon.append_right M)
    simpa [M] using List.filter_append_perm (fun p => decide (p ∈ S)) G
  have hm : ∀ p ∈ M, 0 < p ∧ p ≤ 321053 :=
    fun p h => hbound p (List.mem_filter.mp h).1
  have hl : ∀ p ∈ L, 0 < p ∧ p ≤ 100000000 := by
    intro p h
    obtain ⟨h₁, h₂⟩ := List.mem_filter.mp h
    exact ⟨hp p h₁, by simpa using h₂⟩
  have hA : ∀ p ∈ A, 0 < p ∧ p ≤ 100000000 := fun p h => hl p (List.mem_filter.mp h).1
  have hc : Positive C := fun p h => (hl p (List.mem_filter.mp h).1).1
  have ht : Positive T := fun p h => hp p (List.mem_filter.mp h).1
  change M.length + 115 * T.length ≤ 416 at cut
  have hlen : A.length + T.length = M.length + 3 := by
    have h₁ := hST.length_eq
    have h₂ := hGM.length_eq
    simp only [List.length_append, hk, hsize] at h₁ h₂
    omega
  have hs := envelope hc (M := M) (A := A) (T := T) (fun p h => (hm p h).1)
    ((perm_prod hGM).trans hg) ((perm_total hGM).trans hd) ha
    (fun p h => (hA p h).1) ht (by rw [perm_total hST, perm_prod hST, hid]) rfl (by omega)
  exact Nat.le_trans hs (size_limit (fun p h => (hm p h).2) (fun p h => (hA p h).2) hlen cut)

end Giuga.Second
