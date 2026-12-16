import Count

/-!
One supporting line for the allocation polytope. Sum the individual receipts
column by column. Each row pays at most its capacity, with an explicit charge
for omission and a correction per row. Only the rank-70 input will be used.
-/
namespace Giuga.Second
open Count

private theorem split_sum (S : List Nat) (f g : Nat → Nat) :
    (S.map (fun p => f p + g p)).sum = (S.map f).sum + (S.map g).sum := by
  induction S with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons,
      List.sum_cons, List.sum_cons, ih]
    omega

private theorem once {S : List Nat} (hd : S.Nodup) (x w : Nat) :
    (S.map (fun p => selected [p] x w)).sum = selected S x w := by
  induction S with
  | nil => simp [selected]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.nodup_cons.mp hd
    rw [List.map_cons, List.sum_cons, ih ht]
    by_cases h : x = p
    · subst x
      simp [selected, hp]
    · simp [selected, h]

private theorem payments {S : List Nat} (hd : S.Nodup) (hn : normal S)
    (x : Nat) (E : List (Nat × Nat)) (he : ∀ e ∈ E, x ∣ e.1 - 1) :
    (S.map (fun p => paid [p] E)).sum ≤
      if x ∈ S then 0 else (E.map Prod.snd).sum := by
  induction E with
  | nil =>
    have zero : (S.map (fun _ => (0 : Nat))).sum = 0 := by
      clear hd hn he
      induction S <;> simp_all
    simp [paid, zero]
  | cons e es ih =>
    obtain ⟨hx, hrest⟩ := List.forall_mem_cons.mp he
    have tail := ih hrest
    simp only [paid, List.map_cons, List.sum_cons] at tail ⊢
    rw [split_sum, once hd]
    by_cases h : x ∈ S
    · have hnot : e.1 ∉ S := fun hm => hn x h e.1 hm hx
      simp only [ite_eq_left h] at tail ⊢
      simpa [selected, hnot] using tail
    · simp only [ite_eq_right h] at tail ⊢
      exact Nat.add_le_add (by unfold selected; split <;> omega) tail

/-- All singleton claims summed across the candidate, plus one common price
for each absent row, are bounded by capacity plus the total shortfall. -/
private theorem priced {S : List Nat} (hd : S.Nodup) (hn : normal S)
    (a : Nat) (R : List Row) (hv : ∀ r ∈ R, r.Valid) :
    (S.map (fun p => claimed [p] R)).sum + a * missing S R ≤
      capacitySum R + shortfall a R := by
  induction R with
  | nil =>
    have zero : (S.map (fun _ => (0 : Nat))).sum = 0 := by
      clear hd hn hv
      induction S <;> simp_all
    simp [claimed, zero, capacitySum, shortfall, missing]
  | cons r rs ih =>
    obtain ⟨hr, hrest⟩ := List.forall_mem_cons.mp hv
    have tail := ih hrest
    have pay := payments hd hn r.p r.credits hr.2
    have hrow :
        (S.map (fun p => r.claim [p])).sum + (if r.p ∈ S then 0 else a) ≤
          r.capacity + (a - r.slack) := by
      unfold Row.claim
      rw [split_sum, once hd]
      have hsp := hr.1
      unfold Row.slack Row.spent
      unfold Row.spent at hsp
      by_cases h : r.p ∈ S <;> simp only [selected, h, ↓reduceIte] at pay ⊢ <;> omega
    simp only [claimed, List.map_cons, List.sum_cons, capacitySum, shortfall] at tail ⊢
    rw [split_sum]
    by_cases h : r.p ∈ S <;>
      simp [missing, h, Nat.mul_add] at tail hrow ⊢ <;> omega

private theorem aggregate {S : List Nat} {R : List Row} (hd : S.Nodup)
    (hn : normal S) (ha : Allocation S R) (a : Nat) :
    (S.map weight).sum + a * missing S R ≤ capacitySum R + shortfall a R := by
  have funded : (S.map weight).sum ≤ (S.map (fun p => claimed [p] R)).sum := by
    have hc := ha.2
    clear hd hn ha
    induction S with
    | nil => simp only [List.map_nil, List.sum_nil, Nat.le_refl]
    | cons p ps ih =>
      obtain ⟨h, ht⟩ := List.forall_mem_cons.mp hc
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add h (ih ht)
  exact Nat.le_trans (Nat.add_le_add_right funded _) (priced hd hn a R ha.1)

/-- The only allocation data required are the total capacity and one shortfall.
The output is a single linear constraint on omissions and large additions. -/
theorem one_cut {n v : Nat} {S : List Nat} {R : List Row}
    (hdist : S.Nodup) (hn : normal S) (hdiv : ∀ p ∈ S, 0 < p ∧ p ∣ n)
    (hv : 0 < v) (hid : cofactorSum n S = v * n + 1)
    (hr : (v + 1) % 8 = S.length % 8) (hs : S.length < 8146)
    (ha : Allocation S R) (hc : capacitySum R ≤ 312918294888153685)
    (hf : shortfall 8607879666 R ≤ 288353282935) :
    v = 1 ∧ S.length = 8138 ∧ missing S R + 115 * largeCount S ≤ 416 := by
  have hw := aggregate hdist hn ha 8607879666
  have hd := divisor_weights hdiv
  have strict : 321053000000000000 * v + 996000000000 * largeCount S <
      1000000000000 * S.length + (S.map weight).sum := by
    apply Nat.lt_of_mul_lt_mul_right (a := n)
    rw [hid, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hd
    rw [Nat.add_mul]
    omega
  have hv1 : v = 1 := by omega
  have hk : S.length = 8138 := by omega
  have cut : 8607879666 * missing S R + 996000000000 * largeCount S <
      3583241436620 := by omega
  exact ⟨hv1, hk, by omega⟩

end Giuga.Second
