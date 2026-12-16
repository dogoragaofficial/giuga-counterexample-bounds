import Std

/-!
The last 188 integers in the largest-prime argument.
All arithmetic is in the natural numbers. The proof uses a factor list in
arbitrary order and forbids repetitions. No primality oracle is required.
-/
namespace Giuga.Interval

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, 2 ≤ d → d < p → p % d ≠ 0

def Core (ps : List Nat) : Prop := 5 ∈ ps ∧ 7 ∈ ps ∧ 13 ∈ ps

def tail (ps : List Nat) : List Nat := ps.filter (fun p => 740000 < p)

/-- The only possible primes in the open interval. We need only the upper
inclusion, so surviving numbers need no primality certificates. -/
def candidates : List Nat :=
  [740011, 740021, 740023, 740041, 740053, 740059, 740087, 740099,
   740123, 740141, 740143, 740153, 740161, 740171]

def compatible : List Nat :=
  [740023, 740053, 740059, 740087, 740099, 740123]

-- One entry for each offset starting at 740001. A nonzero entry must
-- be a proper divisor, and a zero must point to a listed candidate.
private def divisors : List Nat :=
  [3, 2, 11, 2, 5, 2, 3, 2, 41, 2, 0, 2, 3, 2, 5, 2, 499, 2, 3, 2,
   0, 2, 0, 2, 3, 2, 17, 2, 127, 2, 3, 2, 7, 2, 5, 2, 3, 2, 53, 2,
   0, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 0, 2, 3, 2, 659, 2, 0, 2,
   3, 2, 31, 2, 5, 2, 3, 2, 11, 2, 23, 2, 3, 2, 5, 2, 13, 2, 3, 2,
   199, 2, 149, 2, 3, 2, 0, 2, 7, 2, 3, 2, 643, 2, 5, 2, 3, 2, 0, 2,
   271, 2, 3, 2, 5, 2, 19, 2, 3, 2, 37, 2, 11, 2, 3, 2, 7, 2, 107, 2,
   3, 2, 0, 2, 5, 2, 3, 2, 13, 2, 7, 2, 3, 2, 5, 2, 223, 2, 3, 2,
   0, 2, 0, 2, 3, 2, 73, 2, 67, 2, 3, 2, 0, 2, 5, 2, 3, 2, 7, 2,
   0, 2, 3, 2, 5, 2, 29, 2, 3, 2, 0, 2, 7, 2, 3, 2, 307, 2, 11, 2,
   3, 2, 19, 2, 5, 2, 3, 2]

private def check : Nat → List Nat → Bool
  | _, [] => true
  | p, d :: ds =>
    decide ((2 ≤ d ∧ d < p ∧ p % d = 0) ∨ p ∈ candidates) && check (p + 1) ds

private theorem check_sound {p a : Nat} {ds : List Nat}
    (h : check a ds = true) (hp : Prime p) (lo : a ≤ p)
    (hi : p < a + ds.length) : p ∈ candidates := by
  induction ds generalizing a with
  | nil => simp at hi; omega
  | cons d ds ih =>
    rw [check, Bool.and_eq_true] at h
    by_cases hpa : p = a
    · subst a
      rcases of_decide_eq_true h.1 with hd | hs
      · exact False.elim (hp.2 d hd.1 hd.2.1 hd.2.2)
      · exact hs
    · rw [List.length_cons] at hi
      exact ih h.2 (by omega) (by omega)

private theorem checked : check 740001 divisors = true := by decide +kernel

theorem interval_cover {p : Nat} (hp : Prime p) (lo : 740000 < p)
    (hi : p < 740189) : p ∈ candidates := by
  have hlen : divisors.length = 188 := by decide +kernel
  exact check_sound checked hp lo (by rw [hlen]; exact hi)

private def allowed (p : Nat) : Bool :=
  decide ((p - 1) % 5 ≠ 0 ∧ (p - 1) % 7 ≠ 0 ∧ (p - 1) % 13 ≠ 0)

theorem filtered : candidates.filter allowed = compatible := by decide +kernel

theorem tail_cover {ps : List Nat} (hp : ∀ p ∈ ps, Prime p)
    (hsmall : ∀ p ∈ ps, p < 740189) : tail ps ⊆ candidates := by
  intro p h
  obtain ⟨hm, hlo⟩ := List.mem_filter.mp h
  exact interval_cover (hp p hm) (of_decide_eq_true hlo) (hsmall p hm)

theorem core_cover {ps : List Nat} (hp : ∀ p ∈ ps, Prime p)
    (hcompat : ∀ p ∈ ps, ∀ q ∈ ps, p < q → (q - 1) % p ≠ 0)
    (hsmall : ∀ p ∈ ps, p < 740189) (hc : Core ps) :
    tail ps ⊆ compatible := by
  intro p h
  have hcan : p ∈ candidates := tail_cover hp hsmall h
  obtain ⟨hm, hlo⟩ := List.mem_filter.mp h
  have hl : 740000 < p := of_decide_eq_true hlo
  rw [← filtered]
  exact List.mem_filter.mpr ⟨hcan, decide_eq_true
    ⟨hcompat 5 hc.1 p hm (by omega), hcompat 7 hc.2.1 p hm (by omega),
     hcompat 13 hc.2.2 p hm (by omega)⟩⟩

private theorem prod_bound {xs : List Nat} (h : ∀ p ∈ xs, p < 740189) :
    xs.prod ≤ 740188 ^ xs.length := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    rw [List.prod_cons, List.length_cons, Nat.pow_succ']
    exact Nat.mul_le_mul (Nat.le_of_lt_succ (h p List.mem_cons_self))
      (ih fun q hq => h q (List.mem_cons_of_mem p hq))

theorem small_core_product {ps : List Nat} (hnd : ps.Nodup)
    (hp : ∀ p ∈ ps, Prime p)
    (hcompat : ∀ p ∈ ps, ∀ q ∈ ps, p < q → (q - 1) % p ≠ 0)
    (hsmall : ∀ p ∈ ps, p < 740189) (hc : Core ps) :
    (tail ps).prod < 10^41 := by
  have hnodup : (tail ps).Nodup := hnd.sublist List.filter_sublist
  have hlen : (tail ps).length ≤ 6 :=
    hnodup.length_le_of_subset (core_cover hp hcompat hsmall hc)
  have ht : ∀ p ∈ tail ps, p < 740189 :=
    fun p h => hsmall p (List.mem_filter.mp h).1
  calc
    (tail ps).prod ≤ 740188 ^ (tail ps).length := prod_bound ht
    _ ≤ 740188 ^ 6 := Nat.pow_le_pow_right (by decide) hlen
    _ < 10^41 := by decide

private theorem split_sum (ps : List Nat) (n : Nat) :
    (ps.map (fun p => n / p)).sum =
      ((ps.filter (fun p => p ≤ 740000)).map (fun p => n / p)).sum +
      ((tail ps).map (fun p => n / p)).sum := by
  unfold tail
  induction ps with
  | nil => simp
  | cons p ps ih =>
    by_cases hl : p ≤ 740000
    · have h' : ¬ 740000 < p := by omega
      simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_true hl,
        decide_eq_false h', ↓reduceIte, Bool.false_eq_true, ih, Nat.add_assoc]
    · have h' : 740000 < p := by omega
      simp only [List.map_cons, List.sum_cons, List.filter_cons, decide_eq_false hl,
        decide_eq_true h', ↓reduceIte, Bool.false_eq_true, ih]
      omega

private theorem sum_bound {xs : List Nat} (n : Nat) (h : ∀ p ∈ xs, 740000 < p) :
    740000 * (xs.map (fun p => n / p)).sum ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    have h₁ := Nat.le_trans
      (Nat.mul_le_mul_right (n / p) (Nat.le_of_lt (h p List.mem_cons_self)))
      (Nat.mul_div_le n p)
    have h₂ := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [List.length_cons, Nat.succ_mul xs.length n, List.map_cons, List.sum_cons, Nat.mul_add,
      Nat.add_comm (xs.length * n)]
    exact Nat.add_le_add h₁ h₂

/-- If the small-prime estimate holds, at most fourteen additional
reciprocals cannot bring the total above one. The integer expression
`n / p` equals the exact cofactor whenever `p` divides `n`. -/
theorem other_prefix_impossible {ps : List Nat} {n : Nat}
    (hrec : n < (ps.map (fun p => n / p)).sum)
    (hprefix : 10^12 * ((ps.filter (fun p => p ≤ 740000)).map (fun p => n / p)).sum
      ≤ 997401481131 * n)
    (hlen : (tail ps).length ≤ 14) : False := by
  have ht : ∀ p ∈ tail ps, 740000 < p :=
    fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
  have hbound := Nat.le_trans (sum_bound n ht) (Nat.mul_le_mul_right n hlen)
  rw [split_sum ps n] at hrec
  change 1000000000000 * _ ≤ _ at hprefix
  omega

/-- Final implication of the large-prime argument, assuming the reciprocal
inequality, the other-prefix estimate and the core product certificate. -/
theorem largest {n : Nat} {ps : List Nat}
    (hnd : ps.Nodup) (hp : ∀ p ∈ ps, Prime p)
    (hcompat : ∀ p ∈ ps, ∀ q ∈ ps, p < q → (q - 1) % p ≠ 0)
    (hrec : n < (ps.map (fun p => n / p)).sum)
    (hprefix : ¬ Core ps →
      10^12 * ((ps.filter (fun p => p ≤ 740000)).map (fun p => n / p)).sum
        ≤ 997401481131 * n)
    (hprod : Core ps → 10^41 < (tail ps).prod) :
    ∃ p ∈ ps, 740189 ≤ p := by
  apply Classical.byContradiction
  intro hneg
  have hsmall : ∀ p ∈ ps, p < 740189 := by
    intro p hmem
    apply Nat.lt_of_not_ge
    intro hbad
    exact hneg ⟨p, hmem, hbad⟩
  by_cases hc : Core ps
  · exact Nat.lt_asymm (hprod hc) (small_core_product hnd hp hcompat hsmall hc)
  · have hnodup : (tail ps).Nodup := hnd.sublist List.filter_sublist
    have hlen : (tail ps).length ≤ 14 :=
      hnodup.length_le_of_subset (tail_cover hp hsmall)
    exact other_prefix_impossible hrec (hprefix hc) hlen

end Giuga.Interval
