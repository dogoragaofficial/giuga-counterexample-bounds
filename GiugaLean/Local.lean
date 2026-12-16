import Interval

/-!
Basic consequences of the local conditions at each prime divisor.
The hypotheses do not assume squarefreeness, compatibility, oddness
or the reciprocal identity. These follow below.
-/
namespace Giuga.Local

structure Factors (n : Nat) (ps : List Nat) : Prop where
  length_ge : 2 ≤ ps.length
  product : ps.prod = n
  prime : ∀ p ∈ ps, Interval.Prime p
  cofactor : ∀ p ∈ ps, (n / p) % p = 1
  predecessor : ∀ p ∈ ps, p - 1 ∣ n - 1

variable {n : Nat} {ps : List Nat}

/-- Split off one factor. This is valid even before excluding repetitions. -/
theorem prod_erase {p : Nat} (hm : p ∈ ps) :
    ps.prod = p * (ps.erase p).prod := by
  induction ps with
  | nil => simp at hm
  | cons q qs ih =>
    by_cases h : q = p
    · subst q
      rw [List.erase_cons_head, List.prod_cons]
    · have hq : p ∈ qs := (List.mem_cons.mp hm).resolve_left (Ne.symm h)
      rw [List.erase_cons_tail (by simpa using h), List.prod_cons, List.prod_cons,
        ih hq, Nat.mul_left_comm]

theorem divides_product {p : Nat} (hm : p ∈ ps) : p ∣ ps.prod :=
  ⟨_, prod_erase hm⟩

private theorem product_pos (hp : ∀ p ∈ ps, Interval.Prime p) : 0 < ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨h, ht⟩ := List.forall_mem_cons.mp hp
    rw [List.prod_cons]
    exact Nat.mul_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) h.1) (ih ht)

theorem Factors.pos (h : Factors n ps) : 0 < n :=
  h.product ▸ product_pos h.prime

theorem Factors.divisors (h : Factors n ps) : ∀ p ∈ ps, 0 < p ∧ p ∣ n := by
  intro p hp
  exact ⟨Nat.lt_of_lt_of_le (by decide : 0 < 2) (h.prime p hp).1,
    h.product ▸ divides_product hp⟩

theorem Factors.coprime (h : Factors n ps) (p : Nat) (hp : p ∈ ps) :
    Nat.Coprime p (n / p) := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, h.cofactor p hp, Nat.gcd_one_left]

/-- At each step the head is coprime to the product of the remaining entries.
This proves both distinctness and the passage from individual divisibilities
to divisibility by the product. -/
private theorem combine {m : Nat} (hd : ps.prod ∣ n)
    (hc : ∀ p ∈ ps, Nat.Coprime p (n / p))
    (hp : ∀ p ∈ ps, 2 ≤ p) (hm : ∀ p ∈ ps, p ∣ m) :
    ps.Nodup ∧ ps.prod ∣ m := by
  induction ps with
  | nil => exact ⟨List.nodup_nil, Nat.one_dvd _⟩
  | cons p ps ih =>
    obtain ⟨hcp, hct⟩ := List.forall_mem_cons.mp hc
    obtain ⟨hpp, hpt⟩ := List.forall_mem_cons.mp hp
    obtain ⟨hmp, hmt⟩ := List.forall_mem_cons.mp hm
    rw [List.prod_cons] at hd
    have hpn := Nat.dvd_trans (Nat.dvd_mul_right _ _) hd
    have ht := Nat.dvd_trans (Nat.dvd_mul_left _ _) hd
    have hcpt := hcp.coprime_dvd_right ((Nat.dvd_div_iff_mul_dvd hpn).mpr hd)
    obtain ⟨hnd, htm⟩ := ih ht hct hpt hmt
    have hnot : p ∉ ps := by
      intro hmem
      have := hcpt.eq_one_of_dvd (divides_product hmem)
      omega
    exact ⟨List.nodup_cons.mpr ⟨hnot, hnd⟩, hcpt.mul_dvd_of_dvd_of_dvd hmp htm⟩

theorem Factors.nodup (h : Factors n ps) : ps.Nodup :=
  (combine (show ps.prod ∣ n by rw [h.product]; exact Nat.dvd_refl _) h.coprime (fun p hp => (h.prime p hp).1)
    (fun p hp => (h.divisors p hp).2)).1

theorem Factors.dvd (h : Factors n ps) {m : Nat} (hm : ∀ p ∈ ps, p ∣ m) : n ∣ m := by
  have ht := (combine (show ps.prod ∣ n by rw [h.product]; exact Nat.dvd_refl _) h.coprime
    (fun p hp => (h.prime p hp).1) hm).2
  rwa [h.product] at ht

theorem Factors.normal (h : Factors n ps) : ∀ p ∈ ps, ∀ q ∈ ps, ¬ p ∣ q - 1 := by
  intro p hp q hq hdiv
  have hpred := Nat.dvd_trans hdiv (h.predecessor q hq)
  have heq := Nat.dvd_one.mp
    ((Nat.dvd_sub_iff_right h.pos (h.divisors p hp).2).mp hpred)
  have hge := (h.prime p hp).1
  omega

theorem Factors.compat (h : Factors n ps) :
    ∀ p ∈ ps, ∀ q ∈ ps, p < q → (q - 1) % p ≠ 0 :=
  fun p hp q hq _ heq => h.normal p hp q hq (Nat.dvd_of_mod_eq_zero heq)

theorem Factors.odd (h : Factors n ps) : ∀ p ∈ ps, p % 2 = 1 := by
  have is_two : ∀ p ∈ ps, p % 2 ≠ 1 → p = 2 := by
    intro p hp heven
    obtain ⟨hge, hd⟩ := h.prime p hp
    by_cases hgt : 2 < p
    · have hm := hd 2 (by decide) hgt
      omega
    · omega
  intro p hp
  apply Classical.byContradiction
  intro hbad
  have htwo : 2 ∈ ps := (is_two p hp hbad) ▸ hp
  have hsub : ps ⊆ [2] := by
    intro q hq
    have hge := (h.prime q hq).1
    have hne : (q - 1) % 2 ≠ 0 := fun hzero =>
      h.normal 2 htwo q hq (Nat.dvd_of_mod_eq_zero hzero)
    exact List.mem_singleton.mpr (is_two q hq (by omega))
  have hlen : ps.length ≤ 1 := h.nodup.length_le_of_subset hsub
  have hge := h.length_ge
  omega

/-- Two distinct listed factors still divide the respective opposite cofactors. -/
theorem Factors.cross (h : Factors n ps) {p q : Nat} (hp : p ∈ ps) (hq : q ∈ ps)
    (hne : p ≠ q) : p ∣ n / q := by
  have he : n = q * (ps.erase q).prod := h.product.symm.trans (prod_erase hq)
  rw [Nat.div_eq_of_eq_mul_right (h.divisors q hq).1 he]
  exact divides_product ((List.mem_erase_of_ne hne).mpr hp)

private theorem sum_erase (f : Nat → Nat) {p : Nat} (hp : p ∈ ps) :
    (ps.map f).sum = f p + ((ps.erase p).map f).sum := by
  induction ps with
  | nil => simp at hp
  | cons q qs ih =>
    by_cases h : q = p
    · subst q
      rw [List.erase_cons_head, List.map_cons, List.sum_cons]
    · have hq : p ∈ qs := (List.mem_cons.mp hp).resolve_left (Ne.symm h)
      rw [List.erase_cons_tail (by simpa using h), List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons, ih hq]
      omega

private theorem divides_sum {f : Nat → Nat} {p : Nat} (hd : ∀ q ∈ ps, p ∣ f q) :
    p ∣ (ps.map f).sum := by
  induction ps with
  | nil => exact Nat.dvd_zero _
  | cons q qs ih =>
    obtain ⟨hq, ht⟩ := List.forall_mem_cons.mp hd
    rw [List.map_cons, List.sum_cons]
    exact Nat.dvd_add hq (ih ht)

/-- Every cofactor except the one at p vanishes modulo p. -/
theorem Factors.cofactor_sum_mod (h : Factors n ps) {p : Nat} (hp : p ∈ ps) :
    (ps.map (fun q => n / q)).sum % p = 1 := by
  have hdiv : p ∣ ((ps.erase p).map (fun q => n / q)).sum := by
    apply divides_sum
    intro q hq
    apply h.cross hp (List.mem_of_mem_erase hq)
    intro heq
    subst q
    exact h.nodup.not_mem_erase hq
  rw [sum_erase _ hp, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, Nat.add_zero,
    Nat.mod_mod, h.cofactor p hp]

theorem Factors.cofactor_sum_dvd (h : Factors n ps) :
    n ∣ (ps.map (fun p => n / p)).sum - 1 := by
  apply h.dvd
  intro p hp
  have he := Nat.mod_add_div (ps.map (fun q => n / q)).sum p
  rw [h.cofactor_sum_mod hp] at he
  exact ⟨_, by exact Nat.sub_eq_of_eq_add (he.symm.trans (Nat.add_comm _ _))⟩

private theorem sum_at_least_length (n : Nat) (hd : ∀ p ∈ ps, 0 < n / p) :
    ps.length ≤ (ps.map (fun p => n / p)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hd
    rw [List.length_cons, List.map_cons, List.sum_cons]
    have := ih ht
    omega

/-- The exact identity after clearing denominators. -/
theorem Factors.identity (h : Factors n ps) :
    ∃ v : Nat, 0 < v ∧ (ps.map (fun p => n / p)).sum = v * n + 1 := by
  have hsum : 2 ≤ (ps.map (fun p => n / p)).sum := by
    apply Nat.le_trans h.length_ge
    apply sum_at_least_length
    intro p hp
    obtain ⟨hpos, hd⟩ := h.divisors p hp
    exact Nat.div_pos (Nat.le_of_dvd h.pos hd) hpos
  obtain ⟨v, hv⟩ := h.cofactor_sum_dvd
  refine ⟨v, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos v with hzero | hpos
    · rw [hzero, Nat.mul_zero] at hv
      omega
    · exact hpos
  · rw [Nat.mul_comm]
    omega

theorem Factors.reciprocal (h : Factors n ps) :
    n < (ps.map (fun p => n / p)).sum := by
  obtain ⟨v, hv, heq⟩ := h.identity
  rw [heq]
  exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left n hv)

end Giuga.Local
