import OtherCore
/-!
Correctness of the six alternative weighted star packings for the other
prefixes. Prices use a common denominator of 10^12. The bit numbered i
represents 2*i+1. The proof does not depend on primality tests for numbers
in the mask. Only coverage and the checked incompatibilities matter.
-/
namespace Giuga.Other

set_option exponentiation.threshold 500000
set_option maxHeartbeats 10000000

variable {n : Nat} {ps : List Nat}

private theorem bits_mem {xs : List Nat} {p : Nat}
    (ho : p % 2 = 1) (hx : xs.all (fun a => decide (a % 2 = 1)) = true)
    (h : (bits xs).testBit (p/2) = true) : p ∈ xs := by
  induction xs with
  | nil => simp [bits] at h
  | cons q qs ih =>
    rw [bits, Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at h
    rw [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hx
    exact List.mem_cons.mpr (h.imp (fun _ => by omega) (ih hx.2))

private def selected (xs : List Nat) (p : Nat) : Nat :=
  if p ∈ xs then price p else 0

private def claim (xs : List Nat) : List Nat → Nat
  | [] => 0
  | p :: qs => selected xs p + claim xs qs

private def total (xs : List Nat) : List Star → Nat
  | [] => 0
  | s :: ss => claim xs (s.1 :: s.2) + total xs ss

private theorem claim_add {xs : List Nat} {p : Nat} (hn : p ∉ xs) (ys : List Nat) :
    claim (p :: xs) ys = claim [p] ys + claim xs ys := by
  induction ys with
  | nil => simp [claim]
  | cons q qs ih =>
    have h : selected (p :: xs) q = selected [p] q + selected xs q := by
      by_cases he : q = p
      · subst q; simp [selected, hn]
      · simp [selected, he]
    rw [claim, claim, claim, ih, h]
    omega

private theorem total_add {xs : List Nat} {p : Nat} (hn : p ∉ xs) (ss : List Star) :
    total (p :: xs) ss = total [p] ss + total xs ss := by
  induction ss with
  | nil => simp [total]
  | cons s ss ih =>
    rw [total, total, total, claim_add hn, ih]
    omega

private theorem claim_mem {p : Nat} {ys : List Nat} (hp : p ∈ ys) :
    price p ≤ claim [p] ys := by
  induction ys with
  | nil => simp at hp
  | cons q qs ih =>
    rw [claim]
    rcases List.mem_cons.mp hp with he | hm
    · subst q; simp [selected]
    · exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)

private theorem total_mem {p : Nat} {ss : List Star}
    (hv : ss.all valid = true) (ho : p % 2 = 1)
    (h : (masks ss).testBit (p/2) = true) : price p ≤ total [p] ss := by
  induction ss with
  | nil => simp [masks] at h
  | cons s ss ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    have hs := hv.1
    simp only [valid, Bool.and_eq_true] at hs
    rw [masks, Nat.testBit_or, Bool.or_eq_true] at h
    rw [total]
    rcases h with hm | hm
    · exact Nat.le_trans (claim_mem (bits_mem ho hs.1.1 hm)) (Nat.le_add_right _ _)
    · exact Nat.le_trans (ih hv.2 hm) (Nat.le_add_left _ _)

private theorem total_lower {xs : List Nat} {ss : List Star} (hnd : xs.Nodup)
    (hv : ss.all valid = true)
    (hc : ∀ p ∈ xs, p % 2 = 1 ∧ (masks ss).testBit (p/2) = true) :
    paid xs ≤ total xs ss := by
  induction xs with
  | nil => simp [paid]
  | cons p xs ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp hnd
    obtain ⟨⟨ho, hm⟩, hxs⟩ := List.forall_mem_cons.mp hc
    rw [paid, total_add hn]
    exact Nat.add_le_add (total_mem hv ho hm) (ih ht hxs)

private theorem claim_paid (xs ys : List Nat) : claim xs ys ≤ paid ys := by
  induction ys with
  | nil => simp [claim, paid]
  | cons p qs ih =>
    rw [claim, paid]
    apply Nat.add_le_add _ ih
    unfold selected
    split <;> omega

private theorem claim_zero {xs ys : List Nat} (h : ∀ q ∈ ys, q ∉ xs) :
    claim xs ys = 0 := by
  induction ys with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨hn, ht⟩ := List.forall_mem_cons.mp h
    rw [claim, selected, ite_eq_right hn, ih ht]

private theorem total_upper {xs : List Nat} {ss : List Star}
    (hn : ∀ p ∈ xs, ∀ q ∈ xs, ¬ p ∣ q - 1) (hv : ss.all valid = true) :
    total xs ss ≤ cost ss := by
  induction ss with
  | nil => simp [total, cost]
  | cons s ss ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    have hs := hv.1
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    rw [total, cost, claim, selected]
    apply Nat.add_le_add _ (ih hv.2)
    split
    · next hp =>
      have hz := claim_zero (xs := xs) (ys := s.2)
        (fun q hq hmem => hn s.1 hp q hmem (Nat.dvd_of_mod_eq_zero (hs.1.2 q hq)))
      rw [hz, Nat.add_zero]
      exact Nat.le_refl _
    · rw [Nat.zero_add]
      exact Nat.le_trans (claim_paid _ _) hs.2

private theorem price_covers {p : Nat} (hp : 0 < p) :
    1000000000000 * (n/p) ≤ price p * n := by
  have he := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (price p))
  rw [Nat.succ_mul] at he
  have h : 1000000000000 ≤ price p * p := by omega
  calc
    _ ≤ price p * p * (n / p) := Nat.mul_le_mul_right _ h
    _ = price p * (p * (n / p)) := Nat.mul_assoc _ _ _
    _ ≤ price p * n := Nat.mul_le_mul_left _ (Nat.mul_div_le n p)

private theorem paid_covers (h : ∀ p ∈ ps, 0 < p) :
    1000000000000 * (ps.map (fun p => n/p)).sum ≤ paid ps * n := by
  induction ps with
  | nil => simp [paid]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp h
    rw [paid, List.map_cons, List.sum_cons, Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add (price_covers hp) (ih ht)

private theorem split_paid (ps : List Nat) :
    paid ps = paid (ps.filter (fun p => p ≤ 740000)) + paid (Interval.tail ps) := by
  unfold Interval.tail
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p ≤ 740000
    · have h' : ¬ 740000 < p := by omega
      simp only [paid, List.filter_cons, decide_eq_true h,
        decide_eq_false h', ↓reduceIte, Bool.false_eq_true, ih, Nat.add_assoc]
    · have h' : 740000 < p := by omega
      simp only [paid, List.filter_cons, decide_eq_false h,
        decide_eq_true h', ↓reduceIte, Bool.false_eq_true, ih]
      omega

private theorem tail_paid (h : ∀ p ∈ ps, 740000 < p) : paid ps ≤ 1351352 * ps.length := by
  induction ps with
  | nil => simp [paid]
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp h
    have hprice : price p < 1351353 := by
      apply (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr
      omega
    rw [paid, List.length_cons, Nat.mul_add, Nat.mul_one]
    have := ih ht
    omega

/-! Each coverage certificate contains a union of five kinds of bits.
They represent 1, odd composites, numbers incompatible with a required
prime, absent small primes, and the numbers covered by the stars. -/

private def window : Nat := 2 ^ 370000 - 1
private def progression (a d : Nat) : Nat :=
  (((2 ^ ((370000 / d + 1) * d) - 1) / (2 ^ d - 1)) <<< a) &&& window

private def shiftOK (a d : Nat) : Bool :=
  decide (progression a d = ((2 ^ a ||| (progression a d <<< d)) &&& window))

private theorem shift_sound {a d : Nat} (hd : 0 < d) (ok : shiftOK a d = true)
    {i : Nat} (h : (progression a d).testBit i = true) : a ≤ i ∧ d ∣ i - a := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have eq := of_decide_eq_true ok
    rw [eq, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h.1 with he | ⟨hl, hm⟩
    · subst i
      simp
    · obtain ⟨ha, he⟩ := ih (i - d) (by omega) hm
      exact ⟨by omega, by
        have hsub : i - a = i - d - a + d := by omega
        rw [hsub]
        exact Nat.dvd_add he (Nat.dvd_refl d)⟩

private def multiples : List Nat → Nat
  | [] => 0
  | d :: ds => progression (3 * d / 2) d ||| multiples ds

private theorem composite_sound {ds : List Nat}
    (ok : ds.all (fun d => decide (3 ≤ d ∧ d % 2 = 1) && shiftOK (3*d/2) d) = true)
    {p : Nat} (ho : p % 2 = 1) (h : (multiples ds).testBit (p/2) = true) :
    ∃ d, 2 ≤ d ∧ d < p ∧ p % d = 0 := by
  induction ds with
  | nil => simp [multiples] at h
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [multiples, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hp | hp
    · obtain ⟨h3, hodd⟩ := ok.1.1
      obtain ⟨ha, he⟩ := shift_sound (by omega : 0 < d) ok.1.2 hp
      refine ⟨d, by omega, by omega, Nat.mod_eq_zero_of_dvd ?_⟩
      have hh := Nat.dvd_add (Nat.dvd_trans he (Nat.dvd_mul_left _ 2))
        (Nat.dvd_mul_left d 3)
      rwa [show 2 * (p / 2 - 3 * d / 2) + 3 * d = p by omega] at hh
    · exact ih ok.2 hp

private def conflicts : List Nat → Nat
  | [] => 0
  | d :: ds => progression 0 d ||| conflicts ds

private theorem conflict_sound {ds : List Nat}
    (ok : ds.all (fun d => decide (0 < d) && shiftOK 0 d) = true)
    {p : Nat} (ho : p % 2 = 1) (h : (conflicts ds).testBit (p/2) = true) :
    ∃ d ∈ ds, d ∣ p - 1 := by
  induction ds with
  | nil => simp [conflicts] at h
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [conflicts, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hp | hp
    · have he := (shift_sound ok.1.1 ok.1.2 hp).2
      rw [Nat.sub_zero] at he
      exact ⟨d, List.mem_cons_self, by
        rw [show p - 1 = 2 * (p/2) by omega]
        exact Nat.dvd_trans he (Nat.dvd_mul_left _ 2)⟩
    · obtain ⟨r, hr, hd⟩ := ih ok.2 hp
      exact ⟨r, List.mem_cons_of_mem _ hr, hd⟩

private def divisors : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859]

private theorem divisors_valid :
    divisors.all (fun d => decide (3 ≤ d ∧ d % 2 = 1) && shiftOK (3*d/2) d) = true :=
  by decide +kernel

/-- All possible odd prime factors at most 740000 are covered, given
the required and absent factors for this case. -/
def covers (required absent : List Nat) (m : Nat) : Bool :=
  required.all (fun d => decide (0 < d) && shiftOK 0 d) &&
  absent.all (fun d => decide (d % 2 = 1)) &&
  decide ((2^1 - 1 ||| multiples divisors ||| conflicts required ||| bits absent ||| m) = window)

private theorem covers_sound {required absent : List Nat} {m : Nat}
    (c : covers required absent m = true)
    (h : Local.Factors n ps) (hr : ∀ p ∈ required, p ∈ ps)
    (ha : ∀ p ∈ absent, p ∉ ps) {p : Nat} (hm : p ∈ ps) (hle : p ≤ 740000) :
    m.testBit (p / 2) = true := by
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq] at c
  have hp := h.prime p hm
  have ho := h.odd p hm
  have hw : window.testBit (p/2) = true := by
    rw [window, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega
  rw [← c.2] at hw
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at hw
  rcases hw with (((hb | hb) | hb) | hb) | hb
  · have := hp.1; omega
  · obtain ⟨d, h2, hlt, he⟩ := composite_sound divisors_valid ho hb
    exact False.elim (hp.2 d h2 hlt he)
  · obtain ⟨d, hd, he⟩ := conflict_sound c.1.1 ho hb
    exact False.elim (h.normal d (hr d hd) p hm he)
  · exact False.elim (ha p (bits_mem ho c.1.2 hb) hm)
  · exact hb

theorem certificate_bound {required absent : List Nat} {m k : Nat}
    (c : covers required absent m = true) (cert : Good m k)
    (h : Local.Factors n ps) (hr : ∀ p ∈ required, p ∈ ps)
    (ha : ∀ p ∈ absent, p ∉ ps) :
    paid (ps.filter (fun p => p ≤ 740000)) ≤ k := by
  obtain ⟨ss, he, hv, hc⟩ := cert
  let xs := ps.filter (fun p => p ≤ 740000)
  have hnd : xs.Nodup := h.nodup.sublist List.filter_sublist
  have hmem : ∀ p ∈ xs, p ∈ ps := fun _ hx => (List.mem_filter.mp hx).1
  have hn : ∀ p ∈ xs, ∀ q ∈ xs, ¬ p ∣ q - 1 :=
    fun p hp q hq => h.normal p (hmem p hp) q (hmem q hq)
  rw [← hc]
  apply Nat.le_trans _ (total_upper hn hv)
  apply total_lower hnd hv
  intro p hp
  rw [he]
  exact ⟨h.odd p (hmem p hp), covers_sound c h hr ha (hmem p hp)
    (of_decide_eq_true (List.mem_filter.mp hp).2)⟩

theorem contradiction {ps : List Nat} {n : Nat}
    (h : Local.Factors n ps)
    (hb : paid (ps.filter (fun p => p ≤ 740000)) ≤ 999500000000)
    (hs : ∀ p ∈ ps, p < 740189) : False := by
  have hnd : (Interval.tail ps).Nodup := h.nodup.sublist List.filter_sublist
  have hlen : (Interval.tail ps).length ≤ 14 :=
    hnd.length_le_of_subset (Interval.tail_cover h.prime hs)
  have htail : ∀ p ∈ Interval.tail ps, 740000 < p :=
    fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2
  have ht := tail_paid htail
  have hcost : paid ps ≤ 1000000000000 := by
    rw [split_paid]
    omega
  have hcover := paid_covers (n := n) (ps := ps) (fun p hp => (h.divisors p hp).1)
  have hle := Nat.le_trans hcover (Nat.mul_le_mul_right n hcost)
  exact Nat.not_lt_of_ge hle (Nat.mul_lt_mul_of_pos_left h.reciprocal (by decide))

end Giuga.Other
