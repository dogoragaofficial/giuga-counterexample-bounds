import AppendixCSieveCore

/-!
Coverage of the odd integers below 1,600,000. The checked recurrences
for the masks certify that every discarded bit is a proper multiple
or contradicts normality with a required factor. This is the bit-sieve
of AppendixCStars.lean at the larger cutoff for Appendix C.1.
-/
namespace Giuga.AppendixC.Sieve
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 30000000
set_option maxRecDepth 30000

private def window : Nat := 2 ^ 800000 - 1
private def progression (a d : Nat) : Nat :=
  (((2 ^ ((800000 / d + 1) * d) - 1) / (2 ^ d - 1)) <<< a) &&& window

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
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259]

private theorem divisors_valid :
    divisors.all (fun d => decide (3 ≤ d ∧ d % 2 = 1) && shiftOK (3*d/2) d) = true :=
  by decide +kernel

private theorem core_valid :
    core.all (fun d => decide (0 < d) && shiftOK 0 d) = true :=
  by decide +kernel

private def fixedRows : List Star := [(5,[]), (7,[]), (13,[]), (17,[]), (19,[])]

private theorem core_good : Good (masks fixedRows) 531234859392 [] :=
  Good.tail (ss := fixedRows) rfl (by decide +kernel) (by decide +kernel)

/-- A single check for the union of the noncore row masks. Bit i is
the odd integer 2*i+1. The constant 3 covers 1 and 3. -/
def covers (m : Nat) : Bool :=
  decide ((3 ||| multiples divisors ||| conflicts core ||| (masks fixedRows ||| m)) = window)

private theorem covers_sound {m n : Nat} {ps : List Nat} (c : covers m = true)
    (h : Local.Factors n ps) (hr : ∀ p ∈ core, p ∈ ps)
    {p : Nat} (hm : p ∈ ps) (hle : p < 1600000) :
    (masks fixedRows ||| m).testBit (p / 2) = true := by
  have hp := h.prime p hm
  have ho := h.odd p hm
  have hw : window.testBit (p/2) = true := by
    rw [window, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; omega
  unfold covers at c
  rw [← of_decide_eq_true c] at hw
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_or, Bool.or_eq_true,
      Nat.testBit_or, Bool.or_eq_true] at hw
  rcases hw with ((hb | hb) | hb) | hb
  · have hsmall : p / 2 < 2 := by
      change (2^2 - 1 : Nat).testBit (p/2) = true at hb
      rwa [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hb
    have := hp.1
    have h3 : p = 3 := by omega
    subst p
    exact False.elim (h.normal 3 hm 7 (hr 7 (by decide)) (by decide))
  · obtain ⟨d, h2, hlt, he⟩ := composite_sound divisors_valid ho hb
    exact False.elim (hp.2 d h2 hlt he)
  · obtain ⟨d, hd, he⟩ := conflict_sound core_valid ho hb
    exact False.elim (h.normal d (hr d hd) p hm he)
  · exact hb

/-- The factor list can be arbitrary. The value above the cutoff is
handled separately by the logarithm allowance. -/
theorem covered_bound {m b n : Nat} {ps : List Nat} {ds : Discounts}
    {good : Nat → Bool} (cover : covers m = true) (cert : Good m b ds)
    (h : Local.Factors n ps) (hr : ∀ r ∈ core, r ∈ ps)
    (hg : ∀ r ∈ ps, r < 1600000 → good r = true) :
    paid (ps.filter (fun r => r < 1600000)) + saved good ds ≤ 531234859392 + b := by
  let xs := ps.filter (fun r => r < 1600000)
  have hnd : xs.Nodup := h.nodup.sublist List.filter_sublist
  have hmem : ∀ r ∈ xs, r ∈ ps := fun _ hx => (List.mem_filter.mp hx).1
  have hlt : ∀ r ∈ xs, r < 1600000 :=
    fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
  exact (core_good.join cert).bound (good := good) hnd
    (fun p hp q hq => h.normal p (hmem p hp) q (hmem q hq))
    (fun p hp => ⟨h.odd p (hmem p hp), covers_sound cover h hr (hmem p hp) (hlt p hp)⟩)
    (fun p hp => hg p (hmem p hp) (hlt p hp))

end Giuga.AppendixC.Sieve

#print axioms Giuga.AppendixC.Sieve.covered_bound
