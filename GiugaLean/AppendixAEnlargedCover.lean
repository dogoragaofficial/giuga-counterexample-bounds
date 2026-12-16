import AppendixAEnlargedData

/-!
Coverage of the common enlarged allocation. Up to 321053 the original
source and recipient lists still suffice. Above it the shift equations
from Reference.lean certify a sieve through 368000. The checked union,
rather than any completeness assumption on the sieve divisors, is what
ensures that no eligible prime has been missed.
-/
namespace Giuga.AppendixA.Enlarged
open Giuga.Count

set_option exponentiation.threshold 400000
set_option maxHeartbeats 30000000
set_option maxRecDepth 50000

theorem originals : groups.map Prod.fst = Critical.rows := by
  have aux (rs : List Row) (z : Nat) : (extend rs z).map Prod.fst = rs := by
    induction rs generalizing z with
    | nil => rfl
    | cons r rs ih =>
      rw [extend, List.map_cons]
      exact congrArg (List.cons r) (ih _)
  exact aux _ _

def leaves (g : Group) := g.1.credits.map Prod.fst ++ g.2

def vertices (g : Group) := g.1.p :: leaves g

private def window : Nat := 2 ^ 368001 - 1

/-- A geometric series proposes a mask. Its shift equation is checked independently. -/
private def progression (a d : Nat) : Nat :=
  (((2 ^ ((368001 / d + 1) * d) - 1) / (2 ^ d - 1)) <<< a) &&& window

private def shiftOK (a d : Nat) : Bool :=
  decide (progression a d = ((2 ^ a ||| (progression a d <<< d)) &&& window))

private theorem shift_sound {a d : Nat} (hd : 0 < d) (ok : shiftOK a d = true)
    {p : Nat} (h : (progression a d).testBit p = true) : a ≤ p ∧ d ∣ p - a := by
  induction p using Nat.strongRecOn with
  | ind p ih =>
    have eq := of_decide_eq_true ok
    rw [eq, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_or,
      Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h.1 with he | ⟨hl, hm⟩
    · subst p
      simp
    · obtain ⟨ha, he⟩ := ih (p - d) (by omega) hm
      exact ⟨by omega, by
        have hsub : p - a = p - d - a + d := by omega
        rw [hsub]
        exact Nat.dvd_add he (Nat.dvd_refl d)⟩

private def multiples : List Nat → Nat
  | [] => 0
  | d :: ds => progression (2 * d) d ||| multiples ds

private theorem composite_sound {ds : List Nat}
    (ok : ds.all (fun d => decide (2 ≤ d) && shiftOK (2 * d) d) = true)
    {p : Nat} (h : (multiples ds).testBit p = true) :
    ∃ d, 2 ≤ d ∧ d < p ∧ p % d = 0 := by
  induction ds with
  | nil => simp [multiples] at h
  | cons d ds ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [multiples, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with hp | hp
    · have h2 := ok.1.1
      obtain ⟨ha, he⟩ := shift_sound (by omega : 0 < d) ok.1.2 hp
      refine ⟨d, h2, by omega, Nat.mod_eq_zero_of_dvd ?_⟩
      have hh := Nat.dvd_add he (Nat.dvd_mul_left d 2)
      rwa [Nat.sub_add_cancel ha] at hh
    · exact ih ok.2 hp

private def divisors : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601]

private theorem divisorsOK :
    divisors.all (fun d => decide (2 ≤ d) && shiftOK (2 * d) d) = true := by decide +kernel

private theorem coverMask :
    (2 ^ 321054 - 1 ||| progression 1 5 ||| progression 1 7 ||| progression 1 13 |||
      multiples divisors ||| Critical.mask (groups.flatMap Prod.snd ++ extra)) = window := by
  decide +kernel

private theorem new_coverage {n p : Nat} {S : List Nat} (h : Local.Factors n S)
    (hc : Interval.Core S) (hp : p ∈ S) (hl : 321053 < p) (hu : p ≤ 368000) :
    p ∈ groups.flatMap Prod.snd ++ extra := by
  have hw : window.testBit p = true := by
    rw [window, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    omega
  rw [← coverMask] at hw
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow_sub_one,
    decide_eq_true_eq] at hw
  obtain ⟨h5, h7, h13⟩ := hc
  rcases hw with ((((hb | hb) | hb) | hb) | hb) | hb
  · omega
  · exact False.elim (h.normal 5 h5 p hp
      (shift_sound (by decide : 0 < 5) (by decide +kernel) hb).2)
  · exact False.elim (h.normal 7 h7 p hp
      (shift_sound (by decide : 0 < 7) (by decide +kernel) hb).2)
  · exact False.elim (h.normal 13 h13 p hp
      (shift_sound (by decide : 0 < 13) (by decide +kernel) hb).2)
  · obtain ⟨d, hd, he, hf⟩ := composite_sound divisorsOK hb
    exact False.elim ((h.prime p hp).2 d hd he hf)
  · exact (Critical.mask_mem _ p).mp hb

private theorem source_eq : Critical.rows.map Row.p = Reference.primes := by
  have aux (ps : List Nat) (z : Nat) : (Critical.decodeRows ps z).map Row.p = ps := by
    induction ps generalizing z with
    | nil => rfl
    | cons p ps ih =>
      rw [Critical.decodeRows, List.map_cons]
      exact congrArg (List.cons p) (ih _)
  exact aux _ _

theorem coverage {n : Nat} {S : List Nat} (h : Local.Factors n S)
    (hc : Interval.Core S) : ∀ p ∈ S, p ≤ 368000 → p ∈ groups.flatMap vertices ++ extra := by
  intro p hp hu
  rw [List.mem_append, List.mem_flatMap]
  by_cases hl : p ≤ 321053
  · left
    rcases Critical.all_covered h hc p hp hl with hs | hr
    · rw [← source_eq, ← originals] at hs
      obtain ⟨r, hr, he⟩ := List.mem_map.mp hs
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
      exact ⟨g, hg, List.mem_cons.mpr (.inl he.symm)⟩
    · have hm := (Critical.mask_mem _ p).mpr hr
      rw [← Critical.recipient_mask] at hm
      have hr' := (Critical.mask_mem Critical.recipients p).mp hm
      rw [Critical.recipients, ← originals] at hr'
      obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp hr'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
      exact ⟨g, hg, List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl he)))⟩
  · rcases List.mem_append.mp (new_coverage h hc hp (by omega) hu) with hn | he
    · obtain ⟨g, hg, ht⟩ := List.mem_flatMap.mp hn
      exact .inl ⟨g, hg, List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr ht)))⟩
    · exact .inr he

end Giuga.AppendixA.Enlarged

#print axioms Giuga.AppendixA.Enlarged.coverage
