import Giuga.UnconditionalAndDigits
import Local
import Count

/-!
Interface to the primality conjecture in Tyler B. Hughes's Lean library.
The assumption on n is the original congruence, compositeness and n ≥ 2.
-/
namespace Giuga

theorem factors_of_power_sum {n : ℕ} (hn : IsGiugaCounterexample n) :
    Local.Factors n n.primeFactors.toList := by
  obtain ⟨hC,hG⟩ := (giuga_iff_carmichael_and_giuga hn.1 hn.2.1).mp hn
  have hn2 := hn.1
  constructor
  · simpa only [Finset.length_toList] using giuga_two_le_card hn
  · rw [Finset.prod_toList]
    exact (giuga_prod_primeFactors hn).symm
  · intro p hp
    have H := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)
    refine ⟨H.two_le, fun d hd hlt hm => ?_⟩
    have := H.eq_one_or_self_of_dvd d (Nat.dvd_iff_mod_eq_zero.mpr hm)
    omega
  · intro p hp
    have H := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)
    have D := Nat.dvd_of_mem_primeFactors (Finset.mem_toList.mp hp)
    have hpos := Nat.div_pos (Nat.le_of_dvd (by omega) D) H.pos
    have he := Nat.dvd_iff_mod_eq_zero.mp (hG p H D)
    have hs : n / p - 1 + 1 = n / p := by omega
    calc
      _ = (n / p - 1 + 1) % p := by rw [hs]
      _ = 1 := by rw [Nat.add_mod, he, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt H.one_lt]
  · intro p hp
    have h := Finset.mem_toList.mp hp
    exact (sub_one_dvd_sub_one_iff (by omega) (Nat.prime_of_mem_primeFactors h).two_le
      (Nat.dvd_of_mem_primeFactors h)).mpr
        (hC p (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h))

theorem residue_of_power_sum {n v : ℕ} (hn : IsGiugaCounterexample n)
    (hid : Count.cofactorSum n n.primeFactors.toList = v * n + 1) :
    (v + 1) % 8 = n.primeFactors.toList.length % 8 := by
  have hsum : ∑ p ∈ n.primeFactors, n / p = v * n + 1 := by
    have h := List.sum_toFinset (fun p => n / p) n.primeFactors.nodup_toList
    rw [Finset.toList_toFinset] at h
    exact h.trans hid
  rw [Finset.length_toList]
  exact (giuga_card_mod_eight hn hsum).symm

end Giuga
