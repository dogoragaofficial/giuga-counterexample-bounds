import Giuga.Defs
import SecondPrimeWindow

/-!
The power sum taken modulo one prime already fixes both residues needed
by the list certificates. Use the integer value theorem on the finset
separately, before passing to the list.
-/
namespace Giuga.Second

private theorem atPrime {n p : ℕ} (h : IsGiugaCounterexample n)
    (hp : Nat.Prime p) (hd : p ∣ n) :
    (n / p) % p = 1 ∧ p - 1 ∣ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hn := h.1
  have e := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (h.2.2.of_dvd hd)
  have hz : (n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff n p).mpr hd
  rw [Nat.cast_sub (by omega : 1 ≤ n), hz, Nat.cast_one, zero_sub] at e
  have sum : (∑ k ∈ Finset.Ico 1 n, (k : ZMod p) ^ (n-1)) = -1 := by
    simpa only [Nat.cast_sum, Nat.cast_pow] using e
  rw [pow_sum_zmod_of_dvd hn hp hd] at sum
  split at sum
  · rename_i hpred
    have hc : ((n / p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [Nat.cast_one]
      exact neg_inj.mp sum
    have hm : (n / p) % p = 1 % p := (ZMod.natCast_eq_natCast_iff _ _ p).mp hc
    exact ⟨hm.trans (Nat.mod_eq_of_lt hp.one_lt), hpred⟩
  · have impossible : (0 : ZMod p) = 1 := by simpa using congrArg Neg.neg sum
    exact False.elim (zero_ne_one impossible)

/-- The hypotheses needed by the two independent charge estimates. -/
theorem primeInputs {n : ℕ} (h : IsGiugaCounterexample n) :
    Local.Factors n n.primeFactors.toList ∧
    n < Product.total n.primeFactors.toList (fun p => n/p) := by
  have each : ∀ p ∈ n.primeFactors.toList, (n/p) % p = 1 ∧ p - 1 ∣ n - 1 := by
    intro p hp
    have hm := Finset.mem_toList.mp hp
    exact atPrime h (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)
  constructor
  · refine ⟨?_, ?_, ?_, fun p hp => (each p hp).1, fun p hp => (each p hp).2⟩
    · rw [Finset.length_toList]
      exact giuga_two_le_card h
    · rw [Finset.prod_toList]
      exact (giuga_prod_primeFactors h).symm
    · intro p hp
      have pr := Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)
      refine ⟨pr.two_le, fun d hd hlt he => ?_⟩
      rcases pr.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero he) with h1 | h2 <;> omega
  · obtain ⟨v, ⟨hv, he⟩, _⟩ := giuga_exists_value h
    have hs := List.sum_toFinset (fun p => n/p) n.primeFactors.nodup_toList
    rw [Finset.toList_toFinset, he] at hs
    exact Nat.lt_of_lt_of_eq (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left n hv)) hs

end Giuga.Second
