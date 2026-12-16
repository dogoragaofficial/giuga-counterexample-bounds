import Prefix
import Critical
import ReferenceCF
import SecondCountBudget
import SecondCountSplit

/-!
Second proof of the factor-count bound. The arithmetic bridge works
directly with the normal finite set and its cofactor sum. A single
linear allocation cut and an unordered-prefix estimate do the rest.
-/
namespace Giuga.Second

/-- Below 17, compatibility with 7 excludes both 2 and 3. Compatibility
with 5 excludes 11. The other primes are the certified head of the list. -/
private theorem known_small (p : ℕ) (hl : p < 17) (hp : Nat.Prime p)
    (h7 : ¬ p ∣ 6) (h5 : (p - 1) % 5 ≠ 0) : p ∈ Reference.primes := by
  have check : ∀ i : Fin 17, Nat.Prime i.val → ¬ i.val ∣ 6 → (i.val - 1) % 5 ≠ 0 →
      i.val = 5 ∨ i.val = 7 ∨ i.val = 13 := by decide
  have head : 5 ∈ Reference.primes ∧ 7 ∈ Reference.primes ∧ 13 ∈ Reference.primes := by
    decide +kernel
  have hc : p = 5 ∨ p = 7 ∨ p = 13 := check ⟨p, hl⟩ hp h7 h5
  rcases hc with rfl | rfl | rfl
  · exact head.1
  · exact head.2.1
  · exact head.2.2

private theorem covers {P : Finset ℕ} (hn : IsNormalOddPrimeSet P)
    (hc : Interval.Core P.toList) :
    ∀ p ∈ P.toList, p ≤ 321053 → p ∈ Reference.primes ∨ p ∈ Reference.outside := by
  intro p hmem hu
  have hp := Finset.mem_toList.mp hmem
  have hpr := (hn.1 p hp).1
  obtain ⟨h5, h7, h13⟩ := hc
  have avoid (q : ℕ) (hq : q ∈ P.toList) : (p - 1) % q ≠ 0 :=
    fun he => hn.not_dvd_sub_one (Finset.mem_toList.mp hq) hp (Nat.dvd_of_mod_eq_zero he)
  rcases Nat.lt_or_ge p 17 with hl | hl
  · exact Or.inl (known_small p hl hpr
      (hn.not_dvd_sub_one hp (Finset.mem_toList.mp h7)) (avoid 5 h5))
  · refine Reference.coverage p hl hu ?_ (avoid 5 h5) (avoid 7 h7) (avoid 13 h13)
    intro q hq hlt he
    have := hpr.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero he)
    omega

/-- A composite solution of the power-sum congruence has at least 8146
distinct prime divisors. -/
theorem count {n : ℕ} (h : Giuga.IsGiugaCounterexample n) : 8146 ≤ n.primeFactors.card := by
  apply Nat.le_of_not_gt
  intro small
  have hn := giuga_primeFactors_normal h
  have hc := Prefix.forced hn (giuga_recip_sum_gt_one h) small
  have ha := Critical.allocation (covers hn hc)
  obtain ⟨v, ⟨hv, hid⟩, _⟩ := giuga_exists_value h
  have hlist : Count.cofactorSum n n.primeFactors.toList = v * n + 1 := by
    have he := List.sum_toFinset (fun p => n / p) n.primeFactors.nodup_toList
    rw [Finset.toList_toFinset] at he
    exact he.symm.trans hid
  have hmod : (v + 1) % 8 = n.primeFactors.toList.length % 8 := by
    rw [Finset.length_toList]
    exact (giuga_card_mod_eight h hid).symm
  have hnormal : Count.normal n.primeFactors.toList := fun _ hx _ hy =>
    hn.not_dvd_sub_one (Finset.mem_toList.mp hx) (Finset.mem_toList.mp hy)
  have hdiv : ∀ p ∈ n.primeFactors.toList, 0 < p ∧ p ∣ n := by
    intro p hp
    have hm := Finset.mem_toList.mp hp
    exact ⟨(Nat.prime_of_mem_primeFactors hm).pos, Nat.dvd_of_mem_primeFactors hm⟩
  have hs : n.primeFactors.toList.length < 8146 := by rwa [Finset.length_toList]
  obtain ⟨hv1, hk, cut⟩ := one_cut n.primeFactors.nodup_toList hnormal hdiv hv hlist hmod
    hs ha Critical.cap_checked Critical.sf70
  rw [Critical.missing_eq] at cut
  have hsum : total n.primeFactors.toList = n.primeFactors.toList.prod + 1 := by
    have he : n.primeFactors.toList.prod = n := by
      rw [Finset.prod_toList]
      exact (giuga_prod_primeFactors h).symm
    unfold total
    rw [he, hlist, hv1, Nat.one_mul]
  have hdelta : total Reference.primes = Reference.g + Reference.delta := by
    unfold total
    rw [Reference.product_eq]
    exact Reference.cofactor_eq
  have hu := small_reference Reference.product_eq hdelta Reference.approx
    Reference.distinct Reference.bounds Reference.primes_length n.primeFactors.nodup_toList
    (fun p hp => (hdiv p hp).1) hsum hk cut
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 10) (by decide : 28453 ≤ 40732)
  exact (Nat.not_lt_of_ge (Nat.le_trans hu hpow)) Reference.g_lower

end Giuga.Second

#print axioms Giuga.Second.count
