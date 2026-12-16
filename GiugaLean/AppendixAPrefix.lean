/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

Modified from Giuga/MaxLean.lean at a09f71155ebfe10277546ddc91e1b755fe3afd24.
This file retains the five-way partition and the four easy branches.
It now derives the required small factors directly, omitting the old fifth
branch, the old count and both size conclusions. The namespace also changed.
This further adaptation reuses the partition, extending the cardinality
cutoff to 9086 and deriving the initial restrictions in Appendix A.
-/
import SecondCount
import SecondPrimeLocal
import AppendixABase

namespace Giuga.AppendixA
open Giuga Giuga.MaxLean

theorem forced {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) (hlt : P.card < 9086) :
    Interval.Core P.toList := by
  have hfrom9086 : 9086 ≤ P.card → Interval.Core P.toList := by omega
  rcases Prefix.normal_five_leaf_partition hP with hL1 | hL2 | hL3 | hL4 | hL5
  · -- Leaf L1: {3}, p_d = 5, C = 92,000
    have hsplit := split_normal_at_cut hP 5
    have hneed := need_lt_tail_sum hP hsum 5
    have hneed_lo : (66666 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 5)) := by
      rw [hL1]; unfold need Q_EASY; simp; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun _ => by rw [hL1]; decide) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL1_ok
    have hSc : (P.filter (· < 5)).card = 1 := by rw [hL1]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L2: ∅, p_d = 7, C = 87,000
    have hsplit := split_normal_at_cut hP 7
    have hneed := need_lt_tail_sum hP hsum 7
    have hneed_lo : (100000 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 7)) := by
      rw [hL2]; unfold need Q_EASY; simp
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL2_ok
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L3: {5}, p_d = 13, C = 68,000
    have hsplit := split_normal_at_cut hP 13
    have hneed := need_lt_tail_sum hP hsum 13
    have hneed_lo : (80000 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 13)) := by
      rw [hL3]; unfold need Q_EASY; simp; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun _ => by rw [hL3]; decide) (fun h => by cases h) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL3_ok
    have hSc : (P.filter (· < 13)).card = 1 := by rw [hL3]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)
  · -- Leaf L4: {5, 7}, p_d = 17, C = 97,000
    have hsplit := split_normal_at_cut hP 17
    have hneed := need_lt_tail_sum hP hsum 17
    have hneed_lo : (65714 : ℝ) / (Q_EASY : ℝ) ≤ need (P.filter (· < 17)) := by
      rw [hL4]; unfold need Q_EASY
      have hne : (5 : ℕ) ∉ ({7} : Finset ℕ) := by decide
      rw [Finset.sum_insert hne, Finset.sum_singleton]; norm_num
    have hT := checkEasyLeaf_sound (by decide) (by decide) (by norm_num) (by decide)
      (fun h => by cases h) (fun _ => by rw [hL4]; decide) (fun _ => by rw [hL4]; decide) (fun h => by cases h)
      hsplit.2.1 hsplit.2.2.1 hneed hneed_lo checkL4_ok
    have hSc : (P.filter (· < 17)).card = 2 := by rw [hL4]; decide
    have hcard := hsplit.2.2.2.2.2
    exact hfrom9086 (by omega)

  · have hs : ∀ p ∈ ({5,7,13} : Finset ℕ), p ∈ P.toList := by
      intro p hp
      rw [← hL5] at hp
      exact Finset.mem_toList.mpr (Finset.mem_filter.mp hp).1
    exact ⟨hs 5 (by decide), hs 7 (by decide), hs 13 (by decide)⟩

/-- Initial reduction in Appendix A, including the original allocation
budget with the actual cost of missing rows, before sorting the costs. -/
theorem initial {n : ℕ} (h : IsGiugaCounterexample n) (hk : n.primeFactors.card ≤ 8273) :
    Interval.Core n.primeFactors.toList ∧
    (∑ p ∈ n.primeFactors, n / p) = n + 1 ∧
    n.primeFactors.card ≤ 8266 ∧
    Count.cost n.primeFactors.toList Critical.rows +
        996000000000 * Count.largeCount n.primeFactors.toList + 321053000000000000 <
      1000000000000 * n.primeFactors.card + 312918294888153685 := by
  have core := forced (giuga_primeFactors_normal h) (giuga_recip_sum_gt_one h) (by omega)
  have loc := (Second.primeInputs h).1
  have covered := Critical.allocation (Critical.all_covered loc core)
  have cap := Count.allocation_bound loc.nodup loc.normal covered
  have cc := Critical.cap_checked
  obtain ⟨v, ⟨hv, hid⟩, _⟩ := giuga_exists_value h
  have hid' : Count.cofactorSum n n.primeFactors.toList = v * n + 1 := by
    have eq := List.sum_toFinset (fun p => n / p) n.primeFactors.nodup_toList
    rw [Finset.toList_toFinset] at eq
    exact eq.symm.trans hid
  have budget := Count.strict_budget loc.divisors hid'
  rw [Finset.length_toList] at budget
  have one : v = 1 := by omega
  have hm : n.primeFactors.card % 8 = (v + 1) % 8 := giuga_card_mod_eight h hid
  rw [one, Nat.one_mul] at hid
  exact ⟨core, hid, by omega, by omega⟩

theorem tail_ceiling {n : ℕ} (h : IsGiugaCounterexample n) (hk : n.primeFactors.card ≤ 8273) :
    Count.largeCount n.primeFactors.toList ≤ 131 ∧
    (n.primeFactors.card = 8146 → Count.largeCount n.primeFactors.toList ≤ 11) := by
  obtain ⟨_, _, hcap, hb⟩ := initial h hk
  omega

/-- The original-cutoff part of (24), applied directly to a composite
solution. The second conjunct uses the sharper ceiling for 8,146 factors. -/
theorem original_budget {n : ℕ} (h : IsGiugaCounterexample n) (hk : n.primeFactors.card ≤ 8273) :
    let ps := n.primeFactors.toList
    let omissions := (Reference.primes.filter (fun p => decide (p ∉ ps))).length
    cost baseCosts omissions (Count.largeCount ps) < base case8266 ∧
    (n.primeFactors.card = 8146 →
       cost baseCosts omissions (Count.largeCount ps) < base case8146) := by
  obtain ⟨_, _, hcap, hb⟩ := initial h hk
  have aux (par : Parameters) (bound : n.primeFactors.card ≤ 8135 + par.h) :
      cost baseCosts (Reference.primes.filter (fun p => decide (p ∉ n.primeFactors.toList))).length
        (Count.largeCount n.primeFactors.toList) < base par := by
    rw [← Critical.missing_eq]
    exact baseBudget _ par (by rwa [Finset.length_toList]) (by rwa [Finset.length_toList])
  exact ⟨aux case8266 hcap, fun he => aux case8146 (by rw [he]; decide)⟩

end Giuga.AppendixA

#print axioms Giuga.AppendixA.initial
#print axioms Giuga.AppendixA.tail_ceiling
#print axioms Giuga.AppendixA.original_budget
