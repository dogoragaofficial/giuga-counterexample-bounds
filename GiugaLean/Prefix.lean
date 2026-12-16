/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes

Modified from Giuga/MaxLean.lean at a09f71155ebfe10277546ddc91e1b755fe3afd24.
This file retains the five-way partition and the four easy branches.
It now derives the required small factors directly, omitting the old fifth
branch, the old count and both size conclusions. The namespace also changed.
-/
import Giuga.MaxLeanSoundness
import Giuga.MaxLeanCertL1
import Giuga.MaxLeanCertL2
import Giuga.MaxLeanCertL3
import Giuga.MaxLeanCertL4
import Mathlib.Tactic
import Interval

namespace Giuga.Prefix
open Giuga Giuga.MaxLean

/-- Exhaustive 5-leaf partition of every normal odd prime set `P`:
- `L1`: `3 ∈ P` (`P.filter (· < 5) = {3}`)
- `L2`: `3 ∉ P ∧ 5 ∉ P` (`P.filter (· < 7) = ∅`)
- `L3`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∉ P` (`P.filter (· < 13) = {5}`)
- `L4`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∈ P ∧ 13 ∉ P` (`P.filter (· < 17) = {5, 7}`)
- `L5`: `3 ∉ P ∧ 5 ∈ P ∧ 7 ∈ P ∧ 13 ∈ P` (`P.filter (· < 17) = {5, 7, 13}`). -/
theorem normal_five_leaf_partition {P : Finset ℕ} (hP : IsNormalOddPrimeSet P) :
    P.filter (· < 5) = {3} ∨
    P.filter (· < 7) = ∅ ∨
    P.filter (· < 13) = {5} ∨
    P.filter (· < 17) = {5, 7} ∨
    P.filter (· < 17) = {5, 7, 13} := by
  have hodd_small : ∀ x ∈ P, x < 17 → x = 3 ∨ x = 5 ∨ x = 7 ∨ x = 11 ∨ x = 13 := by
    intro x hx hlt
    obtain ⟨hpr, hodd⟩ := hP.1 x hx
    rcases hodd with ⟨t, rfl⟩
    have h2 := hpr.two_le
    have : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; norm_num at hpr
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exfalso; norm_num at hpr
  by_cases h3 : 3 ∈ P
  · left
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hxP, hlt⟩
      rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl <;> omega
    · rintro rfl; exact ⟨h3, by decide⟩
  · by_cases h5 : 5 ∈ P
    · have h11 : 11 ∉ P := fun h11 => hP.2 5 h5 11 h11 (by decide) (by decide)
      by_cases h7 : 7 ∈ P
      · by_cases h13 : 13 ∈ P
        · right; right; right; right
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxP, hlt⟩
            rcases hodd_small x hxP hlt with rfl | rfl | rfl | rfl | rfl
            · exact absurd hxP h3
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact absurd hxP h11
            · exact Or.inr (Or.inr rfl)
          · rintro (rfl | rfl | rfl)
            · exact ⟨h5, by decide⟩
            · exact ⟨h7, by decide⟩
            · exact ⟨h13, by decide⟩
        · right; right; right; left
          ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hxP, hlt⟩
            rcases hodd_small x hxP hlt with rfl | rfl | rfl | rfl | rfl
            · exact absurd hxP h3
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd hxP h11
            · exact absurd hxP h13
          · rintro (rfl | rfl)
            · exact ⟨h5, by decide⟩
            · exact ⟨h7, by decide⟩
      · right; right; left
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hxP, hlt⟩
          rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl
          · exact absurd hxP h3
          · rfl
          · exact absurd hxP h7
          · exact absurd hxP h11
          · omega
        · rintro rfl; exact ⟨h5, by decide⟩
    · right; left
      ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hxP hlt
      rcases hodd_small x hxP (by omega) with rfl | rfl | rfl | rfl | rfl
      · exact h3 hxP
      · exact h5 hxP
      · omega
      · omega
      · omega


theorem forced {P : Finset ℕ} (hP : IsNormalOddPrimeSet P)
    (hsum : (1 : ℝ) < ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) (hlt : P.card < 8146) :
    Interval.Core P.toList := by
  have hfrom9086 : 9086 ≤ P.card → Interval.Core P.toList := by omega
  rcases normal_five_leaf_partition hP with hL1 | hL2 | hL3 | hL4 | hL5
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

end Giuga.Prefix
