import Allocation
import Local

/-!
Glue the checked finite critical allocation to the arbitrary prime list.
At the critical prefix all outside vertices have one complete payment,
so checking the recipient bit mask suffices. No lookup of all pairs of
vertices and rows is required.
-/

namespace Giuga.Critical
open Giuga.Count Giuga.Reference

private theorem sources (ps : List Nat) (z : Nat) :
    (decodeRows ps z).map Row.p = ps := by
  induction ps generalizing z with
  | nil => rfl
  | cons p ps ih =>
    rw [decodeRows, List.map_cons]
    exact congrArg (List.cons p) (ih _)

private theorem full_credit {ps : List Nat} {z : Nat} {r : Row}
    (h : r ∈ decodeRows ps z) :
    r.capacity = weight r.p ∧ ∀ e ∈ r.credits, e.2 = weight e.1 := by
  induction ps generalizing z with
  | nil => simp [decodeRows] at h
  | cons p ps ih =>
    rw [decodeRows, List.mem_cons] at h
    rcases h with he | ht
    · subst r
      refine ⟨rfl, ?_⟩
      intro e he
      obtain ⟨q, _, hq⟩ := List.mem_map.mp he
      rw [← hq]
    · exact ih ht

private theorem term_le_sum {α : Type} {x : α} {xs : List α}
    (h : x ∈ xs) (f : α → Nat) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with he | ht
    · rw [he]; omega
    · have := ih ht
      omega

private theorem reference_credit {ps : List Nat} {z p : Nat} (h : p ∈ ps) :
    weight p ≤ claimed [p] (decodeRows ps z) := by
  rw [← sources ps z] at h
  obtain ⟨r, hr, he⟩ := List.mem_map.mp h
  apply Nat.le_trans _ (term_le_sum hr (Row.claim [p]))
  rw [Row.claim, (full_credit hr).1, he]
  simp [selected]

private theorem recipient_credit {ps : List Nat} {z p : Nat}
    (h : p ∈ (decodeRows ps z).flatMap (fun r => r.credits.map Prod.fst)) :
    weight p ≤ claimed [p] (decodeRows ps z) := by
  obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp h
  obtain ⟨e, he, hp⟩ := List.mem_map.mp he
  apply Nat.le_trans _ (term_le_sum hr (Row.claim [p]))
  rw [Row.claim]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  apply Nat.le_trans _ (term_le_sum he (fun x => selected [p] x.1 x.2))
  rw [(full_credit hr).2 e he, hp]
  simp [selected]

private theorem zero_weight {p : Nat} (h : 321053 < p) : weight p = 0 := by
  have ht : (321053000000000000 + p - 1) / p < 1000000000001 :=
    (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).mpr (by omega)
  unfold weight
  omega

theorem allocation {S : List Nat}
    (hall : ∀ p ∈ S, p ≤ 321053 → p ∈ primes ∨ p ∈ outside) :
    Allocation S rows := by
  constructor
  · intro r hr
    have hr' := List.all_eq_true.mp rows_checked r hr
    rw [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr'
    exact ⟨hr'.1, fun e he => Nat.dvd_iff_mod_eq_zero.mpr (of_decide_eq_true (hr'.2 e he))⟩
  · intro p hp
    by_cases h : p ≤ 321053
    · rcases hall p hp h with hpr | hpo
      · unfold rows
        exact reference_credit hpr
      · have ho := (mask_mem outside p).mpr hpo
        rw [← recipient_mask] at ho
        have hrec : p ∈ recipients := (mask_mem recipients p).mp ho
        unfold recipients rows at hrec
        exact recipient_credit hrec
    · rw [zero_weight (by omega)]
      exact Nat.zero_le _

theorem missing_eq (S : List Nat) :
    missing S rows = (primes.filter (fun p => decide (p ∉ S))).length := by
  have he : rows.map Row.p = primes := by unfold rows; exact sources _ _
  rw [← he, List.filter_map, List.length_map]
  rfl

theorem thresholds : Thresholds rows :=
  ⟨cap_checked, sf225, sf190, sf150, sf70⟩

theorem certificate {S : List Nat}
    (hall : ∀ p ∈ S, p ≤ 321053 → p ∈ primes ∨ p ∈ outside) :
    ∃ rs, Allocation S rs ∧ (capacitySum rs ≤ 304040100572397187 ∨
      (missing S rs = (primes.filter (fun p => decide (p ∉ S))).length ∧ Thresholds rs)) :=
  ⟨rows, allocation hall, Or.inr ⟨missing_eq S, thresholds⟩⟩

private theorem head_in : 5 ∈ primes ∧ 7 ∈ primes ∧ 13 ∈ primes := by decide +kernel

theorem all_covered {n : Nat} {S : List Nat} (h : Giuga.Local.Factors n S)
    (hc : Giuga.Interval.Core S) :
    ∀ p ∈ S, p ≤ 321053 → p ∈ primes ∨ p ∈ outside := by
  intro p hp hu
  obtain ⟨h5, h7, h13⟩ := hc
  by_cases hlow : 17 ≤ p
  · exact coverage p hlow hu (h.prime p hp).2 (h.compat 5 h5 p hp (by omega))
      (h.compat 7 h7 p hp (by omega)) (h.compat 13 h13 p hp (by omega))
  · have h2 := h.odd p hp
    have h3 : p ≠ 3 := by
      intro he
      subst p
      exact h.normal 3 hp 7 h7 (by decide)
    have h11 : p ≠ 11 := by
      intro he
      subst p
      exact h.normal 5 h5 11 hp (by decide)
    have hl := (h.prime p hp).1
    have hm : 3 < p := by omega
    have h3p := (h.prime p hp).2 3 (by decide) hm
    have hcase : p = 5 ∨ p = 7 ∨ p = 13 := by omega
    left
    rcases hcase with rfl | rfl | rfl
    · exact head_in.1
    · exact head_in.2.1
    · exact head_in.2.2

theorem input {n v : Nat} {S : List Nat} (h : Giuga.Local.Factors n S)
    (hc : Giuga.Interval.Core S)
    (hv : 0 < v) (hid : cofactorSum n S = v * n + 1)
    (hr : (v + 1) % 8 = S.length % 8) :
    Input S n v (primes.filter (fun p => decide (p ∉ S))).length :=
  ⟨h.nodup, h.divisors, h.normal, hv, hid, hr, certificate (all_covered h hc)⟩

end Giuga.Critical
