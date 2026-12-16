import FundingData

/-!
Verify the two order certificates by tracking the previous base and
the product of all *completed* groups. A repeated base needs a smaller
exponent. A new base must be coprime to that product and the previous
base. The initial fictitious group has base 1 and exponent 0.
-/
namespace Giuga.Strengthened
open Giuga.Funding Giuga.Average

private def scan : List Layer → Nat → Nat → Nat → Bool
  | [], _, _, _ => true
  | x :: xs, r, k, a =>
      if x.r = r then decide (x.k < k) && scan xs r x.k a
      else decide (Nat.gcd (a*r) x.r = 1) && scan xs x.r x.k (a*r)

private theorem scan_sound {xs : List Layer} {r k a : Nat}
    (active : Nat.Coprime a r) (h : scan xs r k a = true) :
    xs.Pairwise Layer.order ∧
      ∀ v ∈ xs, Nat.Coprime a v.r ∧ ((r = v.r ∧ v.k < k) ∨ Nat.Coprime r v.r) := by
  induction xs generalizing r k a with
  | nil => simp
  | cons x xs ih =>
    rw [scan] at h
    split at h
    · rename_i he
      rw [Bool.and_eq_true] at h
      obtain ⟨hlt, ht⟩ := h
      have hk : x.k < k := of_decide_eq_true hlt
      obtain ⟨pw, tail⟩ := ih active ht
      refine ⟨List.pairwise_cons.mpr ⟨?_, pw⟩, ?_⟩
      · intro v hv
        unfold Layer.order
        rw [he]
        exact (tail v hv).2
      · intro v hv
        rcases List.mem_cons.mp hv with hev | hv
        · subst v
          -- In this branch coprimality with earlier groups follows
          -- from the invariant on the preceding active base.
          exact ⟨by rw [he]; exact active, Or.inl ⟨he.symm, hk⟩⟩
        · obtain ⟨hc, hprev⟩ := tail v hv
          refine ⟨hc, ?_⟩
          rcases hprev with ⟨eq, lt⟩ | cp
          · exact Or.inl ⟨eq, Nat.lt_trans lt hk⟩
          · exact Or.inr cp
    · rw [Bool.and_eq_true] at h
      obtain ⟨hg, ht⟩ := h
      have hcp : Nat.Coprime (a*r) x.r := of_decide_eq_true hg
      obtain ⟨pw, tail⟩ := ih hcp ht
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => (tail v hv).2, pw⟩, ?_⟩
      intro v hv
      have cp : Nat.Coprime (a*r) v.r := by
        rcases List.mem_cons.mp hv with hev | hv
        · exact hev.symm ▸ hcp
        · exact (tail v hv).1
      have c := Nat.coprime_mul_iff_left.mp cp
      exact ⟨c.1, Or.inr c.2⟩

set_option maxHeartbeats 6000000
set_option maxRecDepth 32000

theorem small_order : smallLayers.Pairwise Layer.order :=
  (scan_sound (xs := smallLayers) (r := 1) (k := 0) (a := 1) (by decide) (by decide +kernel)).1

theorem high_order : highLayers.Pairwise Layer.order :=
  (scan_sound (xs := highLayers) (r := 1) (k := 0) (a := 1) (by decide) (by decide +kernel)).1

end Giuga.Strengthened

#print axioms Giuga.Strengthened.small_order
#print axioms Giuga.Strengthened.high_order
