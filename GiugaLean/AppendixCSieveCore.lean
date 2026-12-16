import AppendixCStars

/-!
Static stars for the quotient sieve in Appendix C.1.

The bit mask uses one bit per odd number, as in AppendixCStars.lean.
A star with center a and leaves L costs weight a unconditionally.
If a fails the test, even taking *all* leaves costs at most paid L.
The difference can therefore be credited without any tests on L.
Rows omitted from the discount list retain their unconditional cost.

The mask and claim lemmas below are adapted from AppendixCStars.lean
and OtherCore.lean. Rows need not be disjoint for soundness.
-/
namespace Giuga.AppendixC.Sieve

set_option exponentiation.threshold 1000000
set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

def core : List Nat := [5,7,13,17,19]
def weight (p : Nat) := fee p - 31250 * p.log2

/-- 20-bit half-indices, least significant first. -/
def decode : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, z => (2 * (z % 1048576) + 1) :: decode k (z >>> 20)

/-- A 20-bit center index, 12-bit count, and 20 bits per leaf. -/
def decodeRows : Nat → Nat → List Star
  | 0, _ => []
  | k+1, z =>
    let m := (z >>> 20) % 4096
    let u := z >>> 32
    ((2 * (z % 1048576) + 1), decode m u) :: decodeRows k (u >>> (20*m))

def paid : List Nat → Nat
  | [] => 0
  | p :: ps => weight p + paid ps

def valid (s : Star) : Bool :=
  (s.1 :: s.2).all (fun p => decide (p % 2 = 1)) &&
    s.2.all (fun q => decide ((q - 1) % s.1 = 0)) && decide (paid s.2 ≤ weight s.1)

def cost : List Star → Nat
  | [] => 0
  | s :: ss => weight s.1 + cost ss

abbrev masks := Giuga.AppendixC.masks
abbrev Discounts := List (Nat × Nat)

def discount (s : Star) : Nat × Nat := (s.1, weight s.1 - paid s.2)

def saved (good : Nat → Bool) : Discounts → Nat
  | [] => 0
  | (a,d) :: ds => (if good a then 0 else d) + saved good ds

theorem saved_append (good : Nat → Bool) (ds es : Discounts) :
    saved good (ds ++ es) = saved good ds + saved good es := by
  induction ds with
  | nil => simp [saved]
  | cons d ds ih => simp only [List.cons_append, saved, ih, Nat.add_assoc]

/-- Every claimed saving is backed by the rows paid for in this mask. -/
def Good (m b : Nat) (ds : Discounts) : Prop :=
  ∃ ss : List Star, masks ss = m ∧ ss.all valid = true ∧ cost ss = b ∧
    ∀ good : Nat → Bool, saved good ds ≤ saved good (ss.map discount)

theorem Good.full {ss : List Star} {m b : Nat} {ds : Discounts}
    (hm : masks ss = m) (hv : ss.all valid = true) (hc : cost ss = b)
    (hd : ss.map discount = ds) : Good m b ds :=
  ⟨ss, hm, hv, hc, fun good => by rw [hd]; exact Nat.le_refl _⟩

theorem Good.tail {ss : List Star} {m b : Nat}
    (hm : masks ss = m) (hv : ss.all valid = true) (hc : cost ss = b) : Good m b [] :=
  ⟨ss, hm, hv, hc, fun _ => Nat.zero_le _⟩

theorem masks_append (as bs : List Star) :
    masks (as ++ bs) = masks as ||| masks bs := by
  induction as with
  | nil => simp [masks, AppendixC.masks]
  | cons s ss ih =>
    change bits (s.1 :: s.2) ||| masks (ss ++ bs) = (bits (s.1 :: s.2) ||| masks ss) ||| masks bs
    rw [ih, Nat.or_assoc]

theorem cost_append (as bs : List Star) :
    cost (as ++ bs) = cost as + cost bs := by
  induction as with
  | nil => simp [cost]
  | cons s ss ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

theorem Good.join {m b m' b' : Nat} {ds es : Discounts}
    (h : Good m b ds) (h' : Good m' b' es) : Good (m ||| m') (b+b') (ds ++ es) := by
  obtain ⟨ss, rfl, hs, rfl, hd⟩ := h
  obtain ⟨tt, rfl, ht, rfl, he⟩ := h'
  refine ⟨ss ++ tt, masks_append _ _, by rw [List.all_append, hs, ht]; rfl,
    cost_append _ _, fun good => ?_⟩
  rw [List.map_append, saved_append, saved_append]
  exact Nat.add_le_add (hd good) (he good)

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
  if p ∈ xs then weight p else 0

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
    weight p ≤ claim [p] ys := by
  induction ys with
  | nil => simp at hp
  | cons q qs ih =>
    rw [claim]
    rcases List.mem_cons.mp hp with he | hm
    · subst q; simp [selected]
    · exact Nat.le_trans (ih hm) (Nat.le_add_left _ _)

private theorem total_mem {p : Nat} {ss : List Star}
    (hv : ss.all valid = true) (ho : p % 2 = 1)
    (h : (masks ss).testBit (p/2) = true) : weight p ≤ total [p] ss := by
  induction ss with
  | nil => simp [masks, AppendixC.masks] at h
  | cons s ss ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    have hs := hv.1
    simp only [valid, Bool.and_eq_true] at hs
    rw [masks, AppendixC.masks, Nat.testBit_or, Bool.or_eq_true] at h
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

private theorem total_upper {xs : List Nat} {ss : List Star} {good : Nat → Bool}
    (hn : ∀ p ∈ xs, ∀ q ∈ xs, ¬ p ∣ q - 1) (hv : ss.all valid = true)
    (hg : ∀ p ∈ xs, good p = true) :
    total xs ss + saved good (ss.map discount) ≤ cost ss := by
  induction ss with
  | nil => simp [total, saved, cost]
  | cons s ss ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    have hs := hv.1
    simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
    rw [total, cost, List.map_cons, discount, saved, Nat.add_add_add_comm]
    apply Nat.add_le_add _ (ih hv.2)
    rw [claim, selected]
    split
    · next hp =>
      have hz := claim_zero (xs := xs) (ys := s.2)
        (fun q hq hmem => hn s.1 hp q hmem (Nat.dvd_of_mod_eq_zero (hs.1.2 q hq)))
      simp [hz, hg s.1 hp]
    · have hp := claim_paid xs s.2
      split <;> omega

/-- Apply a certificate to any compatible list of selected vertices.
Only the selected vertices need to pass the test. -/
theorem Good.bound {xs : List Nat} {m b : Nat} {ds : Discounts} {good : Nat → Bool}
    (cert : Good m b ds) (hnd : xs.Nodup)
    (hn : ∀ p ∈ xs, ∀ q ∈ xs, ¬ p ∣ q - 1)
    (hc : ∀ p ∈ xs, p % 2 = 1 ∧ m.testBit (p/2) = true)
    (hg : ∀ p ∈ xs, good p = true) :
    paid xs + saved good ds ≤ b := by
  obtain ⟨ss, rfl, hv, rfl, hd⟩ := cert
  exact Nat.le_trans (Nat.add_le_add (total_lower hnd hv hc) (hd good))
    (total_upper hn hv hg)

end Giuga.AppendixC.Sieve

#print axioms Giuga.AppendixC.Sieve.Good.bound
