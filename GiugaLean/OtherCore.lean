import Local
namespace Giuga.Other

set_option exponentiation.threshold 500000
set_option maxHeartbeats 10000000
set_option maxRecDepth 20000

abbrev Star := Nat × List Nat
def price (p : Nat) := (1000000000000 + p - 1) / p

def decode : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, z => (2 * (z % 524288) + 1) :: decode k (z / 524288)

def decodeRows : Nat → Nat → List Star
  | 0, _ => []
  | k+1, z =>
    let m := (z / 524288) % 4096
    let u := z / 2147483648
    ((2 * (z % 524288) + 1), decode m u) :: decodeRows k (u / 524288 ^ m)

def paid : List Nat → Nat
  | [] => 0
  | p :: ps => price p + paid ps

def valid (s : Star) : Bool :=
  (s.1 :: s.2).all (fun p => decide (p % 2 = 1)) &&
    s.2.all (fun q => decide ((q - 1) % s.1 = 0)) && decide (paid s.2 ≤ price s.1)

def cost : List Star → Nat
  | [] => 0
  | s :: ss => price s.1 + cost ss

def bits : List Nat → Nat
  | [] => 0
  | p :: ps => 1 <<< (p/2) ||| bits ps

def masks : List Star → Nat
  | [] => 0
  | s :: ss => bits (s.1 :: s.2) ||| masks ss

/-- A mask is supported by a collection of stars of the given price.
Each center excludes all its leaves, and the total price of the leaves
is no greater than the price of the center. -/
def Good (m k : Nat) : Prop :=
  ∃ ss : List Star, masks ss = m ∧ ss.all valid = true ∧ cost ss = k

theorem masks_append (as bs : List Star) :
    masks (as ++ bs) = masks as ||| masks bs := by
  induction as with
  | nil => simp [masks]
  | cons s ss ih => simp only [List.cons_append, masks, ih, Nat.or_assoc]

theorem cost_append (as bs : List Star) :
    cost (as ++ bs) = cost as + cost bs := by
  induction as with
  | nil => simp [cost]
  | cons s ss ih => simp only [List.cons_append, cost, ih, Nat.add_assoc]

theorem Good.join {m k m' k' : Nat} (h : Good m k) (h' : Good m' k') :
    Good (m ||| m') (k + k') := by
  obtain ⟨ss, rfl, hs, rfl⟩ := h
  obtain ⟨tt, rfl, ht, rfl⟩ := h'
  exact ⟨ss ++ tt, masks_append _ _, by rw [List.all_append, hs, ht]; rfl, cost_append _ _⟩

end Giuga.Other
