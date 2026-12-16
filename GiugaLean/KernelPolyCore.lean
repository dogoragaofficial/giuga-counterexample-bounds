import Lean.Elab.Term
import Tables
import GraphBounds

/-!
A short certificate for polynomial credits.  Each of the two kinds
of payment in a rule is nonnegative.  For any vertex, we may select one
rule paying it directly and one rule paying it through a predecessor.
These two payments are bounded by the full credit even when the two
indices coincide.  A zero index waives that payment.  Extra payments
not selected are unnecessary.

This file provides a proved, balanced lookup into the actual packed rule
lists. The two elaborators only refer to constants and literal arguments
of existing definitions. The kernel checks that each returned rule is
a member of the correct list, independently of all witness indices.
-/
namespace Giuga.Strengthened.Poly
open Giuga.Polynomial Giuga.Heights Giuga.Graph
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

open Lean in
elab "polyRuleDef% " id:ident : term => do
  let name := mkPrivateNameCore `Tables (`Giuga.Heights ++ id.getId)
  let info ← getConstInfo name
  return mkConst info.name

open Lean in
elab "polyRuleBits% " id:ident : term => do
  let name := mkPrivateNameCore `Tables (`Giuga.Heights ++ id.getId)
  let info ← getConstInfo name
  let some val := info.value? | throwError "expected packed rule definition"
  return val.appArg!

private def decode : Nat → Nat → List Rule := polyRuleDef% decode
private def unpack : Nat → Rule := polyRuleDef% unpack

private theorem read_mem (n z i : Nat) (h : i < n) :
    unpack (z >>> (56*i)) ∈ decode n z := by
  induction n generalizing z i with
  | zero => omega
  | succ n ih =>
    change unpack (z >>> (56*i)) ∈ unpack z :: decode n (z >>> 56)
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (56*i) 56, Nat.shiftRight_add]
      exact List.mem_cons_of_mem _ (ih _ _ (by omega))

structure Index (bs : List (List Rule)) where
  read : Nat → Rule
  valid : ∀ i, read i ∈ bs.flatten

def leaf (n z : Nat) : Index [decode (n+1) z] where
  read i := unpack (z >>> (56 * (if i < n+1 then i else 0)))
  valid i := List.mem_flatten.mpr ⟨_, List.mem_cons_self, read_mem _ _ _ (by split <;> omega)⟩

def join {xs ys : List (List Rule)} (cut : Nat) (a : Index xs) (b : Index ys) :
    Index (xs ++ ys) where
  read i := if i < cut then a.read i else b.read (i-cut)
  valid i := by
    rw [List.flatten_append]
    split
    · exact List.mem_append_left _ (a.valid _)
    · exact List.mem_append_right _ (b.valid _)

private def direct (p : Nat) (a : Rule) :=
  if p = a.r then (2*a.b)*a.L else 0

private def predPay (p : Nat) (a : Rule) :=
  if p = a.q then (a.e*a.t)*a.L else 0

private theorem single {a : Rule} {ws : List Rule} (ha : a ∈ ws) (f : Rule → Nat) :
    f a ≤ (ws.map f).sum := by
  induction ws with
  | nil => cases ha
  | cons w ws ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih ha) (Nat.le_add_left _ _)

private theorem separate (p : Nat) (ws : List Rule) :
    credit ws p = (ws.map (direct p)).sum + (ws.map (predPay p)).sum := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change (w.credit p + credit ws p) = _
    rw [ih, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    change (direct p w + predPay p w) + _ = _
    omega

def pay (f : Nat → Rule) (p i j : Nat) :=
  (if i = 0 then 0 else direct p (f (i-1))) +
  (if j = 0 then 0 else predPay p (f (j-1)))

private theorem pay_le {ws : List Rule} {f : Nat → Rule} (h : ∀ i, f i ∈ ws) (p i j : Nat) :
    pay f p i j ≤ credit ws p := by
  rw [pay, separate]
  apply Nat.add_le_add
  · split
    · exact Nat.zero_le _
    · exact single (h _) _
  · split
    · exact Nat.zero_le _
    · exact single (h _) _

/-- Two indices per polynomial, 15 bits each, least significant first. -/
def test (f g : Nat → Rule) : List Vertex → List Vertex → Nat → Bool
  | [], [], _ => true
  | a :: xs, b :: ys, z =>
    decide (a.p = b.p) && decide (b.g₀ ≤ a.g₀) && decide (b.g₁ ≤ a.g₁) &&
    decide (a.g₀ ≤ pay f a.p (z%32768) ((z >>> 15)%32768)) &&
    decide (a.g₁ ≤ pay g a.p ((z >>> 30)%32768) ((z >>> 45)%32768)) &&
    test f g xs ys (z >>> 60)
  | _, _, _ => false

def Bound (xs : List Vertex) : Prop :=
  ∀ a ∈ xs, a.g₀ ≤ credit ws0 a.p ∧ a.g₁ ≤ credit ws1 a.p

theorem sound {f g : Nat → Rule} (hf : ∀ i, f i ∈ ws0) (hg : ∀ i, g i ∈ ws1)
    {xs ys : List Vertex} {z : Nat} (h : test f g xs ys z = true) : Bound xs ∧ Bound ys := by
  induction xs generalizing ys z with
  | nil =>
    cases ys with
    | nil => simp [Bound]
    | cons => cases h
  | cons x xs ih =>
    cases ys with
    | nil => cases h
    | cons y ys =>
      rw [test] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨he,h0⟩,h1⟩,h2⟩,h3⟩,ht⟩ := h
      obtain ⟨hx,hy⟩ := ih ht
      have h4 := Nat.le_trans h2 (pay_le hf _ _ _)
      have h5 := Nat.le_trans h3 (pay_le hg _ _ _)
      refine ⟨List.forall_mem_cons.mpr ⟨⟨h4,h5⟩,hx⟩, List.forall_mem_cons.mpr ⟨?_,hy⟩⟩
      rw [← he]
      exact ⟨Nat.le_trans h0 h4, Nat.le_trans h1 h5⟩

theorem combine {xs ys xs' ys' : List Vertex}
    (a : Bound xs ∧ Bound ys) (b : Bound xs' ∧ Bound ys') :
    Bound (xs ++ xs') ∧ Bound (ys ++ ys') := by
  constructor
  · intro v hv
    exact (List.mem_append.mp hv).elim (a.1 v) (b.1 v)
  · intro v hv
    exact (List.mem_append.mp hv).elim (a.2 v) (b.2 v)

end Giuga.Strengthened.Poly
