import GraphChecks

/-!
Repeated lookup in a long left-associated append is expensive in the kernel.
Instead use a balanced tree of 136-bit blocks. The tests below use the original
vertex records. The lemma 'transfer' restores the exact original array lookup
and the original vertex predicate.
-/
namespace Giuga.VertexProof
open Giuga.Product Giuga.Graph
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

def raw (z i : Nat) : Edge :=
  let v := z >>> (136*i)
  ⟨v % 2^20, (v >>> 20) % 2^20, (v >>> 40) % 2^96⟩

def Fits (es : List Edge) (n : Nat) (get : Nat → Edge) : Prop :=
  es.length = n ∧ ∀ i, i < n → es[i]? = some (get i)

theorem block (n z : Nat) : Fits (decodeEdges n z) n (raw z) := by
  induction n generalizing z with
  | zero => simp [Fits, decodeEdges]
  | succ n ih =>
    obtain ⟨hlen, h⟩ := ih (z >>> 136)
    constructor
    · rw [decodeEdges, List.length_cons, hlen]
    · intro i hi
      cases i with
      | zero => simp [decodeEdges, raw]
      | succ i =>
        rw [decodeEdges, List.getElem?_cons_succ, h i (by omega)]
        simp only [raw, Nat.mul_succ, Nat.add_comm (136 * i) 136, Nat.shiftRight_add]

def branch (m : Nat) (f g : Nat → Edge) (i : Nat) : Edge :=
  if i < m then f i else g (i-m)

theorem join {es fs : List Edge} {m n} {f g}
    (h : Fits es m f) (k : Fits fs n g) :
    Fits (es ++ fs) (m+n) (branch m f g) := by
  constructor
  · rw [List.length_append, h.1, k.1]
  · intro i hi
    by_cases hlt : i < m
    · rw [List.getElem?_append_left (h.1.symm ▸ hlt), h.2 i hlt, branch, ite_eq_left hlt]
    · rw [List.getElem?_append_right (by rw [h.1]; omega), h.1, k.2 _ (by omega),
          branch, ite_eq_right hlt]

def ordered (m : Nat) : List Nat → Bool
  | [] => true
  | i :: is => decide (m ≤ i) && ordered (i+1) is

theorem ordered_sound {is : List Nat} {m : Nat} (h : ordered m is = true) :
    is.Nodup ∧ ∀ i ∈ is, m ≤ i := by
  induction is generalizing m with
  | nil => simp
  | cons i is ih =>
    rw [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hl, hm⟩ := ih h.2
    rw [List.nodup_cons]
    refine ⟨⟨fun hi => Nat.not_succ_le_self i (hm _ hi), hl⟩, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact Nat.le_trans h.1 (Nat.le_of_succ_le (hm _ hx))

def fast (d : Design) (get : Nat → Edge) (n : Nat) (v : Vertex) : Bool :=
  ordered 0 v.ids && decide ((∀ i ∈ v.ids, i < n) ∧
    2 * (recip v.p + d.coeff * Giuga.LogFloor.upperLog v.p) ≤
    2 * (d.alpha * v.g₀ + d.beta * v.g₁ + 2 * d.mu * v.crt) +
    v.spare + total v.ids (fun i => (get i).charge v.p))

theorem transfer {vs : List Vertex} {es : List Edge} {n} {get} {d : Design}
    (fit : Fits es n get) (h : vs.all (fast d get n) = true) :
    vs.all (rowOK d (getEdge es.toArray) es.toArray.size) = true := by
  rw [List.size_toArray, fit.1]
  apply List.all_eq_true.mpr
  intro v hv
  have hh := List.all_eq_true.mp h v hv
  rw [fast, Bool.and_eq_true, decide_eq_true_eq] at hh
  rw [rowOK, decide_eq_true_eq]
  refine ⟨(ordered_sound hh.1).1, hh.2.1, ?_⟩
  have ht : total v.ids (fun i => (getEdge es.toArray i).charge v.p) =
      total v.ids (fun i => (get i).charge v.p) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    simp [getEdge, List.getElem?_toArray, fit.2 i (hh.2.1 i hi)]
  rw [ht]
  exact hh.2.2

theorem both {xs ys : List Vertex} {f : Vertex → Bool}
    (a : xs.all f = true) (b : ys.all f = true) :
    (xs ++ ys).all f = true := by
  rw [List.all_append, a, b]; rfl

theorem splice {xs : List Vertex} {f : Vertex → Bool} (k : Nat)
    (a : (xs.take k).all f = true) (b : (xs.drop k).all f = true) :
    xs.all f = true := by
  simpa only [List.take_append_drop] using both a b

end Giuga.VertexProof
