import Lean.Elab.Term
import FundingData
import Systems
import GraphBounds

/-!
Kernel verification of the graph's CRT credits. A system payment needs one
witness that the prime belongs to the system's list. A predecessor payment
needs a layer containing the share. The test only adds payments from layers
whose keys are pairwise distinct. Unselected payments are nonnegative.

The elaborators below only name original packed constants and copy literal
arguments. Membership, payment sums and comparisons are proved in Lean.
-/
namespace Giuga.Strengthened.Fund
open Giuga.Funding Giuga.Product Giuga.Average Giuga.Graph
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

open Lean in
elab "fundBlock% " id:ident : term => do
  let name := mkPrivateNameCore `FundingData (`Giuga.Funding ++ id.getId)
  let info ← getConstInfo name
  return mkConst info.name

open Lean in
elab "fundBits% " id:ident : term => do
  let info ← getConstInfo (`Giuga.Systems ++ id.getId)
  let some val := info.value? | throwError "expected packed system"
  return val.getAppArgs[0]!.appArg!

private theorem packed_mem (n z i : Nat) (h : i < n) :
    (z >>> (20*i)) % 1048576 ∈ Systems.unpack n z := by
  induction n generalizing z i with
  | zero => omega
  | succ n ih =>
    rw [Systems.unpack]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.mul_succ, Nat.add_comm (20*i) 20, Nat.shiftRight_add]
      exact List.mem_cons_of_mem _ (ih _ _ (by omega))

structure Entry where
  row : Row
  read : Nat → Nat
  valid : ∀ i, read i ∈ row.C

def entry (u : Row) (n z : Nat) (h : u.C = Systems.unpack (n+1) z) : Entry where
  row := u
  read i := (z >>> (20 * (if i < n+1 then i else 0))) % 1048576
  valid i := by
    rw [h]
    exact packed_mem _ _ _ (by split <;> omega)

def black (p : Nat) : List Entry → Nat → Nat
  | [], _ => 0
  | a :: xs, z =>
    (if z%32768 = 0 then 0 else
      if a.read (z%32768-1) = p then W*a.row.j else 0) + black p xs (z >>> 15)

private theorem black_le (p : Nat) (xs : List Entry) (z : Nat) :
    black p xs z * (2 * log p) ≤
      total (xs.map Entry.row) (fun u => W * u.j * (2 * blackPiece u log p)) := by
  induction xs generalizing z with
  | nil => simp [black]
  | cons a xs ih =>
    rw [black, Nat.add_mul, List.map_cons, total_cons]
    apply Nat.add_le_add _ (ih _)
    split
    · simp
    · split
      · rename_i he
        have hp : p ∈ a.row.C := he ▸ a.valid _
        simp [blackPiece, hp]
      · simp

private def pick : Pack → List Pack → Nat → Pack
  | a, [], _ => a
  | a, _ :: _, 0 => a
  | _, b :: bs, i+1 => pick b bs i

private theorem pick_mem (a : Pack) (xs : List Pack) (i : Nat) :
    pick a xs i ∈ a :: xs := by
  induction xs generalizing a i with
  | nil => simp [pick]
  | cons b bs ih =>
    cases i with
    | zero => simp [pick]
    | succ i => exact List.mem_cons_of_mem _ (ih b i)

structure Index (bs : List (List Pack)) where
  read : Nat → Pack
  valid : ∀ i, read i ∈ bs.flatten

def leaf : (xs : List Pack) → xs ≠ [] → Index [xs]
  | [], h => False.elim (h rfl)
  | a :: xs, _ =>
    ⟨pick a xs, fun _ => List.mem_flatten.mpr ⟨_,List.mem_cons_self,pick_mem _ _ _⟩⟩

def join {xs ys : List (List Pack)} (cut : Nat) (a : Index xs) (b : Index ys) :
    Index (xs ++ ys) where
  read i := if i < cut then a.read i else b.read (i-cut)
  valid i := by
    rw [List.flatten_append]
    split
    · exact List.mem_append_left _ (a.valid _)
    · exact List.mem_append_right _ (b.valid _)

private def key (b : Pack) := 32*b.r+b.k
private def share (p : Nat) (b : Pack) := log b.r * b.layer.share p

private theorem total_cat (xs ys : List Pack) (f : Pack → Nat) :
    total (xs ++ ys) f = total xs f + total ys f := by
  simp [total]

private theorem distinct_le (f : Pack → Nat) {xs ys : List Pack}
    (hd : (xs.map key).Nodup) (hs : ∀ b ∈ xs, b ∈ ys) : total xs f ≤ total ys f := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨as,bs,rfl⟩ := List.mem_iff_append.mp (hs a List.mem_cons_self)
    have h : ∀ b ∈ xs, b ∈ as ++ bs := by
      intro b hb
      have hba : b ≠ a := fun e => hd.1 (List.mem_map.mpr ⟨b,hb,congrArg key e⟩)
      have ht := hs b (List.mem_cons_of_mem _ hb)
      simpa only [List.mem_append, List.mem_cons, hba, false_or] using ht
    have hu := ih hd.2 h
    rw [total_cat] at hu
    rw [total_cons, total_cat, total_cons]
    omega

private def picks (f : Nat → Pack) : Nat → Nat → List Pack
  | 0, _ => []
  | n+1, z => f (z%8192) :: picks f n (z >>> 13)

private theorem picks_mem {f : Nat → Pack} {ys : List Pack}
    (hf : ∀ i, f i ∈ ys) (n z : Nat) : ∀ b ∈ picks f n z, b ∈ ys := by
  induction n generalizing z with
  | zero => simp [picks]
  | succ n ih =>
    rw [picks, List.forall_mem_cons]
    exact ⟨hf _,ih _⟩

def white (f : Nat → Pack) (p n z : Nat) :=
  let xs := picks f n z
  if (xs.map key).Nodup then total xs (share p) else 0

private theorem white_le {f : Nat → Pack} {ys : List Pack}
    (hf : ∀ i, f i ∈ ys) (p n z : Nat) :
    white f p n z ≤ total (ys.map Pack.layer) (fun a => log a.r * a.share p) := by
  unfold white
  dsimp only
  split
  · rename_i hd
    have h := distinct_le (share p) hd (picks_mem hf n z)
    unfold total
    rw [List.map_map]
    exact h
  · exact Nat.zero_le _

/-- Zero credits need no hints. A positive row uses ten 15-bit system
indices, a 3-bit layer count and that many 13-bit layer indices. -/
def test (es : List Entry) (f : Nat → Pack) : List Vertex → Nat → Bool
  | [], _ => true
  | v :: vs, z =>
    if v.crt = 0 then test es f vs z else
      let n := (z >>> 150)%8
      decide (v.crt ≤ black v.p es z * (2 * log v.p) + white f v.p n (z >>> 153)) &&
        test es f vs (z >>> (153 + 13*n))

def Bound (rs : List Row) (bs : List Pack) (xs : List Vertex) : Prop :=
  ∀ v ∈ xs, v.crt ≤ allocated rs (bs.map Pack.layer) log v.p

theorem sound (es : List Entry) {f : Nat → Pack} {ys : List Pack}
    (hf : ∀ i, f i ∈ ys) {xs : List Vertex} {z : Nat} (h : test es f xs z = true) :
    Bound (es.map Entry.row) ys xs := by
  induction xs generalizing z with
  | nil => simp [Bound]
  | cons v vs ih =>
    rw [test] at h
    unfold Bound
    rw [List.forall_mem_cons]
    split at h
    · rename_i hz
      exact ⟨by rw [hz]; exact Nat.zero_le _, ih h⟩
    · dsimp only at h
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨Nat.le_trans h.1 (Nat.add_le_add (black_le _ _ _) (white_le hf _ _ _)), ih h.2⟩

theorem combine {rs : List Row} {bs : List Pack} {xs ys : List Vertex}
    (a : Bound rs bs xs) (b : Bound rs bs ys) : Bound rs bs (xs ++ ys) := by
  intro v hv
  exact (List.mem_append.mp hv).elim (a v) (b v)

theorem halves {rs : List Row} {bs : List Pack} {xs : List Vertex}
    (a : Bound rs bs (xs.take 128)) (b : Bound rs bs (xs.drop 128)) : Bound rs bs xs := by
  simpa only [List.take_append_drop] using combine a b

end Giuga.Strengthened.Fund
