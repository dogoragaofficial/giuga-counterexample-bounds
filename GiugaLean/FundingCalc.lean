import FundingData

/-!
Verified sparse accounting for predecessor shares and prime-square credits.
An array is used for fast lookup. Its entries are proved to be lower bounds
on exactly the credits defined in Average. No entry is assumed correct.
-/
namespace Giuga.Funding

open Giuga.Product Giuga.Average

abbrev Payments := List (Nat × Nat)
def amount (xs : Payments) (p : Nat) := total xs (fun z => if z.1 = p then z.2 else 0)

def packOK (rs : List Row) (b : Pack) :=
  b.entries.all (fun z => decide (b.layer.m ∣ z.1 - 1)) &&
  decide (total b.entries Prod.snd ≤ W * total rs b.layer.onRow)

private theorem paid_trigger {xs : Payments} {m p : Nat}
    (h : ∀ z ∈ xs, m ∣ z.1 - 1) (hp : 0 < amount xs p) : m ∣ p - 1 := by
  induction xs with
  | nil => simp [amount] at hp
  | cons a xs ih =>
    by_cases he : a.1 = p
    · rw [← he]; exact h a (by simp)
    · apply ih (fun z hz => h z (by simp [hz]))
      simpa [amount, he] using hp

private theorem single_cost (x v : Nat) {ps : List Nat} (h : ps.Nodup) :
    total ps (fun p => if x = p then v else 0) ≤ v := by
  induction ps with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.nodup_cons.mp h
    rw [total_cons]
    by_cases he : x = p
    · subst x
      have hz := total_le (xs := ps) (f := fun q => if p = q then v else 0)
          (g := fun _ => 0) (by
            intro q hq
            have hn : p ≠ q := fun e => hp (e ▸ hq)
            simp [hn])
      rw [total_zero] at hz
      simp only [↓reduceIte]
      omega
    · simpa only [ite_eq_right he, Nat.zero_add] using ih ht

private theorem total_cost (xs : Payments) {ps : List Nat} (h : ps.Nodup) :
    total ps (amount xs) ≤ total xs Prod.snd := by
  induction xs with
  | nil =>
    change total ps (fun _ => 0) ≤ 0
    exact Nat.le_of_eq (total_zero ps)
  | cons a xs ih =>
    have he : amount (a :: xs) = fun p => (if a.1 = p then a.2 else 0) + amount xs p := by
      funext p; simp [amount]
    rw [he, total_add, total_cons]
    exact Nat.add_le_add (single_cost a.1 a.2 h) ih

theorem allocation {bs : List Pack} {rs : List Row} {ps : List Nat}
    (h : bs.all (packOK rs) = true) (hnd : ps.Nodup) :
    Allocation ps rs (bs.map Pack.layer) := by
  constructor
  · intro a ha p _ hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have he := List.all_eq_true.mp h b hb
    rw [packOK, Bool.and_eq_true] at he
    have ht := he.1
    exact paid_trigger (xs := b.entries) (fun z hz =>
      of_decide_eq_true (List.all_eq_true.mp ht z hz)) hp
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have he := List.all_eq_true.mp h b hb
    rw [packOK, Bool.and_eq_true] at he
    have ht := he.2
    exact Nat.le_trans (total_cost b.entries hnd) (of_decide_eq_true ht)

def blackPay (u : Row) : Payments := u.C.map (fun p => (p, W * u.j * (2 * log p)))
def whitePay (b : Pack) : Payments :=
  b.entries.map (fun z => (z.1, log b.r * z.2))

def charges (rs : List Row) (bs : List Pack) : Payments :=
  rs.flatMap blackPay ++ bs.flatMap whitePay

private theorem amount_append (xs ys : Payments) (p : Nat) :
    amount (xs ++ ys) p = amount xs p + amount ys p := by
  simp [amount, total]

private theorem amount_flat {α} (xs : List α) (f : α → Payments) (p : Nat) :
    amount (xs.flatMap f) p = total xs (fun x => amount (f x) p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, amount_append, ih, total_cons]

private theorem coprime_once {xs : List Nat} (hp : xs.Pairwise Nat.Coprime)
    {p : Nat} (hne : p ≠ 1) (f : Nat → Nat) :
    amount (xs.map (fun x => (x,f x))) p = if p ∈ xs then f p else 0 := by
  induction xs with
  | nil => simp [amount]
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hp
    change (if a = p then f a else 0) + amount (xs.map (fun x => (x,f x))) p = _
    rw [ih ht]
    by_cases he : a = p
    · subst a
      have hnp : p ∉ xs := fun hmem => hne ((Nat.coprime_self p).mp (ha p hmem))
      simp [hnp]
    · simp [he, Ne.symm he]

private theorem white_amount (b : Pack) (p : Nat) :
    amount (whitePay b) p = log b.r * b.layer.share p := by
  unfold amount whitePay Pack.layer
  simp only [total, List.map_map, Function.comp_def]
  rw [← show total b.entries (fun z => log b.r * (if z.1 = p then z.2 else 0)) =
          log b.r * (b.entries.map (fun z => if z.1 = p then z.2 else 0)).sum from
        total_mul b.entries (log b.r) _]
  unfold total
  congr 2
  funext z
  split <;> simp

theorem amount_eq {rs : List Row} (hc : ∀ u ∈ rs, Checked u)
    (bs : List Pack) {p : Nat} (hp : p ≠ 1) :
    amount (charges rs bs) p = allocated rs (bs.map Pack.layer) log p := by
  rw [charges, amount_append, amount_flat, amount_flat, allocated]
  congr 1
  · unfold total
    congr 1
    apply List.map_congr_left
    intro u hu
    rw [blackPay, coprime_once (hc u hu).coprime hp]
    unfold blackPiece
    split <;> simp
  · unfold total
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro b _
    exact white_amount b p

def post (a : Array Nat) (z : Nat × Nat) := a.modify z.1 (· + z.2)
def read (a : Array Nat) (p : Nat) := a[p]?.getD 0
def balances (rs : List Row) (bs : List Pack) : Array Nat :=
  (charges rs bs).foldl post (Array.replicate 740001 0)

private theorem read_post (a : Array Nat) (z : Nat × Nat) (p : Nat) :
    read (post a z) p ≤ read a p + if z.1 = p then z.2 else 0 := by
  unfold read post
  rw [Array.getElem?_modify]
  split <;> cases a[p]? <;> simp

private theorem read_le (xs : Payments) (a : Array Nat) (p : Nat) :
    read (xs.foldl post a) p ≤ read a p + amount xs p := by
  induction xs generalizing a with
  | nil => simp [amount]
  | cons z xs ih =>
    rw [List.foldl_cons]
    apply Nat.le_trans (ih (post a z))
    have ht := read_post a z p
    rw [show amount (z :: xs) p = (if z.1 = p then z.2 else 0) + amount xs p by
      simp [amount]]
    omega

theorem balances_le {rs : List Row} (hc : ∀ u ∈ rs, Checked u)
    (bs : List Pack) {p : Nat} (hp : p ≠ 1) :
    read (balances rs bs) p ≤ allocated rs (bs.map Pack.layer) log p := by
  have h0 : read (Array.replicate 740001 0) p = 0 := by
    unfold read
    rw [Array.getElem?_replicate]
    split <;> rfl
  have ht := read_le (charges rs bs) (Array.replicate 740001 0) p
  rw [h0, Nat.zero_add, amount_eq hc bs hp] at ht
  exact ht

end Giuga.Funding
