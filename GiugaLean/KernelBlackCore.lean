import Systems

/-!
Product and reciprocal numerator for the 20-bit system lists.

The evaluator splits the packed integer before decoding the short leaves.
Merging two sublists needs only three multiplications and one addition.
A positive product certifies positivity of every entry. A single gcd with
the unreduced reciprocal numerator certifies pairwise coprimality.
-/
namespace Giuga.Systems.Kernel.Black
open Giuga.Mixed

private theorem entry_dvd {p : Nat} {xs : List Nat} (h : p ∈ xs) : p ∣ xs.prod := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp h
  rw [List.prod_append, List.prod_cons]
  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)

private theorem scale (xs : List Nat) (m g : Nat) (h : xs.prod ∣ g) :
    delta xs (m*g) = m * delta xs g := by
  induction xs with
  | nil => simp [delta]
  | cons p xs ih =>
    have hp : p ∣ g := Nat.dvd_trans (Nat.dvd_mul_right p xs.prod) h
    have ht : xs.prod ∣ g := Nat.dvd_trans (Nat.dvd_mul_left xs.prod p) h
    change m*g / p + delta xs (m*g) = m * (g / p + delta xs g)
    rw [Nat.mul_div_assoc m hp, ih ht, Nat.mul_add]

private theorem delta_cons (p : Nat) (xs : List Nat) (hp : 0 < p) :
    delta (p :: xs) (p * xs.prod) = xs.prod + p * delta xs xs.prod := by
  change p * xs.prod / p + delta xs (p * xs.prod) = _
  rw [Nat.mul_div_cancel_left _ hp, scale xs p xs.prod (Nat.dvd_refl _)]

private theorem delta_append (xs ys : List Nat) :
    delta (xs ++ ys) (xs.prod * ys.prod) =
      ys.prod * delta xs xs.prod + xs.prod * delta ys ys.prod := by
  have split : ∀ g, delta (xs ++ ys) g = delta xs g + delta ys g :=
    fun g => by simp only [delta, List.map_append, List.sum_append]
  rw [split, scale ys xs.prod ys.prod (Nat.dvd_refl _),
    Nat.mul_comm xs.prod ys.prod, scale xs ys.prod xs.prod (Nat.dvd_refl _)]

/-- If the sum is in lowest terms, each head is coprime to the entire
tail product and the tail's own sum is still in lowest terms. -/
private theorem pairwise (xs : List Nat) (hp : 0 < xs.prod)
    (hc : Nat.Coprime xs.prod (delta xs xs.prod)) : xs.Pairwise Nat.Coprime := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    rw [List.prod_cons] at hp hc
    rw [delta_cons p xs (Nat.pos_of_mul_pos_right hp),
      Nat.coprime_mul_iff_left] at hc
    obtain ⟨hl,hr⟩ := hc
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_left_right,
      ← Nat.coprime_iff_gcd_eq_one] at hl
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_self_add_right,
      ← Nat.coprime_iff_gcd_eq_one, Nat.coprime_mul_iff_right] at hr
    exact List.pairwise_cons.mpr
      ⟨fun _ hq => Nat.Coprime.coprime_dvd_right (entry_dvd hq) hl,
       ih (Nat.pos_of_mul_pos_left hp) hr.2⟩

private def low (a z : Nat) := z &&& ((1 <<< (20*a)) - 1)

private theorem unpack_split (a b z : Nat) :
    unpack (a+b) z = unpack a (low a z) ++ unpack b (z >>> (20*a)) := by
  simp only [low, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]
  induction a generalizing z with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    have e : 20 * a.succ = 20 + 20*a := by omega
    have h : (z % (2^20 * 2^(20*a))) >>> 20 = (z >>> 20) % 2^(20*a) := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.mod_mul_right_div_self]
    have m : z % (2^20 * 2^(20*a)) % 1048576 = z % 1048576 :=
      Nat.mod_mul_right_mod z (2^20) (2^(20*a))
    rw [Nat.succ_add, e, Nat.pow_add, Nat.shiftRight_add]
    simp only [unpack, List.cons_append, h, m, ih (z >>> 20)]

private def Correct (xs : List Nat) (s : Nat × Nat) : Prop :=
  xs.prod = s.1 ∧ (0 < xs.prod → delta xs xs.prod = s.2)

private def leaf : Nat → Nat → Nat × Nat
  | 0, _ => (1, 0)
  | n+1, z =>
    let p := z % 1048576
    let s := leaf n (z >>> 20)
    (p * s.1, s.1 + p * s.2)

private theorem leaf_correct (n z : Nat) : Correct (unpack n z) (leaf n z) := by
  induction n generalizing z with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (z >>> 20)
    simp only [Correct, unpack, leaf, List.prod_cons]
    refine ⟨congrArg (fun t => z % 1048576 * t) h₁, fun hp => ?_⟩
    rw [delta_cons _ _ (Nat.pos_of_mul_pos_right hp),
      h₂ (Nat.pos_of_mul_pos_left hp), h₁]

private def merge (a b : Nat × Nat) : Nat × Nat :=
  (a.1 * b.1, b.1 * a.2 + a.1 * b.2)

private theorem merge_correct {xs ys : List Nat} {a b : Nat × Nat}
    (hx : Correct xs a) (hy : Correct ys b) : Correct (xs ++ ys) (merge a b) := by
  simp only [Correct, List.prod_append, merge]
  refine ⟨by rw [hx.1, hy.1], fun hp => ?_⟩
  rw [delta_append, hx.2 (Nat.pos_of_mul_pos_right hp),
    hy.2 (Nat.pos_of_mul_pos_left hp), hx.1, hy.1]

private def tree : Nat → Nat → Nat → Nat × Nat
  | 0, n, z => leaf n z
  | k+1, n, z =>
    let a := n / 2
    merge (tree k a (low a z)) (tree k (n-a) (z >>> (20*a)))

private theorem tree_correct (k n z : Nat) : Correct (unpack n z) (tree k n z) := by
  induction k generalizing n z with
  | zero => exact leaf_correct n z
  | succ k ih =>
    have e := unpack_split (n/2) (n-n/2) z
    rw [Nat.add_sub_of_le (Nat.div_le_self n 2)] at e
    rw [e, tree]
    exact merge_correct (ih _ _) (ih _ _)

/-- Check the original packed row against two candidate integers. -/
def check (n z g d : Nat) : Bool :=
  let s := tree 8 n z
  (s.1 == g) && (s.2 == d) && (0 < g) && (g.gcd d == 1)

theorem sound {n z g d : Nat} (h : check n z g d = true) :
    (unpack n z).prod = g ∧ delta (unpack n z) g = d ∧
    (∀ p ∈ unpack n z, 0 < p) ∧ (unpack n z).Pairwise Nat.Coprime := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, hd⟩, hp⟩, hc⟩ := h
  obtain ⟨pg, pd⟩ := tree_correct 8 n z
  have e := pg.trans hg
  have pos : 0 < (unpack n z).prod := e.symm ▸ hp
  have ed := (pd pos).trans hd
  refine ⟨e, e ▸ ed, List.prod_pos_iff_forall_pos_nat.mp pos, pairwise _ pos ?_⟩
  rw [ed, e]
  exact hc

end Giuga.Systems.Kernel.Black
