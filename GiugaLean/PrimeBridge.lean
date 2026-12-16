import Graph
import Average
import NoRoots
import Tables

/-!
Derive both sorts of local congruences from the candidate and then combine
the finite graph, mixed-system and two polynomial checks.
-/
namespace Giuga.PrimeBridge
open Giuga.Product Giuga.Heights

theorem localConditions {n : Nat} {ps : List Nat} (h : Giuga.Local.Factors n ps) :
    Average.LocalConditions ps n := by
  refine ⟨h.pos, ?_, ?_⟩
  · intro p hp
    obtain ⟨_, hd⟩ := h.divisors p hp
    have hu := Nat.mod_add_div (n / p) p
    rw [h.cofactor p hp] at hu
    have he : n = p + p ^ 2 * (n / p / p) := by
      calc
        n = p * (n / p) := (Nat.mul_div_cancel' hd).symm
        _ = p * (1 + p * (n / p / p)) := congrArg (p * ·) hu.symm
        _ = _ := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_two, Nat.mul_assoc]
    exact (congrArg (fun x => x % (p^2)) he).trans (Nat.add_mul_mod_self_left _ _ _)
  · intro p hp
    obtain ⟨k,hk⟩ := h.predecessor p hp
    have hn := h.pos
    have he : n = 1 + (p-1)*k := by omega
    exact (congrArg (fun x => x % (p-1)) he).trans (Nat.add_mul_mod_self_left _ _ _)

structure RuleChecks : Prop where
  test0 : ∀ w ∈ ws0, w.test F0 D
  pair0 : ws0.Pairwise (fun a b => Nat.Coprime a.r b.r)
  test1 : ∀ w ∈ ws1, w.test F1 D
  pair1 : ws1.Pairwise (fun a b => Nat.Coprime a.r b.r)

structure Data (d : Design) (w : Weights) : Prop where
  graph : Graph.Checked d w
  funding : ∃ rows as lg, Average.Tables d w rows as lg
  credit0 : ∀ p ∈ w.pool, w.g₀ p ≤ Polynomial.credit ws0 p
  credit1 : ∀ p ∈ w.pool, w.g₁ p ≤ Polynomial.credit ws1 p

private theorem cmp {xs : List Nat} {f g : Nat → Nat} (h : ∀ p ∈ xs, f p ≤ g p) :
    total xs f ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [total_cons, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

theorem certify {ps : List Nat} {n : Nat} (h : Giuga.Local.Factors n ps)
    (hc : Interval.Core ps) (r : RuleChecks) {d : Design} {w : Weights}
    (dt : Data d w)
    (br : (n ≤ 10^65319 ∧ d.degree = 0) ∨ (10^65319 ≤ n ∧ d.degree = 10)) :
    Certificate d (low ps) n w := by
  have sub : ∀ p ∈ low ps, p ∈ ps := fun _ hp => (List.mem_filter.mp hp).1
  have cover : ∀ p ∈ low ps, p ∈ w.pool := fun p hp =>
    dt.graph.cover h hc p (sub p hp) (of_decide_eq_true (List.mem_filter.mp hp).2)
  have hcgs := localConditions h
  have nd : (low ps).Nodup := h.nodup.sublist List.filter_sublist
  have lc : Polynomial.Local (low ps) n :=
    ⟨nd, fun p hp q hq => h.compat p (sub p hp) q (sub q hq),
     fun p hp => hcgs.square p (sub p hp), fun p hp => hcgs.pred p (sub p hp)⟩
  obtain ⟨rows,as,lg,ha⟩ := dt.funding
  refine ⟨cover, dt.graph.edges, dt.graph.upper, dt.graph.vertex, dt.graph.budget,
    Average.aggregate ha hcgs nd sub cover, ?_, ?_⟩
  · have hb : (n ≤ 10^65319 ∧ d.degree = 0) ∨
        (10^65319 ≤ n ∧ F0.length ≤ d.degree + 1) := by
      rw [length0]
      exact br.imp_right fun hb => ⟨hb.1, by rw [hb.2]; decide⟩
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (cmp (xs := low ps) (fun p hp => dt.credit0 p (cover p hp))))
      (Polynomial.polynomial lc r.test0 r.pair0 (by decide : 0 < 2000081)
          noRoot0 lower mass0 hb)
  · have hb : (n ≤ 10^65319 ∧ d.degree = 0) ∨
        (10^65319 ≤ n ∧ F1.length ≤ d.degree + 1) := by
      rw [length1]
      exact br.imp_right fun hb => ⟨hb.1, by rw [hb.2]; decide⟩
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (cmp (xs := low ps) (fun p hp => dt.credit1 p (cover p hp))))
      (Polynomial.polynomial lc r.test1 r.pair1 (by decide : 0 < 2000029)
          noRoot1 lower mass1 hb)

theorem core_product {ps : List Nat} {n : Nat} (h : Giuga.Local.Factors n ps)
    (hc : Interval.Core ps) (r : RuleChecks) {ws wh : Weights}
    (s : Data small ws) (b : Data high wh) : 10^41 < (Interval.tail ps).prod :=
  product h.reciprocal
    ⟨h.product.symm,h.nodup,fun p hp => (h.divisors p hp).1,h.compat,
      fun hle => ⟨ws,certify h hc r s (.inl ⟨hle, rfl⟩)⟩,
      fun hge => ⟨wh,certify h hc r b (.inr ⟨hge, rfl⟩)⟩⟩

end Giuga.PrimeBridge
