import Average
import CheckEuclid

/-!
Each positive entry must be coprime to the product of the other entries
after it. This linear scan avoids an explicit list of all pairs.
The Euclidean checker treats the terminal pair (1,0) as absorbing.
-/
namespace Giuga.Systems
open Giuga.Average

def scan : List Nat → Nat × Bool
  | [] => (1,true)
  | p :: ps =>
    let s := scan ps
    (p*s.1, s.2 && decide (0 < p) && decide (p.gcd s.1 = 1))

theorem scan_prod (xs : List Nat) : (scan xs).1 = xs.prod := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [scan, List.prod_cons, ih]

theorem scan_ok {xs : List Nat} (h : (scan xs).2 = true) :
    xs.Pairwise Nat.Coprime ∧ (∀ p ∈ xs, 0 < p) := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, scan_prod] at h
    obtain ⟨⟨hs,hp⟩,hg⟩ := h
    obtain ⟨hpair,hpos⟩ := ih hs
    refine ⟨List.pairwise_cons.mpr ⟨?_,hpair⟩, List.forall_mem_cons.mpr ⟨hp,hpos⟩⟩
    have hc : Nat.Coprime p ps.prod := hg
    clear hpair hpos ih hs hg
    induction ps with
    | nil => simp
    | cons q qs ih =>
      rw [List.prod_cons, Nat.coprime_mul_iff_right] at hc
      exact List.forall_mem_cons.mpr ⟨hc.1, ih hc.2⟩

def test (u : Row) : Bool :=
  let pair := scan u.C
  let g := pair.1
  let N := g * u.ell
  pair.2 &&
    decide (g.gcd u.ell = 1) &&
    decide (0 < u.ell) &&
    decide ((u.c * Mixed.delta u.C g) % g = 1 % g) &&
    decide ((u.c * g) % u.ell = 1 % u.ell) &&
    decide (g * N < 2 ^ u.bits) &&
    decide (u.c ≤ N) &&
    decide (Euclid.run 47438781 18 (N, u.c) = (1,0))

theorem test_sound (u : Row) (h : test u = true) : Checked u := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq, scan_prod] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hok, hsep⟩, hp⟩, h1⟩, h2⟩, hsize⟩, hle⟩, hcf⟩ := h
  obtain ⟨hcop,hpos⟩ := scan_ok hok
  exact ⟨hcop,hpos,hsep,hp,h1,h2,hsize,Euclid.distance
    (Euclid.of_check hle hcf) hle (by decide)⟩

theorem checked {rs : List Row} (h : rs.all test = true) :
    ∀ u ∈ rs, Checked u := fun u hu => test_sound u (List.all_eq_true.mp h u hu)
end Giuga.Systems
