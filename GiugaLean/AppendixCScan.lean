import AppendixCScanTest
import AppendixCScanEval

/-!
The quotient search, including both endpoints. Write j = b + 146965 q.
For each of the 146965 residues b, test the five necessary conditions
that are periodic modulo their product, omitting the lift at this stage.
For a surviving residue, test every feasible quotient q, applying the lift
and then the center discounts. A successful early exit requires a strict
inequality, so the order of the discounts affects only evaluation time.
-/
namespace Giuga.AppendixC.Sieve
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

private theorem beats_sound {j t : Nat} {ds : Discounts}
    (h : beats j (ds.map prepareRow) t = true) :
    t < saved (fun r => accept (prepare r) j) ds := by
  induction ds generalizing t with
  | nil => simp [beats] at h
  | cons ad ds ih =>
    obtain ⟨a,d⟩ := ad
    rw [List.map_cons, prepareRow, beats] at h
    rw [saved]
    by_cases hg : accept (prepare a) j = true
    · simp only [hg, ↓reduceIte, Nat.zero_add] at h ⊢
      exact ih h
    · simp only [ite_eq_right hg] at h ⊢
      split at h
      · omega
      · have := ih h
        omega

private theorem residue_mem {j : Nat} (hp : ∀ r ∈ core, Pass j r) :
    j % 146965 ∈ residues (core.map prepare) := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt j (by decide)), List.all_eq_true.mpr ?_⟩
  intro s hs
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  have hd : r ∣ 146965 := (show ∀ x ∈ core, x ∣ 146965 by decide) r hr
  rw [weak_periodic (v := j) (prepare r) (Nat.mod_mod_of_dvd j hd)]
  exact weak_sound (hp r hr)

private theorem run_sound {j : Nat} {ds : Discounts}
    (ok : run (core.map prepare) (ds.map prepareRow) = true)
    (hj : 0 < j) (hu : j ≤ 10^9) (hp : ∀ r ∈ core, Pass j r) :
    ∃ good : ℕ → Bool, (∀ r, Pass j r → good r = true) ∧
      41995410067 < saved good ds := by
  have hq : j / 146965 ∈ List.range 6805 := List.mem_range.mpr (by omega)
  have hc : (core.map prepare).all (fun s => accept s j) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
    exact accept_sound (hp r hr)
  unfold run at ok
  have hit := List.all_eq_true.mp (List.all_eq_true.mp ok _ hq) _ (residue_mem hp)
  simp only [Nat.mod_add_div, hj, hu, and_self, ↓reduceIte, hc] at hit
  exact ⟨fun r => accept (prepare r) j, fun _ h => accept_sound h, beats_sound hit⟩

theorem solo_bound {j : ℕ} (hj : 0 < j) (hu : j ≤ 10^9) (hp : ∀ r ∈ core, Pass j r) :
    ∃ good : ℕ → Bool, (∀ r, Pass j r → good r = true) ∧
      41995410067 < saved good solo :=
  run_sound scanned hj hu hp

end Giuga.AppendixC.Sieve
#print axioms Giuga.AppendixC.Sieve.solo_bound
