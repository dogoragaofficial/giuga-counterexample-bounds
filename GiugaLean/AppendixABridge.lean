import AppendixABridgeArithmetic
import AppendixAPrefix

/-!
Appendix A for a composite solution. Each endpoint uses only its own
enlarged allocation inequality, with the omission count taken against
the original reference list. The largest factor is the maximum of the
actual nonempty finset of prime divisors.
-/

namespace Giuga.AppendixA
open Giuga.Reference Giuga.Second

set_option exponentiation.threshold 150000
set_option maxHeartbeats 2000000

/-- Split both lists using the same common part. Only the omissions need
to be reversed. All primes above 10^8 are additions. -/
private theorem partition_factors {G S : List ℕ}
    (hg : G.Nodup) (hs : S.Nodup) (hb : ∀ q ∈ G, q ≤ 100000000)
    (hg5 : 5 ∈ G) (hs5 : 5 ∈ S) :
    ∃ C M R : List ℕ, (C ++ R).Perm S ∧ (C ++ M).Perm G ∧
      M.Sublist G.reverse ∧ 5 ∈ C ∧
      M.length = (G.filter (fun q => decide (q ∉ S))).length ∧
      Count.largeCount R = Count.largeCount S := by
  let C := G.filter (fun q => decide (q ∈ S))
  let X := G.filter (fun q => decide (q ∉ S))
  let R := S.filter (fun q => !decide (q ∈ G))
  have hi : C.Perm (S.filter (fun q => decide (q ∈ G))) := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup hg)
      (List.filter_sublist.nodup hs)).mpr
    intro q
    simp [and_comm]
  have hr : (C ++ R).Perm S :=
    (hi.append_right R).trans (List.filter_append_perm (fun q => decide (q ∈ G)) S)
  have hx : (C ++ X).Perm G := by
    simpa [C, X] using List.filter_append_perm (fun q => decide (q ∈ S)) G
  have hm := (List.Perm.append_left C (List.reverse_perm X)).trans hx
  refine ⟨C, X.reverse, R, hr, hm, List.filter_sublist.reverse,
    List.mem_filter.mpr ⟨hg5, decide_eq_true hs5⟩, List.length_reverse, ?_⟩
  have empty : C.filter (fun q => decide (100000000 < q)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq h
    exact Nat.not_lt_of_ge (hb q (List.mem_filter.mp hq).1) (of_decide_eq_true h)
  have count := (hr.filter (fun q => decide (100000000 < q))).length_eq
  rw [List.filter_append, empty, List.nil_append] at count
  exact count

private theorem five_mem : 5 ∈ primes := by decide +kernel

/-- Construct the two products, the predecessor lcm and its quotient.
All counts in the hypotheses are computed on the original lists. -/
theorem candidate_inputs (p : Parameters) {n : ℕ} (h : IsGiugaCounterexample n)
    (hk : n.primeFactors.card ≤ 8273) (hk' : n.primeFactors.card ≤ 8135 + p.h)
    (hb : cost baseCosts
      (primes.filter (fun q => decide (q ∉ n.primeFactors.toList))).length
      (Count.largeCount n.primeFactors.toList) < base p)
    (he : cost p.costs
      (primes.filter (fun q => decide (q ∉ n.primeFactors.toList))).length
      (Count.largeCount n.primeFactors.toList) < p.reserve) :
    ∃ H l D M R, Inputs p n (n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1))
      H l D M R := by
  obtain ⟨core, sum, _, _⟩ := initial h hk
  have loc := (primeInputs h).1
  obtain ⟨C, M, R, hr, hm, sub, h5, len, large⟩ :=
    partition_factors distinct loc.nodup
      (fun q hq => Nat.le_trans (bounds q hq).2 (by decide)) five_mem core.1
  have hn : C.prod * R.prod = n := by
    rw [← List.prod_append, perm_prod hr, loc.product]
  have hg : C.prod * M.prod = g := by
    rw [← List.prod_append, perm_prod hm, product_eq]
  have hs : total (C ++ R) = n + 1 := by
    rw [perm_total hr, total, loc.product]
    have eq := List.sum_toFinset (fun q => n / q) loc.nodup
    rw [Finset.toList_toFinset] at eq
    exact eq.symm.trans sum
  have ht : total (C ++ M) = g + delta := by
    rw [perm_total hm, total, product_eq]
    exact cofactor_eq
  let l := extend 1 C
  have hfull : extend l M = lam := (extend_partition hm).trans lam_eq
  have hdiv : l ∣ lam := ((extend_dvd_iff l M lam).mp (dvd_of_eq hfull)).1
  have hpred : l ∣ n - 1 :=
    (extend_dvd_iff 1 C _).mpr ⟨Nat.one_dvd _, fun q hq =>
      loc.predecessor q (hr.mem_iff.mp (List.mem_append_left R hq))⟩
  have even : 2 ∣ l :=
    Nat.dvd_trans (by decide : 2 ∣ 5 - 1)
      (((extend_dvd_iff 1 C l).mp (Nat.dvd_refl l)).2 5 h5)
  obtain ⟨D, hD⟩ := hdiv
  refine ⟨C.prod, l, D, M, R, hn, hg, sub, even, hfull, hD.symm,
    common_congruence hn hg hs ht (Nat.le_trans (by decide) h.1) hpred
      ⟨D, hD⟩ crt.2.2.1 crt.2.2.2, ?_, ?_, ?_, ?_⟩
  · have hslen := hr.length_eq
    have hglen := hm.length_eq
    rw [List.length_append, Finset.length_toList] at hslen
    rw [List.length_append, primes_length] at hglen
    apply Nat.le_of_add_le_add_left (a := C.length)
    rw [hslen, ← Nat.add_assoc, hglen]
    exact hk'
  · intro q hq
    exact Finset.le_max' _ q (Finset.mem_toList.mp (hr.mem_iff.mp (List.mem_append_right C hq)))
  · rwa [len, large]
  · rwa [len, large]

/-- At exactly 8,146 factors, the only additional input is (24) at 334,000. -/
theorem bridge8146 {n : ℕ} (h : IsGiugaCounterexample n)
    (hk : n.primeFactors.card = 8146)
    (he : cost case8146.costs
      (primes.filter (fun q => decide (q ∉ n.primeFactors.toList))).length
      (Count.largeCount n.primeFactors.toList) < case8146.reserve) :
    10 ^ 86566 < n ∧ 10 ^ 4762 < n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1) := by
  have hk' : n.primeFactors.card ≤ 8273 := by rw [hk]; decide
  obtain ⟨_, _, _, _, _, data⟩ := candidate_inputs case8146 h hk'
    (by rw [hk]; decide) ((original_budget h hk').2 hk) he
  exact products8146 data

/-- Up to 8,273 factors, the initial reduction supplies the 8,266 ceiling.
The only additional input is (24) at 368,000. -/
theorem bridge8273 {n : ℕ} (h : IsGiugaCounterexample n)
    (hk : n.primeFactors.card ≤ 8273)
    (he : cost case8266.costs
      (primes.filter (fun q => decide (q ∉ n.primeFactors.toList))).length
      (Count.largeCount n.primeFactors.toList) < case8266.reserve) :
    10 ^ 66501 < n ∧ 10 ^ 332 < n.primeFactors.max' (Nat.nonempty_primeFactors.mpr h.1) := by
  obtain ⟨_, _, _, _, _, data⟩ := candidate_inputs case8266 h hk
    (initial h hk).2.2.1 (original_budget h hk).1 he
  exact products8266 data

#print axioms candidate_inputs
#print axioms bridge8146
#print axioms bridge8273
end Giuga.AppendixA
