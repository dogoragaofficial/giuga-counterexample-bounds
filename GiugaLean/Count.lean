import Std

/-!
The weight argument and four omission thresholds from §2 of the factor-count proof.
All weights are integers scaled by 10^12. This file proves the effect of a
certificate satisfying `Allocation`. It does not construct an allocation from
the sieve, establish the local number-theoretic hypotheses, or identify the
reference product in the subsequent continued-fraction argument.
-/

namespace Giuga.Count

def cofactorSum (n : Nat) (S : List Nat) : Nat := (S.map (fun p => n / p)).sum

def largeCount (S : List Nat) : Nat :=
  (S.filter (fun p => decide (100000000 < p))).length

/-- Ceiling of 10^12 (321053 / p - 1), truncated at zero. -/
def weight (p : Nat) : Nat :=
  (321053000000000000 + p - 1) / p - 1000000000000

def penalty (p : Nat) : Nat := if 100000000 < p then 996000000000 else 0

/-- The ceiling bound with the penalty for a prime above the large cutoff. -/
theorem weight_one {p : Nat} (hp : 0 < p) :
    321053000000000000 + penalty p * p ≤ (1000000000000 + weight p) * p := by
  unfold penalty
  split
  · rw [Nat.add_mul]
    omega
  · rw [Nat.zero_mul, Nat.add_zero]
    have hdiv := (Nat.div_lt_iff_lt_mul hp).mp
      (Nat.lt_succ_self ((321053000000000000 + p - 1) / p))
    rw [Nat.succ_mul] at hdiv
    have hceil : 321053000000000000 ≤ ((321053000000000000 + p - 1) / p) * p := by
      omega
    apply Nat.le_trans hceil
    apply Nat.mul_le_mul_right
    unfold weight
    omega

theorem divisor_weight {n p : Nat} (hp : 0 < p) (hd : p ∣ n) :
    321053000000000000 * (n / p) + penalty p * n ≤ (1000000000000 + weight p) * n := by
  have hw := Nat.mul_le_mul_right (n / p) (weight_one hp)
  have he : p * (n / p) = n := by rw [Nat.mul_comm, Nat.div_mul_cancel hd]
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_assoc (1000000000000 + weight p), he] at hw
  exact hw

theorem divisor_weights {n : Nat} {S : List Nat}
    (hd : ∀ p ∈ S, 0 < p ∧ p ∣ n) :
    321053000000000000 * cofactorSum n S + 996000000000 * largeCount S * n ≤
      (1000000000000 * S.length + (S.map weight).sum) * n := by
  induction S with
  | nil => simp [largeCount, cofactorSum]
  | cons p ps ih =>
    obtain ⟨⟨hp, hpn⟩, hps⟩ := List.forall_mem_cons.mp hd
    have hs := ih hps
    have h1 := divisor_weight hp hpn
    have hlarge :
        996000000000 * largeCount (p :: ps) = penalty p + 996000000000 * largeCount ps := by
      by_cases h : 100000000 < p <;> simp [largeCount, penalty, h, Nat.mul_add, Nat.add_comm]
    have hsum : cofactorSum n (p :: ps) = n / p + cofactorSum n ps := by
      simp [cofactorSum]
    rw [hsum, hlarge, List.length_cons, List.map_cons, List.sum_cons]
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one] at h1 hs ⊢
    omega

/-- Strictness comes from the +1 in the exact cofactor identity. -/
theorem strict_budget {n v : Nat} {S : List Nat}
    (hd : ∀ p ∈ S, 0 < p ∧ p ∣ n)
    (hid : cofactorSum n S = v * n + 1) :
    321053000000000000 * v + 996000000000 * largeCount S <
      1000000000000 * S.length + (S.map weight).sum := by
  have hs := divisor_weights hd
  rw [hid, Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc] at hs
  apply Nat.lt_of_mul_lt_mul_right (a := n)
  rw [Nat.add_mul]
  omega

/-- A row has a source vertex `p` and credits assigned to other vertices.
For the critical prefix, its capacity is the reference vertex weight.
For a general edge packing, subtract incoming credits from the vertex
weight to obtain its capacity, then list the outgoing credits. -/
structure Row where
  p : Nat
  capacity : Nat
  credits : List (Nat × Nat)

def Row.spent (r : Row) : Nat := (r.credits.map Prod.snd).sum
def Row.slack (r : Row) : Nat := r.capacity - r.spent

def Row.Valid (r : Row) : Prop :=
  r.spent ≤ r.capacity ∧ ∀ e ∈ r.credits, r.p ∣ e.1 - 1

def normal (S : List Nat) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ¬ p ∣ q - 1

def selected (S : List Nat) (p amount : Nat) : Nat := if p ∈ S then amount else 0

def paid (S : List Nat) (edges : List (Nat × Nat)) : Nat :=
  (edges.map (fun e => selected S e.1 e.2)).sum

def Row.claim (S : List Nat) (r : Row) : Nat :=
  selected S r.p r.capacity + paid S r.credits

def claimed (S : List Nat) (rows : List Row) : Nat := (rows.map (Row.claim S)).sum
def capacitySum (rows : List Row) : Nat := (rows.map Row.capacity).sum

def missing (S : List Nat) (rows : List Row) : Nat :=
  (rows.filter (fun r => decide (r.p ∉ S))).length

def cost (S : List Nat) (rows : List Row) : Nat :=
  (rows.map (fun r => if r.p ∈ S then 0 else r.slack)).sum

/-- Each selected vertex is fully funded by its own capacity and incoming credits. -/
def Allocation (S : List Nat) (rows : List Row) : Prop :=
  (∀ r ∈ rows, r.Valid) ∧ (∀ p ∈ S, weight p ≤ claimed [p] rows)

private theorem selected_add {p : Nat} {ps : List Nat} (hp : p ∉ ps) (q w : Nat) :
    selected (p :: ps) q w = selected [p] q w + selected ps q w := by
  by_cases h : q = p
  · subst q
    simp [selected, hp]
  · simp [selected, h]

private theorem paid_add {p : Nat} {ps : List Nat} (hp : p ∉ ps) (es : List (Nat × Nat)) :
    paid (p :: ps) es = paid [p] es + paid ps es := by
  induction es with
  | nil => simp [paid]
  | cons e es ih =>
    simp only [paid, List.map_cons, List.sum_cons] at ih ⊢
    rw [selected_add hp, ih]
    omega

private theorem claimed_add {p : Nat} {ps : List Nat} (hp : p ∉ ps) (rows : List Row) :
    claimed (p :: ps) rows = claimed [p] rows + claimed ps rows := by
  induction rows with
  | nil => simp [claimed]
  | cons r rs ih =>
    simp only [claimed, List.map_cons, List.sum_cons, Row.claim] at ih ⊢
    rw [selected_add hp, paid_add hp, ih]
    omega

private theorem covered {S : List Nat} {rows : List Row} (nd : S.Nodup)
    (hc : ∀ p ∈ S, weight p ≤ claimed [p] rows) :
    (S.map weight).sum ≤ claimed S rows := by
  induction S with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.nodup_cons.mp nd
    obtain ⟨hw, hps⟩ := List.forall_mem_cons.mp hc
    rw [List.map_cons, List.sum_cons, claimed_add hp]
    exact Nat.add_le_add hw (ih ht hps)

private theorem paid_le (S : List Nat) (es : List (Nat × Nat)) :
    paid S es ≤ (es.map Prod.snd).sum := by
  induction es with
  | nil => simp [paid]
  | cons e es ih =>
    simp only [paid, List.map_cons, List.sum_cons] at ih ⊢
    apply Nat.add_le_add _ ih
    unfold selected
    split <;> omega

private theorem paid_zero {S : List Nat} {p : Nat} (hn : normal S) (hp : p ∈ S)
    (es : List (Nat × Nat)) (he : ∀ e ∈ es, p ∣ e.1 - 1) : paid S es = 0 := by
  induction es with
  | nil => simp [paid]
  | cons e es ih =>
    obtain ⟨hpe, hrest⟩ := List.forall_mem_cons.mp he
    have hq : e.1 ∉ S := fun h => hn p hp e.1 h hpe
    have hz := ih hrest
    simp only [paid, List.map_cons, List.sum_cons] at hz ⊢
    rw [hz]
    simp [selected, hq]

private theorem row_bound {S : List Nat} {r : Row} (hn : normal S) (hv : r.Valid) :
    Row.claim S r + (if r.p ∈ S then 0 else r.slack) ≤ r.capacity := by
  by_cases hp : r.p ∈ S
  · have hz := paid_zero hn hp r.credits hv.2
    simp [Row.claim, selected, hp, hz]
  · have hpays : paid S r.credits ≤ r.spent := paid_le _ _
    have hsp := hv.1
    simp only [Row.claim, selected, ite_eq_right hp, Row.slack]
    omega

private theorem rows_bound {S : List Nat} {rows : List Row} (hn : normal S)
    (hv : ∀ r ∈ rows, r.Valid) :
    claimed S rows + cost S rows ≤ capacitySum rows := by
  induction rows with
  | nil => simp [claimed, cost, capacitySum]
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := List.forall_mem_cons.mp hv
    have h1 := row_bound hn hr
    have h2 := ih hrs
    simp only [claimed, cost, capacitySum, List.map_cons, List.sum_cons] at h2 ⊢
    omega

/-- Inequality (3) follows from the individual edge, capacity, and coverage checks. -/
theorem allocation_bound {S : List Nat} {rows : List Row} (nd : S.Nodup)
    (hn : normal S) (ha : Allocation S rows) :
    (S.map weight).sum + cost S rows ≤ capacitySum rows :=
  Nat.le_trans (Nat.add_le_add_right (covered nd ha.2) _) (rows_bound hn ha.1)

/-- For threshold a, each omitted row costs at least a minus its own
shortfall. Summing all shortfalls gives a valid bound for every subset,
avoiding assumptions about which rows are omitted or how they are ordered. -/
def shortfall (a : Nat) (rows : List Row) : Nat :=
  (rows.map (fun r => a - r.slack)).sum

theorem shortfall_bound (S : List Nat) (rows : List Row) (a : Nat) :
    a * missing S rows ≤ cost S rows + shortfall a rows := by
  induction rows with
  | nil => simp [missing, cost, shortfall]
  | cons r rs ih =>
    by_cases h : r.p ∈ S
    · simp [missing, cost, shortfall, h] at ih ⊢
      omega
    · simp [missing, cost, shortfall, h, Nat.mul_add] at ih ⊢
      omega

/-- The four thresholds are the 225th, 190th, 150th and 70th smallest
slacks in the Python allocation. For a threshold a at rank b, the sum of
the b smallest slacks is b*a - shortfall a rows. The proof uses just the
shortfall bounds and requires no rank assumptions. -/
structure Thresholds (rows : List Row) : Prop where
  capacity : capacitySum rows ≤ 312918294888153685
  rank225 : shortfall 33511136579 rows ≤ 4091166580301
  rank190 : shortfall 26591033361 rows ≤ 2647163215292
  rank150 : shortfall 20794053029 rows ≤ 1674824699570
  rank70  : shortfall 8607879666 rows ≤ 288353282935

theorem four_costs {S : List Nat} {rows : List Row} (h : Thresholds rows) :
    (225 ≤ missing S rows → 3448839149974 ≤ cost S rows) ∧
    (190 ≤ missing S rows → 2405133123298 ≤ cost S rows) ∧
    (150 ≤ missing S rows → 1444283254780 ≤ cost S rows) ∧
    (70 ≤ missing S rows → 314198293685 ≤ cost S rows) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := shortfall_bound S rows 33511136579
    have := h.rank225
    omega
  · have := shortfall_bound S rows 26591033361
    have := h.rank190
    omega
  · have := shortfall_bound S rows 20794053029
    have := h.rank150
    omega
  · have := shortfall_bound S rows 8607879666
    have := h.rank70
    omega

/-- Input left to be supplied from the local arithmetic and the finite
allocation. The first disjunct allows a direct capacity bound. Here
`Prefix.forced` rules out noncritical prefixes separately, and
`Critical.certificate` uses the second disjunct with s omitted rows. -/
structure Input (S : List Nat) (n v s : Nat) : Prop where
  distinct : S.Nodup
  divisors : ∀ p ∈ S, 0 < p ∧ p ∣ n
  compatible : normal S
  positive : 0 < v
  identity : cofactorSum n S = v * n + 1
  residue : (v + 1) % 8 = S.length % 8
  certificate : ∃ rows, Allocation S rows ∧
    (capacitySum rows ≤ 304040100572397187 ∨ (missing S rows = s ∧ Thresholds rows))

/-- The weight bound and mod-eight relation reduce all counts below
8146 to 8138, and yield (4) with integer scale 10^12. -/
theorem critical_budget {S : List Nat} {n v s : Nat}
    (h : Input S n v s) (small : S.length < 8146) :
    S.length = 8138 ∧ v = 1 ∧ ∃ rows, missing S rows = s ∧ Thresholds rows ∧
      cost S rows + 996000000000 * largeCount S < 3295000000000 := by
  obtain ⟨rows, ha, hc⟩ := h.certificate
  have hb := strict_budget h.divisors h.identity
  have ha' := allocation_bound h.distinct h.compatible ha
  have hp := h.positive
  rcases hc with hother | ⟨hs, ht⟩
  · omega
  · have hcap := ht.capacity
    have hv : v = 1 := by omega
    have hr := h.residue
    have hk : S.length = 8138 := by omega
    exact ⟨hk, hv, rows, hs, ht, by omega⟩

theorem count_cases {S : List Nat} {n v s : Nat}
    (h : Input S n v s) (small : S.length < 8146) :
    S.length = 8138 ∧ v = 1 ∧
    ((largeCount S = 0 ∧ s < 225) ∨ (largeCount S = 1 ∧ s < 190) ∨
     (largeCount S = 2 ∧ s < 150) ∨ (largeCount S = 3 ∧ s < 70)) := by
  obtain ⟨hk, hv, rows, hs, ht, hb⟩ := critical_budget h small
  obtain ⟨h0, h1, h2, h3⟩ := four_costs (S := S) ht
  refine ⟨hk, hv, ?_⟩
  have t : largeCount S ≤ 3 := by omega
  rcases Nat.eq_zero_or_pos (largeCount S) with hzero | hpos
  · exact Or.inl ⟨hzero, by omega⟩
  by_cases hone : largeCount S = 1
  · exact Or.inr (Or.inl ⟨hone, by omega⟩)
  by_cases htwo : largeCount S = 2
  · exact Or.inr (Or.inr (Or.inl ⟨htwo, by omega⟩))
  exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

end Giuga.Count
