import Product
import Mixed

/-!
Derivation of the mixed-system bound (5) for any weighted family satisfying
the stated arithmetic tests. Each credit corresponds to a scaled lower bound
for a logarithm. Integer powers and divisibility replace real logarithms.
-/
namespace Giuga.Average
open Giuga.Product Giuga.Mixed

def L : Nat := 65536
def W : Nat := 10000

structure Row where
  C : List Nat
  ell : Nat
  c : Nat
  j : Nat
  bits : Nat

def Row.E (u : Row) (S : List Nat) := retained u.C S u.ell
def Row.black (u : Row) (S : List Nat) := u.C.filter (fun p => p ∈ S)
def Row.M (u : Row) := u.C.prod * (u.C.prod * u.ell)
def Row.N (u : Row) := u.C.prod * u.ell

/-- Finite obligations for one system. The last condition is the
continued-fraction distance estimate for its own modulus. -/
structure Checked (u : Row) : Prop where
  coprime : u.C.Pairwise Nat.Coprime
  pos : ∀ p ∈ u.C, 0 < p
  separate : Nat.Coprime u.C.prod u.ell
  ellPos : 0 < u.ell
  first : (u.c * delta u.C u.C.prod) % u.C.prod = 1 % u.C.prod
  second : (u.c * u.C.prod) % u.ell = 1 % u.ell
  size : u.M < 2 ^ u.bits
  distance : ∀ (z : Nat) (k : Int), 0 < z → z < u.N →
    u.N < 2 ^ 32 * z * (k * (u.N : Int) - (z : Int) * (u.c : Int)).natAbs

structure LocalConditions (S : List Nat) (n : Nat) : Prop where
  pos : 0 < n
  square : ∀ p ∈ S, n % (p ^ 2) = p % (p ^ 2)
  pred : ∀ p ∈ S, n % (p - 1) = 1 % (p - 1)

theorem row_upper {u : Row} {S : List Nat} {n : Nat}
    (hu : Checked u) (h : LocalConditions S n) :
    u.E S ^ 2 ≤ 2 ^ (u.bits + 32) * n := by
  have he : u.E S ^ 2 < 2 ^ 32 * u.M * n :=
    mixedFromLocal hu.coprime hu.pos hu.separate hu.ellPos h.pos h.square h.pred
      hu.first hu.second hu.distance
  rw [Nat.add_comm u.bits, Nat.pow_add]
  exact Nat.le_trans (Nat.le_of_lt he)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_of_lt hu.size)))

/-- The shares in a layer are indexed by triggering primes, rather than systems. -/
structure Layer where
  r : Nat
  k : Nat
  share : Nat → Nat

def Layer.m (a : Layer) := a.r ^ a.k
def Layer.onRow (a : Layer) (u : Row) : Nat := if a.m ∣ u.ell then u.j else 0
def Layer.order (a b : Layer) : Prop :=
  (a.r = b.r ∧ b.k < a.k) ∨ Nat.Coprime a.r b.r
def Layer.active (u : Row) (S : List Nat) (a : Layer) : Bool :=
  decide (a.m ∣ Nat.gcd u.ell (predLcm S))

private theorem predecessor {S : List Nat} {p : Nat} (hp : p ∈ S) :
    p-1 ∣ predLcm S := by
  induction S with
  | nil => simp at hp
  | cons q qs ih =>
    change p-1 ∣ Nat.lcm (q-1) (predLcm qs)
    rcases List.mem_cons.mp hp with he | ht
    · subst q; exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih ht) (Nat.dvd_lcm_right _ _)

/-- Within one base, the layers have distinct positive indices in
descending order. Across bases they are coprime. A level k contributes
one factor r, even when several selected primes trigger this level. -/
theorem layers_dvd {xs : List Layer} {m : Nat}
    (hord : xs.Pairwise Layer.order)
    (hk : ∀ a ∈ xs, 0 < a.k)
    (hd : ∀ a ∈ xs, a.m ∣ m) : (xs.map Layer.r).prod ∣ m := by
  induction xs generalizing m with
  | nil => exact Nat.one_dvd _
  | cons a xs ih =>
    obtain ⟨hrel, hor⟩ := List.pairwise_cons.mp hord
    have ha := hd a (by simp)
    have hdiv : a.r ∣ m := Nat.dvd_trans
      (by simpa [Layer.m] using Nat.pow_dvd_pow a.r (show 1 ≤ a.k from hk a (by simp))) ha
    rw [List.map_cons, List.prod_cons, ← Nat.dvd_div_iff_mul_dvd hdiv]
    apply ih hor (fun b hb => hk b (List.mem_cons_of_mem _ hb))
    intro b hb
    rcases hrel b hb with ⟨he,hlt⟩ | hc
    · rw [Nat.dvd_div_iff_mul_dvd hdiv]
      unfold Layer.m at *
      rw [← he, Nat.mul_comm, ← Nat.pow_succ]
      exact Nat.dvd_trans (Nat.pow_dvd_pow _ hlt) ha
    · apply (hc.symm.pow_left b.k).dvd_of_dvd_mul_left
      rw [Nat.mul_div_cancel' hdiv]
      exact hd b (List.mem_cons_of_mem _ hb)

private theorem log_lower {xs : List Nat} {lg : Nat → Nat} {d : Nat}
    (h : ∀ p ∈ xs, 2 ^ lg p ≤ p ^ d) : 2 ^ total xs lg ≤ xs.prod ^ d := by
  induction xs with
  | nil => simp
  | cons p ps ih =>
    rw [total_cons, Nat.pow_add, List.prod_cons, Nat.mul_pow]
    exact Nat.mul_le_mul (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

def whiteValue (as : List Layer) (lg : Nat → Nat) (S : List Nat) (u : Row) :=
  total ((as.filter (Layer.active u S)).map Layer.r) lg

def value (as : List Layer) (lg : Nat → Nat) (S : List Nat) (u : Row) :=
  2 * total (u.black S) lg + whiteValue as lg S u

/-- The function lg need only underestimate scaled logarithms. -/
theorem row_lower {as : List Layer} {S : List Nat} {u : Row} {lg : Nat → Nat}
    (hu : Checked u) (hord : as.Pairwise Layer.order) (hk : ∀ a ∈ as, 0 < a.k)
    (hwhite : ∀ a ∈ as, 2 ^ lg a.r ≤ a.r ^ L)
    (hblack : ∀ p ∈ u.C, 2 ^ lg p ≤ p ^ L) :
    2 ^ value as lg S u ≤ (u.E S) ^ L := by
  have hb : 2 ^ total (u.black S) lg ≤ (u.black S).prod ^ L :=
    log_lower fun p hp => hblack p (List.mem_filter.mp hp).1
  have hw : 2 ^ whiteValue as lg S u ≤ ((as.filter (Layer.active u S)).map Layer.r).prod ^ L := by
    apply log_lower
    intro p hp
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp
    exact hwhite a (List.mem_filter.mp ha).1
  have hd : ((as.filter (Layer.active u S)).map Layer.r).prod ∣ Nat.gcd u.ell (predLcm S) :=
    layers_dvd (hord.filter _) (fun a ha => hk a (List.mem_filter.mp ha).1)
      (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2)
  have he := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hu.ellPos) hd
  change 2 ^ (2 * total (u.black S) lg + whiteValue as lg S u) ≤
    ((u.black S).prod ^ 2 * Nat.gcd u.ell (predLcm S)) ^ L
  rw [Nat.pow_add, Nat.mul_comm 2 (total _ _), Nat.pow_mul, Nat.mul_pow, ← Nat.pow_mul (u.black S).prod 2 L,
      Nat.mul_comm 2 L, Nat.pow_mul (u.black S).prod L 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hb 2) (Nat.le_trans hw (Nat.pow_le_pow_left he L))

private theorem total_swap {α β} (xs : List α) (ys : List β) (f : α → β → Nat) :
    total xs (fun x => total ys (f x)) = total ys (fun y => total xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    simp only [total_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => rw [total_cons, Nat.zero_add]; exact ih
  | cons a xs ih =>
    simp only [total_cons, total_add, ih]

private theorem filter_value {α} (xs : List α) (b : α → Bool) (f : α → Nat) :
    total (xs.filter b) f = total xs (fun x => if b x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : b a <;> simp [h,ih]

def blackPiece (u : Row) (lg : Nat → Nat) (p : Nat) :=
  if p ∈ u.C then lg p else 0
def whitePiece (S : List Nat) (u : Row) (lg : Nat → Nat) (a : Layer) :=
  if Layer.active u S a then lg a.r else 0

def allocated (rows : List Row) (as : List Layer) (lg : Nat → Nat) (p : Nat) : Nat :=
  total rows (fun u => W * u.j * (2 * blackPiece u lg p)) +
  total as (fun a => lg a.r * a.share p)

/-- The layer budget and divisibility conditions can be tested on a fixed
pool containing every possible small prime in the chosen prefix. -/
structure Allocation (pool : List Nat) (rows : List Row) (as : List Layer) : Prop where
  trigger : ∀ a ∈ as, ∀ p ∈ pool, 0 < a.share p → a.m ∣ p-1
  capacity : ∀ a ∈ as, total pool a.share ≤ W * total rows a.onRow

private theorem black_piece {xs S : List Nat} (hnd : xs.Nodup)
    (hsub : ∀ p ∈ xs, p ∈ S) (u : Row) (lg : Nat → Nat) :
    total xs (blackPiece u lg) ≤ total (u.black S) lg := by
  have he : total xs (blackPiece u lg) = total (xs.filter (fun p => p ∈ u.C)) lg := by
    rw [filter_value]
    unfold blackPiece
    simp
  rw [he]
  apply total_subset _ (List.Pairwise.filter _ hnd)
  intro p hp
  obtain ⟨hx, hc⟩ := List.mem_filter.mp hp
  exact List.mem_filter.mpr ⟨of_decide_eq_true hc, decide_eq_true (hsub p hx)⟩

private theorem white_piece {xs S pool : List Nat} {rows : List Row} {as : List Layer}
    {a : Layer} (ha : a ∈ as) (hnd : xs.Nodup)
    (hsub : ∀ p ∈ xs, p ∈ S) (hpool : ∀ p ∈ xs, p ∈ pool)
    (h : Allocation pool rows as) (lg : Nat → Nat) :
    lg a.r * total xs a.share ≤ total rows (fun u => W * u.j * whitePiece S u lg a) := by
  by_cases ht : a.m ∣ predLcm S
  · have hbudget := Nat.le_trans (total_subset a.share hnd hpool) (h.capacity a ha)
    apply Nat.le_trans (Nat.mul_le_mul_left (lg a.r) hbudget)
    rw [← total_mul, ← total_mul]
    apply total_le
    intro u _
    unfold whitePiece Layer.onRow Layer.active
    by_cases hrow : a.m ∣ u.ell
    · simp [Nat.dvd_gcd hrow ht, hrow, Nat.mul_comm]
    · simp [hrow]
  · have hn : ∀ p ∈ xs, a.share p ≤ 0 := by
      intro p hp
      apply Nat.le_of_not_lt
      intro hpos
      exact ht (Nat.dvd_trans (h.trigger a ha p (hpool p hp) hpos) (predecessor (hsub p hp)))
    have hzero := total_le (g := fun _ => 0) hn
    rw [total_zero] at hzero
    rw [Nat.eq_zero_of_le_zero hzero, Nat.mul_zero]
    exact Nat.zero_le _

/-- Only one copy of each layer is charged in a contributing system,
even if several triggering primes have been selected. -/
theorem credit_bound {xs S pool : List Nat} {rows : List Row} {as : List Layer}
    {credit lg : Nat → Nat} (hnd : xs.Nodup)
    (hsub : ∀ p ∈ xs, p ∈ S) (hpool : ∀ p ∈ xs, p ∈ pool)
    (h : Allocation pool rows as)
    (hcredit : ∀ p ∈ pool, credit p ≤ allocated rows as lg p) :
    total xs credit ≤ total rows (fun u => W * u.j * value as lg S u) := by
  apply Nat.le_trans (total_le (fun p hp => hcredit p (hpool p hp)))
  unfold allocated value
  simp only [total_add, Nat.mul_add]
  apply Nat.add_le_add
  · rw [total_swap xs rows (fun p u => W * u.j * (2 * blackPiece u lg p))]
    apply total_le
    intro u _
    rw [total_mul, total_mul]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (black_piece hnd hsub u lg))
  · rw [total_swap xs as (fun p a => lg a.r * a.share p)]
    have step := total_le (xs := as) (fun a ha => white_piece ha hnd hsub hpool h lg)
    rw [total_swap as rows (fun a u => W * u.j * whitePiece S u lg a)] at step
    simp only [total_mul]
    apply Nat.le_trans step
    apply total_le
    intro u _
    have he : whiteValue as lg S u = total as (whitePiece S u lg) := by
      unfold whiteValue
      change ((List.map lg ((as.filter (Layer.active u S)).map Layer.r)).sum) = _
      rw [List.map_map]
      exact filter_value as (Layer.active u S) (lg ∘ Layer.r)
    rw [total_mul, he]
    exact Nat.le_refl _

private theorem scaled {a E b n v l j : Nat} (hlo : 2^a ≤ E^l)
    (hhi : E^2 ≤ 2^b * n) :
    2 ^ (2 * (v*j*a)) ≤ 2 ^ (l*v*(j*b)) * n ^ (l*v*j) := by
  calc
    _ = (2^a) ^ (2*v*j) := by rw [← Nat.pow_mul]; ac_rfl
    _ ≤ (E^l) ^ (2*v*j) := Nat.pow_le_pow_left hlo _
    _ = (E^2) ^ (l*v*j) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]; ac_rfl
    _ ≤ (2^b * n) ^ (l*v*j) := Nat.pow_le_pow_left hhi _
    _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul]; ac_rfl

private theorem product_rows {rows : List Row} {f : Row → Nat} {n : Nat}
    (h : ∀ u ∈ rows,
        2 ^ (2 * (W * u.j * f u)) ≤
        2 ^ (L * W * (u.j * (u.bits + 32))) * n ^ (L * W * u.j)) :
    2 ^ (2 * total rows (fun u => W * u.j * f u)) ≤
      2 ^ (L * W * total rows (fun u => u.j * (u.bits + 32))) *
        n ^ (L * W * total rows Row.j) := by
  induction rows with
  | nil => simp
  | cons u us ih =>
    have hu := h u (by simp)
    have ht := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [total_cons, Nat.mul_add 2, Nat.mul_add (L * W), Nat.pow_add]
    apply Nat.le_trans (Nat.mul_le_mul hu ht)
    exact Nat.le_of_eq (by ac_rfl)

/-- These obligations are independent of the unknown candidate. The same
family of rows applies to all selections covered by the pool. -/
structure Tables (d : Design) (w : Weights) (rows : List Row) (as : List Layer)
    (lg : Nat → Nat) : Prop where
  valid : ∀ u ∈ rows, Checked u
  scale : total rows Row.j = 1023
  height : total rows (fun u => u.j * (u.bits + 32)) ≤ d.bits
  order : as.Pairwise Layer.order
  powers : ∀ a ∈ as, 0 < a.k
  white : ∀ a ∈ as, 2 ^ lg a.r ≤ a.r ^ L
  black : ∀ u ∈ rows, ∀ p ∈ u.C, 2 ^ lg p ≤ p ^ L
  budget : Allocation w.pool rows as
  credit : ∀ p ∈ w.pool, w.crt p ≤ allocated rows as lg p

/-- Derive the precise CRT field in Product.Certificate. No assumption
about the resulting aggregate inequality is used. -/
theorem aggregate {rows : List Row} {as : List Layer} {lg : Nat → Nat}
    {S xs : List Nat} {n : Nat} {d : Design} {w : Weights}
    (t : Tables d w rows as lg) (h : LocalConditions S n)
    (hnd : xs.Nodup) (hsub : ∀ p ∈ xs, p ∈ S) (hpool : ∀ p ∈ xs, p ∈ w.pool) :
    2 ^ (2 * total xs w.crt) ≤ 2 ^ d.k * n^D := by
  have hc := credit_bound hnd hsub hpool t.budget t.credit
  have hrows := product_rows (rows := rows) (f := value as lg S) (n := n)
    (fun u hu => scaled (row_lower (t.valid u hu) t.order t.powers t.white (t.black u hu))
       (row_upper (t.valid u hu) h))
  rw [t.scale] at hrows
  have hbits : L * W * total rows (fun u => u.j * (u.bits + 32)) ≤ d.k := by
    apply Nat.le_trans (Nat.mul_le_mul_left _ t.height)
    unfold Design.k L W
    exact Nat.le_of_eq (by ac_rfl)
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 hc))
  apply Nat.le_trans hrows
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hbits)
    (Nat.le_of_eq (congrArg (fun z => n^z) (show L*W*1023 = D by decide)))

end Giuga.Average
#print axioms Giuga.Average.aggregate
