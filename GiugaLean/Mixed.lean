import Std

/-!
The mixed congruence estimate in §2 of the large-prime argument.
All powers and products are exact integers. In this file `N = g * ℓ` and
the modulus `M` is written `g * N`. The hypotheses isolate what a particular
choice of congruences must certify.
-/
namespace Giuga.Mixed

private theorem residue_iff {a b k : Nat} :
    a % k = b % k ↔ (k : Int) ∣ (a : Int) - (b : Int) := by
  constructor
  · intro h
    apply Int.dvd_of_emod_eq_zero
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
    exact_mod_cast h
  · intro h
    have e := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
    exact_mod_cast e

/-- Write `g*c - n = E*j` with a signed quotient, then clear both denominators. -/
theorem clearDenominators {g N n E c d : Nat} (hM : g * N = E * d)
    (hcong : n % E = (g * c) % E) :
    ∃ j : Int, g * (j * (N : Int) - (d : Int) * (c : Int)).natAbs = d * n := by
  obtain ⟨j, hj⟩ := residue_iff.mp hcong.symm
  refine ⟨j, ?_⟩
  have h : (g : Int) * N = E * (d : Int) := by exact_mod_cast hM
  have e : (g : Int) * (j * (N : Int) - (d : Int) * (c : Int)) = -↑(d*n) := by
    push_cast at hj ⊢
    grind only
  have t := congrArg Int.natAbs e
  rw [Int.natAbs_mul, Int.natAbs_neg] at t
  exact t

/-- Integer form of (4). The large quotient case needs no approximation estimate. -/
theorem mixed {g N n E c : Nat} (hg : 0 < g) (hN : g ≤ N) (hn : 0 < n)
    (hE : E ∣ g * N) (hcong : n % E = (g * c) % E)
    (hdist : ∀ (z : Nat) (j : Int), 0 < z → z < N →
      N < 2 ^ 32 * z * (j * (N : Int) - (z : Int) * (c : Int)).natAbs) :
    E ^ 2 < 2 ^ 32 * (g * N) * n := by
  have hNp : 0 < N := Nat.lt_of_lt_of_le hg hN
  have hMp := Nat.mul_pos hg hNp
  have hEp := Nat.pos_of_dvd_of_pos hE hMp
  obtain ⟨d, hM⟩ := hE
  have hd : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hM
    omega
  have estimate : E < 2 ^ 32 * d * n := by
    by_cases hsmall : d < N
    · obtain ⟨j, hj⟩ := clearDenominators hM hcong
      have low := Nat.mul_lt_mul_of_pos_left (hdist d j hd hsmall) hg
      apply Nat.lt_of_mul_lt_mul_left (a := d)
      calc
        d * E = g * N := by rw [Nat.mul_comm d E, hM]
        _ < g * (2 ^ 32 * d * (j * (N : Int) - (d : Int) * (c : Int)).natAbs) := low
        _ = 2 ^ 32 * d * (g * (j * (N : Int) - (d : Int) * (c : Int)).natAbs) := by ac_rfl
        _ = d * (2 ^ 32 * d * n) := by rw [hj]; ac_rfl
    · have hlarge : N ≤ d := by omega
      have e : E ≤ g := by
        apply Nat.le_of_mul_le_mul_right _ hd
        rw [← hM]
        exact Nat.mul_le_mul_left g hlarge
      have gt : d < 2 ^ 32 * d := by omega
      exact Nat.lt_of_le_of_lt (by omega : E ≤ d)
        (Nat.lt_of_lt_of_le gt (Nat.le_mul_of_pos_right _ hn))
  calc
    E ^ 2 = E * E := Nat.pow_two _
    _ < E * (2 ^ 32 * d * n) := Nat.mul_lt_mul_of_pos_left estimate hEp
    _ = 2 ^ 32 * (g * N) * n := by rw [hM]; ac_rfl


/-- Numerator of the sum of reciprocals, for denominator `g`. -/
def delta (C : List Nat) (g : Nat) : Nat := (C.map (fun p => g / p)).sum

/-- Predecessor lcm of the candidate factors. -/
def predLcm (S : List Nat) : Nat := (S.map (fun p => p - 1)).foldr Nat.lcm 1

/-- Modulus retained after removing missing constraints. -/
def retained (C S : List Nat) (ℓ : Nat) : Nat :=
  (C.filter (fun p => p ∈ S)).prod ^ 2 * Nat.gcd ℓ (predLcm S)

private theorem divides_prod {C : List Nat} {p : Nat} (hp : p ∈ C) : p ∣ C.prod := by
  obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp hp
  rw [List.prod_append, List.prod_cons]
  exact Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)

private theorem filter_dvd (C : List Nat) (f : Nat → Bool) : (C.filter f).prod ∣ C.prod := by
  induction C with
  | nil => exact Nat.dvd_refl 1
  | cons p C ih =>
    rw [List.filter_cons, List.prod_cons]
    split
    · rw [List.prod_cons]
      exact Nat.mul_dvd_mul (Nat.dvd_refl p) ih
    · exact Nat.dvd_trans ih (Nat.dvd_mul_left _ _)

private theorem coprimeProd {C : List Nat} {p : Nat}
    (h : ∀ q ∈ C, Nat.Coprime p q) : Nat.Coprime p C.prod := by
  induction C with
  | nil => exact Nat.coprime_one_right p
  | cons q C ih =>
    rw [List.prod_cons]
    exact (h q (by simp)).mul_right (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))

private theorem divideOther {g p q : Nat} (hp : p ∣ g) (hq : q ∣ g)
    (h : Nat.Coprime p q) : p ∣ g / q := by
  exact h.dvd_of_dvd_mul_right (by rw [Nat.div_mul_cancel hq]; exact hp)

private theorem deltaDvd {C : List Nat} {g p : Nat} (hp : p ∣ g) (h : C.prod ∣ g)
    (hc : ∀ q ∈ C, Nat.Coprime p q) : p ∣ delta C g := by
  induction C with
  | nil => exact Nat.dvd_zero _
  | cons q C ih =>
    have hq : q ∣ g := Nat.dvd_trans (Nat.dvd_mul_right q C.prod) h
    have hC : C.prod ∣ g := Nat.dvd_trans (Nat.dvd_mul_left C.prod q) h
    exact Nat.dvd_add (divideOther hp hq (hc q (by simp)))
      (ih hC (fun r hr => hc r (List.mem_cons_of_mem _ hr)))

theorem delta_mod {C : List Nat} {p g : Nat} (hp : p ∈ C) (h : C.prod ∣ g)
    (hc : C.Pairwise Nat.Coprime) : delta C g % p = (g / p) % p := by
  induction C with
  | nil => simp at hp
  | cons q C ih =>
    have hq : q ∣ g := Nat.dvd_trans (Nat.dvd_mul_right q C.prod) h
    have hC : C.prod ∣ g := Nat.dvd_trans (Nat.dvd_mul_left C.prod q) h
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hc
    change (g / q + delta C g) % p = _
    rw [Nat.add_mod]
    rcases List.mem_cons.mp hp with heq | hp
    · subst q
      rw [Nat.mod_eq_zero_of_dvd (deltaDvd hq hC hhead), Nat.add_zero, Nat.mod_mod]
    · have hpg := Nat.dvd_trans (divides_prod hp) hC
      rw [Nat.mod_eq_zero_of_dvd (divideOther hpg hq (hhead _ hp).symm), Nat.zero_add,
        Nat.mod_mod, ih hp hC htail]

private theorem reduce_mod {x y m k : Nat} (hd : k ∣ m) (h : x % m = y % m) :
    x % k = y % k := by
  rw [← Nat.mod_mod_of_dvd x hd, ← Nat.mod_mod_of_dvd y hd, h]

/-- The inverse of the reciprocal numerator yields each prime-square residue. -/
theorem square_residue {C : List Nat} {p c : Nat} (hp : p ∈ C)
    (hc : C.Pairwise Nat.Coprime)
    (hinv : (c * delta C C.prod) % C.prod = 1 % C.prod) :
    (C.prod * c) % (p ^ 2) = p % (p ^ 2) := by
  have hd := divides_prod hp
  have e := reduce_mod hd hinv
  rw [Nat.mul_mod, delta_mod hp (Nat.dvd_refl _) hc, ← Nat.mul_mod] at e
  have eq : C.prod * c = p * (c * (C.prod / p)) := by
    calc
      _ = p * (C.prod / p) * c := by rw [Nat.mul_div_cancel' hd]
      _ = _ := by ac_rfl
  rw [eq, Nat.pow_two, Nat.mul_mod_mul_left, e]
  simpa only [Nat.mul_one] using (Nat.mul_mod_mul_left p 1 p).symm

private theorem modDvd {x y k : Nat} :
    x % k = y % k ↔ k ∣ ((x : Int) - (y : Int)).natAbs := by
  rw [residue_iff, ← Int.natAbs_dvd_natAbs]
  rfl

private theorem combine {x y a b : Nat} (hc : Nat.Coprime a b)
    (ha : x % a = y % a) (hb : x % b = y % b) : x % (a * b) = y % (a * b) :=
  modDvd.mpr (hc.mul_dvd_of_dvd_of_dvd (modDvd.mp ha) (modDvd.mp hb))

private theorem combineSquares {x y : Nat} {C : List Nat} (hc : C.Pairwise Nat.Coprime)
    (h : ∀ p ∈ C, x % (p ^ 2) = y % (p ^ 2)) :
    x % (C.prod ^ 2) = y % (C.prod ^ 2) := by
  induction C with
  | nil => simp [Nat.mod_one]
  | cons p C ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hc
    rw [List.prod_cons, Nat.mul_pow]
    exact combine ((coprimeProd hhead).pow 2 2) (h p (by simp))
      (ih htail (fun r hr => h r (List.mem_cons_of_mem _ hr)))

private theorem predResidue {S : List Nat} {n : Nat}
    (h : ∀ p ∈ S, n % (p - 1) = 1 % (p - 1)) :
    n % predLcm S = 1 % predLcm S := by
  induction S with
  | nil => simp [predLcm, Nat.mod_one]
  | cons p S ih =>
    change n % Nat.lcm (p - 1) (predLcm S) = 1 % Nat.lcm (p - 1) (predLcm S)
    exact modDvd.mpr (Nat.lcm_dvd (modDvd.mp (h p (by simp)))
      (modDvd.mp (ih (fun r hr => h r (List.mem_cons_of_mem _ hr)))))

theorem retained_dvd (C S : List Nat) (ℓ : Nat) :
    retained C S ℓ ∣ C.prod * (C.prod * ℓ) := by
  rw [retained, ← Nat.mul_assoc, Nat.pow_two]
  have h := filter_dvd C (fun p => decide (p ∈ S))
  exact Nat.mul_dvd_mul (Nat.mul_dvd_mul h h) (Nat.gcd_dvd_left _ _)

/-- Local conditions on the candidate and the two inverse tests suffice.
The members of `C` need only be pairwise coprime. -/
theorem retained_congr {C S : List Nat} {n ℓ c : Nat} (hc : C.Pairwise Nat.Coprime)
    (hℓ : Nat.Coprime C.prod ℓ)
    (hs : ∀ p ∈ S, n % (p ^ 2) = p % (p ^ 2))
    (hpred : ∀ p ∈ S, n % (p - 1) = 1 % (p - 1))
    (hinv : (c * delta C C.prod) % C.prod = 1 % C.prod)
    (hsecond : (c * C.prod) % ℓ = 1 % ℓ) :
    n % retained C S ℓ = (C.prod * c) % retained C S ℓ := by
  unfold retained
  have hc' : Nat.Coprime (C.filter (fun p => p ∈ S)).prod ℓ :=
    Nat.Coprime.coprime_dvd_left (filter_dvd _ _) hℓ
  apply combine (Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_left _ _) (hc'.pow_left 2))
  · apply combineSquares (hc.filter _)
    intro p hp
    obtain ⟨hpC, hpS⟩ := List.mem_filter.mp hp
    exact (hs p (of_decide_eq_true hpS)).trans (square_residue hpC hc hinv).symm
  · rw [Nat.mul_comm C.prod c]
    exact (reduce_mod (Nat.gcd_dvd_right _ _) (predResidue hpred)).trans
      (reduce_mod (Nat.gcd_dvd_left _ _) hsecond).symm

/-- All of (4) from the two local conditions, the CRT input and the distance bound.
Here `ℓ` is the modulus built from predecessor layers. -/
theorem mixedFromLocal {C S : List Nat} {n ℓ c : Nat} (hc : C.Pairwise Nat.Coprime)
    (hpos : ∀ p ∈ C, 0 < p) (hℓ : Nat.Coprime C.prod ℓ) (hℓpos : 0 < ℓ) (hn : 0 < n)
    (hs : ∀ p ∈ S, n % (p ^ 2) = p % (p ^ 2))
    (hpred : ∀ p ∈ S, n % (p - 1) = 1 % (p - 1))
    (hinv : (c * delta C C.prod) % C.prod = 1 % C.prod)
    (hsecond : (c * C.prod) % ℓ = 1 % ℓ)
    (hdist : ∀ (z : Nat) (j : Int), 0 < z → z < C.prod * ℓ →
      C.prod * ℓ < 2 ^ 32 * z * (j * ((C.prod * ℓ : Nat) : Int) - (z : Int) * (c : Int)).natAbs) :
    retained C S ℓ ^ 2 < 2 ^ 32 * (C.prod * (C.prod * ℓ)) * n :=
  mixed (List.prod_pos_iff_forall_pos_nat.mpr hpos) (Nat.le_mul_of_pos_right _ hℓpos)
    hn (retained_dvd C S ℓ) (retained_congr hc hℓ hs hpred hinv hsecond) hdist

end Giuga.Mixed

