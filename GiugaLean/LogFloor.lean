import Std

/-!
# Binary logarithm enclosures without real arithmetic

The verifier rounds the mantissa outwards on a grid of width 2^(-80).
After sixteen squarings the scale of the logarithm is 2^16. The implications
below hold for any successful computation. The only extra check, at the end,
is that the final mantissa interval lies in [1, 2].
-/
namespace Giuga.LogFloor

def H : Nat := 2 ^ 80

def run : Nat → Nat → Nat → Nat → Option Nat
  | 0, e, l, u => if H ≤ l ∧ u ≤ 2 * H then some e else none
  | n+1, e, l, u =>
    let a := l * l / H
    let b := (u * u + H - 1) / H
    if 2 * H ≤ a then run n (2 * e + 1) (a / 2) ((b + 1) / 2)
    else if b < 2 * H then run n (2 * e) a b
    else none

def compute (p : Nat) : Option Nat :=
  let e := p.log2
  let m := p * H / 2 ^ e
  if m * 2 ^ e = p * H then run 16 e m m else none

private def Encloses (x e l u : Nat) : Prop :=
  l * 2 ^ e ≤ x * H ∧ x * H ≤ u * 2 ^ e

private theorem pos : 0 < H := by decide

private theorem ceiling (n d : Nat) (hd : 0 < d) :
    n ≤ d * ((n + d - 1) / d) := by
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self ((n + d - 1) / d))
  rw [Nat.succ_mul, Nat.mul_comm _ d] at h
  omega

private theorem square {x e l u : Nat} (h : Encloses x e l u) :
    Encloses (x * x) (2 * e) (l * l / H) ((u * u + H - 1) / H) := by
  have he : 2 ^ (2 * e) = 2 ^ e * 2 ^ e := by
    rw [Nat.mul_comm 2 e, Nat.pow_mul, Nat.pow_two]
  constructor
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = H * (l * l / H) * (2 ^ e * 2 ^ e) := by rw [he, Nat.mul_assoc H]
      _ ≤ l * l * (2 ^ e * 2 ^ e) := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ = (l * 2 ^ e) * (l * 2 ^ e) := by ac_rfl
      _ ≤ (x * H) * (x * H) := Nat.mul_le_mul h.1 h.1
      _ = _ := by ac_rfl
  · apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = (x * H) * (x * H) := by ac_rfl
      _ ≤ (u * 2 ^ e) * (u * 2 ^ e) := Nat.mul_le_mul h.2 h.2
      _ = u * u * (2 ^ e * 2 ^ e) := by ac_rfl
      _ ≤ H * ((u * u + H - 1) / H) * (2 ^ e * 2 ^ e) :=
        Nat.mul_le_mul_right _ (ceiling _ _ pos)
      _ = _ := by rw [he, Nat.mul_assoc H]

private theorem renormalize {x e l u : Nat} (h : Encloses x e l u) :
    Encloses x (e + 1) (l / 2) ((u + 1) / 2) := by
  constructor
  · calc
      _ = 2 * (l / 2) * 2 ^ e := by rw [Nat.pow_succ]; ac_rfl
      _ ≤ l * 2 ^ e := Nat.mul_le_mul_right _ (Nat.mul_div_le _ _)
      _ ≤ _ := h.1
  · calc
      _ ≤ u * 2 ^ e := h.2
      _ ≤ 2 * ((u + 1) / 2) * 2 ^ e := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

theorem run_bound {x e l u n y : Nat} (hl : l * 2 ^ e ≤ x * H)
    (hu : x * H ≤ u * 2 ^ e) (h : run n e l u = some y) :
    2 ^ y ≤ x ^ (2 ^ n) ∧ x ^ (2 ^ n) ≤ 2 ^ (y + 1) := by
  induction n generalizing x e l u with
  | zero =>
    rw [run] at h
    split at h
    · rename_i hfinal
      have hy : e = y := Option.some.inj h
      subst y
      rw [Nat.pow_zero, Nat.pow_one]
      constructor
      · apply Nat.le_of_mul_le_mul_right _ pos
        rw [Nat.mul_comm]
        exact Nat.le_trans (Nat.mul_le_mul_right _ hfinal.1) hl
      · apply Nat.le_of_mul_le_mul_right _ pos
        apply Nat.le_trans hu
        rw [Nat.pow_succ]
        exact Nat.le_trans (Nat.mul_le_mul_right _ hfinal.2) (Nat.le_of_eq (by ac_rfl))
    · cases h
  | succ n ih =>
    have hsq := square (show Encloses x e l u from ⟨hl,hu⟩)
    rw [Nat.pow_succ 2 n, Nat.mul_comm (2 ^ n) 2, Nat.pow_mul x 2 (2 ^ n), Nat.pow_two x]
    simp only [run] at h
    split at h
    · have hnorm := renormalize hsq
      exact ih hnorm.1 hnorm.2 h
    · split at h
      · exact ih hsq.1 hsq.2 h
      · cases h

/-- Two-sided bounds at the precision of the original verifier. -/
theorem bound {p l : Nat} (h : compute p = some l) :
    2 ^ l ≤ p ^ 65536 ∧ p ^ 65536 ≤ 2 ^ (l + 1) := by
  unfold compute at h
  dsimp only at h
  split at h
  · rename_i he
    rw [← show (2 : Nat) ^ 16 = 65536 by decide]
    exact run_bound (x := p) (n := 16) (y := l) (Nat.le_of_eq he) (Nat.le_of_eq he.symm) h
  · cases h

/-- Raise the lower estimate to any required multiplicity. -/
theorem lower_power {p l : Nat} (h : compute p = some l) (m : Nat) :
    2 ^ (l * m) ≤ p ^ (65536 * m) := by
  rw [Nat.pow_mul 2 _ m, Nat.pow_mul p 65536 m]
  exact Nat.pow_le_pow_left (bound h).1 m

theorem upper_power {p l : Nat} (h : compute p = some l) (m : Nat) :
    p ^ (65536 * m) ≤ 2 ^ ((l + 1) * m) := by
  rw [Nat.pow_mul 2 _ m, Nat.pow_mul p 65536 m]
  exact Nat.pow_le_pow_left (bound h).2 m

/-- Common scale for the graph upper logarithms. -/
theorem upper {p l : Nat} (h : compute p = some l) :
    p ^ (65536 * 1023 * 10000) ≤ 2 ^ ((l + 1) * 1023 * 10000) := by
  rw [Nat.mul_assoc, Nat.mul_assoc (l + 1)]
  have hh := upper_power h (1023 * 10000)
  exact hh

/-- Credit for a prime power in a polynomial divisibility rule. -/
theorem lower {p l : Nat} (h : compute p = some l) (m : Nat) :
    2 ^ (m * l * 1023 * 10000) ≤ (p ^ m) ^ (65536 * 1023 * 10000) := by
  rw [← Nat.pow_mul p m (65536 * 1023 * 10000), show m * l * 1023 * 10000 = l * (m * 1023 * 10000) by ac_rfl,
    show m * (65536 * 1023 * 10000) = 65536 * (m * 1023 * 10000) by ac_rfl]
  exact lower_power h (m * 1023 * 10000)

/-- If an interval ever overlaps the decision threshold, revert to the
coarser integer logarithm. This fallback is valid without a success premise. -/
private def lowOr (p : Nat) (o : Option Nat) : Nat :=
  match o with
  | some l => l
  | none => p.log2 * 65536

private def highOr (p : Nat) (o : Option Nat) : Nat :=
  match o with
  | some l => l + 1
  | none => (p.log2 + 1) * 65536

def rawLower (p : Nat) := lowOr p (compute p)
def rawUpper (p : Nat) := highOr p (compute p)

private theorem enclosures {p : Nat} (o : Option Nat)
    (h : ∀ l, o = some l → 2 ^ l ≤ p ^ 65536 ∧ p ^ 65536 ≤ 2 ^ (l + 1)) :
    (0 < p → 2 ^ lowOr p o ≤ p ^ 65536) ∧
    p ^ 65536 ≤ 2 ^ highOr p o := by
  cases o with
  | some l => exact ⟨fun _ => (h l rfl).1, (h l rfl).2⟩
  | none =>
    constructor
    · intro hp
      change 2 ^ (p.log2 * 65536) ≤ p ^ 65536
      rw [Nat.pow_mul 2 _ 65536]
      have hlo := Nat.pow_le_pow_left (Nat.log2_self_le (Nat.ne_of_gt hp)) 65536
      exact hlo
    · change p ^ 65536 ≤ 2 ^ ((p.log2 + 1) * 65536)
      rw [Nat.pow_mul 2 _ 65536]
      have hup := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n := p))) 65536
      exact hup

theorem rawLower_bound {p : Nat} (hp : 0 < p) : 2 ^ rawLower p ≤ p ^ 65536 :=
  (enclosures (p := p) (compute p) (fun l h => bound (p := p) (l := l) h)).1 hp

theorem rawUpper_bound (p : Nat) : p ^ 65536 ≤ 2 ^ rawUpper p :=
  (enclosures (p := p) (compute p) (fun l h => bound (p := p) (l := l) h)).2

/-- Total logarithms in units of 1/(65536 · 1023 · 10000) of a bit. -/
def lowerLog (p : Nat) := rawLower p * 1023 * 10000
def upperLog (p : Nat) := rawUpper p * 1023 * 10000

private theorem scale {a b i j : Nat} (h : a ^ i ≤ b ^ j) (k l : Nat) :
    a ^ (i * k * l) ≤ b ^ (j * k * l) := by
  rw [Nat.pow_mul a (i * k) l, Nat.pow_mul b (j * k) l,
    Nat.pow_mul a i k, Nat.pow_mul b j k]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left h _) _

theorem lowerLog_bound {p : Nat} (hp : 0 < p) :
    2 ^ lowerLog p ≤ p ^ (65536 * 1023 * 10000) := by
  unfold lowerLog
  have h := scale (rawLower_bound hp) 1023 10000
  exact h

theorem upperLog_bound (p : Nat) :
    p ^ (65536 * 1023 * 10000) ≤ 2 ^ upperLog p := by
  unfold upperLog
  have h := scale (rawUpper_bound p) 1023 10000
  exact h

/-- Small reproducible kernel test of both rounding directions. -/
theorem examples :
    [2, 3, 5, 7, 13, 321053, 739997, 740000].map compute =
    [some 65536, some 103872, some 152169, some 183982, some 242512,
     some 1198814, some 1277765, some 1277766] := by decide +kernel

end Giuga.LogFloor
