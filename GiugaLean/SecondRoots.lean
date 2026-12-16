import Heights

/-!
# A two-stage certificate for the auxiliary polynomials

We use the same integer coefficients as `Heights.lean`, from J. M. Grau Ribas
and R. Sánchez Galán, doi:10.5281/zenodo.24840798 (CC BY 4.0).
The argument here replaces the two exhaustive scans in `NoRoots.lean`.

For F₀ take p = 61, and for F₁ take p = 127. In both cases an integer root
would be congruent to 1 modulo p. Substitute 1 + pX. The new coefficients
have a common factor p^10. After dividing it out, the resulting polynomial
has no root modulo p. Thus the original polynomial has no root modulo p^11.
Only two lists of p residues per polynomial need checking. Neither this
argument nor its finite tests use the native evaluator.
-/

namespace Giuga.Second
open Giuga.Polynomial

private theorem reduceCoefficients (cs : List Int) (x m : Int) :
    eval cs x % m = eval (cs.map (fun c => c % m)) x % m := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, eval, eval, Int.add_emod, Int.add_emod (c % m) (x * eval (List.map _ cs) x),
        Int.emod_emod, Int.mul_emod, Int.mul_emod x (eval (List.map _ cs) x), ih]

private theorem reduceArgument (cs : List Int) (x m : Int) :
    eval cs x % m = eval cs (x % m) % m := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [eval, eval, Int.add_emod, Int.add_emod _ ((x % m) * _), Int.mul_emod,
      Int.mul_emod (x % m) (eval cs (x % m)), ih, Int.emod_emod]

/-- Multiply coefficient j by a · p^j, starting with j = 0. -/
private def stretch (p : Int) : Int → List Int → List Int
  | _, [] => []
  | a, c :: cs => (a * c) :: stretch p (a * p) cs

private theorem evalStretch (p a t : Int) (cs : List Int) :
    eval (stretch p a cs) t = a * eval cs (p * t) := by
  induction cs generalizing a with
  | nil => simp [stretch, eval]
  | cons c cs ih =>
    rw [stretch, eval, ih, eval, Int.mul_add]
    exact congrArg (a * c + ·) (by ac_rfl)

private theorem evalMultiple (q t : Int) (cs : List Int) :
    eval (cs.map (fun c => q * c)) t = q * eval cs t := by
  induction cs with
  | nil => simp [eval]
  | cons c cs ih =>
    rw [List.map_cons, eval, ih, eval, Int.mul_add]
    exact congrArg (q * c + ·) (by ac_rfl)

private def onlyOne (cs : List Int) (p : Nat) : Bool :=
  (List.range p).all fun i => (i == 1) || (eval cs i % (p : Int) != 0)

private def noneLeft (cs : List Int) (p : Nat) : Bool :=
  (List.range p).all fun i => eval cs i % (p : Int) != 0

/-- This criterion works for any positive p and q. The first test restricts
potential roots to 1 + pℕ. The coefficient identity then permits exact
cancellation of q before the second test. -/
private theorem twoStage {p q : Nat} {cs rs ds : List Int}
    (hp : 0 < p) (hq : 0 < q)
    (reduced : cs.map (fun c => c % ((q*p : Nat) : Int)) = rs)
    (base : onlyOne rs p = true)
    (scaled : stretch p 1 (shift 1 rs) = ds.map (fun c => (q : Int) * c))
    (last : noneLeft ds p = true) (i : Nat) :
    eval cs i % ((q*p : Nat) : Int) ≠ 0 := by
  intro he
  rw [reduceCoefficients, reduced, Int.natCast_mul] at he
  have hr : i % p = 1 := by
    have ht := List.all_eq_true.mp base (i % p) (List.mem_range.mpr (Nat.mod_lt i hp))
    rw [Bool.or_eq_true] at ht
    rcases ht with h | h
    · exact beq_iff_eq.mp h
    · exfalso
      apply bne_iff_ne.mp h
      rw [Int.natCast_emod, ← reduceArgument,
          ← Int.emod_emod_of_dvd _ (Int.dvd_mul_left (q : Int) (p : Int)), he, Int.zero_emod]
  let t := i / p
  have hi : (i : Int) = 1 + (p : Int) * (t : Int) := by
    have e : i = 1 + p * t := by
      have h := Nat.mod_add_div i p
      rw [hr] at h
      exact h.symm
    exact_mod_cast e
  have hx : eval rs i = (q : Int) * eval ds t := by
    rw [hi, ← eval_shift, ← Int.one_mul (eval (shift 1 rs) _), ← evalStretch,
        scaled, evalMultiple]
  rw [hx] at he
  have hd : (p : Int) ∣ eval ds t :=
    Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast Nat.ne_of_gt hq) (Int.dvd_of_emod_eq_zero he)
  have ht := List.all_eq_true.mp last (t % p) (List.mem_range.mpr (Nat.mod_lt t hp))
  apply bne_iff_ne.mp ht
  rw [Int.natCast_emod, ← reduceArgument, Int.emod_eq_zero_of_dvd hd]

set_option maxHeartbeats 240000
set_option maxRecDepth 8192
set_option exponentiation.threshold 3000000

-- The short lists are checked against the full coefficients, not trusted inputs.
private def r₀ : List Int :=
  [6761508724562003278, 7510262094255096956, 33542922118874044914,
   36923015703067684301, 16991954191333482775, 5309823731540734124,
   20761858888734589795, 42944986719381014311, 29520370193415507234,
   10168858490950306022, 9274055936053377398]

private def r₁ : List Int :=
  [27292041400860523087553, 21044702689558471706512, 17736817274991203896600,
   49569274502986172086732, 33769293922884328279347, 42938521348078841859073,
   88858242860569571226881, 61221607206672286507005, 91249989282195757524032,
   59706260184566152411085, 15268024858838077163614]

-- Quotients after shifting each reduced polynomial and cancelling p^10.
-- The "scaled" premise above checks exact coefficient equality over ℤ.
private def d₀ : List Int :=
  [308, 96244, 16288457, 1812592578, 138844047817, 7462979280497,
   285261328015472, 7745465771440435, 144684927098728902,
   1687039636909575082, 9274055936053377398]

private def d₁ : List Int :=
  [466, 341689, 130157794, 30947997919, 4966991487328, 555180915600842,
   43414387571675212, 2330037825528326047, 81571545017732320763,
   1672334714747613575175, 15268024858838077163614]

theorem noRoot0 : ∀ i : Nat, i < 61^11 → eval Giuga.Heights.F0 i % ((61^11 : Nat) : Int) ≠ 0 :=
  fun i _ => twoStage (p := 61) (q := 61^10) (cs := Giuga.Heights.F0)
    (rs := r₀) (ds := d₀) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) i

theorem noRoot1 : ∀ i : Nat, i < 127^11 → eval Giuga.Heights.F1 i % ((127^11 : Nat) : Int) ≠ 0 :=
  fun i _ => twoStage (p := 127) (q := 127^10) (cs := Giuga.Heights.F1)
    (rs := r₁) (ds := d₁) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) i

end Giuga.Second
