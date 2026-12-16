import Heights
import Tables

/-!
Verification of the two polynomial rule tables. Tree subdivision reduces the
large input coefficients modulo a product of the required powers. The lemmas
below prove that passing every test on the reduced coefficients implies the
same Taylor conditions on the full integer coefficients. The final finite
scans of both tables use native_decide, with its compiler trust requirement.
-/
namespace Giuga.Heights
open Giuga.Polynomial

private def rems (m : Nat) (cs : List Int) := cs.map (fun x => x % (m : Int))

private theorem addCongr {x y u v : Int} {m : Nat}
    (h : x % (m : Int) = y % (m : Int)) (g : u % (m : Int) = v % (m : Int)) :
    (x + u) % (m : Int) = (y + v) % (m : Int) := by
  rw [Int.add_emod x, Int.add_emod y v, h, g]

private theorem addCongrList {x y : Int} {as bs : List Int} {m : Nat}
    (h : x % (m : Int) = y % (m : Int)) (g : rems m as = rems m bs) :
    rems m (addConstant x as) = rems m (addConstant y bs) := by
  cases as <;> cases bs <;> simp only [rems, List.map_cons, List.map_nil,
    List.cons.injEq, addConstant] at g ⊢
  · exact ⟨h, trivial⟩
  · cases g
  · cases g
  · exact ⟨addCongr h g.1, g.2⟩

private theorem linCongr {as bs : List Int} {m : Nat} (a : Int)
    (g : rems m as = rems m bs) :
    rems m (shift.mulLinear a as) = rems m (shift.mulLinear a bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [rems, shift.mulLinear] at g ⊢
  | cons x xs ih =>
    cases bs with
    | nil => simp [rems] at g
    | cons y ys =>
      change x % (m : Int) :: rems m xs = y % (m : Int) :: rems m ys at g
      obtain ⟨hg,ht⟩ := List.cons.inj g
      have hh : (a*x) % (m : Int) = (a*y) % (m : Int) := by
        rw [Int.mul_emod a x, Int.mul_emod a y, hg]
      have out := congr (congrArg List.cons hh) (addCongrList hg (ih ht))
      exact out

private theorem shiftCongr {as bs : List Int} {m : Nat} (a : Int)
    (g : rems m as = rems m bs) :
    rems m (shift a as) = rems m (shift a bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [rems, shift] at g ⊢
  | cons x xs ih =>
    cases bs with
    | nil => simp [rems] at g
    | cons y ys =>
      change x % (m : Int) :: rems m xs = y % (m : Int) :: rems m ys at g
      obtain ⟨hg,ht⟩ := List.cons.inj g
      exact addCongrList hg (linCongr a (ih ht))

private theorem taylorCongr {as bs : List Int} {m step k : Nat}
    (g : rems m as = rems m bs) (hd : step ^ k ∣ m) (ht : taylor step k as) :
    taylor step k bs := by
  induction as generalizing bs k with
  | nil => cases bs <;> simp [rems,taylor] at g ⊢
  | cons x xs ih =>
    cases bs with
    | nil => trivial
    | cons y ys =>
      change x % (m : Int) :: rems m xs = y % (m : Int) :: rems m ys at g
      obtain ⟨hg,htl⟩ := List.cons.inj g
      rw [taylor] at ht ⊢
      refine ⟨?_, ih htl (Nat.dvd_trans (Nat.pow_dvd_pow _ (by omega)) hd) ht.2⟩
      have hd' : (step : Int)^k ∣ (m : Int) := by exact_mod_cast hd
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_emod_of_dvd y hd', ← hg,
          Int.emod_emod_of_dvd x hd']
      exact Int.emod_eq_zero_of_dvd ht.1

private theorem restore {cs : List Int} {m step k : Nat} {a : Int}
    (hd : step ^ k ∣ m) (ht : taylor step k (shift a (rems m cs))) :
    taylor step k (shift a cs) := by
  have he : rems m (rems m cs) = rems m cs := by
    simp [rems, Function.comp_def]
  exact taylorCongr (shiftCongr a he) hd ht


private def testTaylor (step : Nat) : Nat → List Int → Bool
  | _, [] => true
  | k, b :: bs => decide ((step : Int) ^ k ∣ b) && testTaylor step (k - 1) bs

private theorem taylorSound {step k : Nat} {cs : List Int}
    (ht : testTaylor step k cs = true) : taylor step k cs := by
  induction cs generalizing k with
  | nil => trivial
  | cons b cs ih =>
    rw [testTaylor, Bool.and_eq_true] at ht
    exact ⟨of_decide_eq_true ht.1, ih ht.2⟩

private def oneTest (cs : List Int) (w : Rule) : Bool :=
  decide (0 < w.r ∧ w.L = LogFloor.lowerLog w.r) &&
    (w.b == 0 || testTaylor (w.r^2) w.b (shift w.r cs)) &&
    (w.t == 0 || (decide (w.r < w.q ∧ 0 < w.e ∧ w.r^w.e ∣ w.q - 1) &&
      testTaylor (w.r^w.e) w.t (shift 1 cs)))

private theorem oneSound {cs : List Int} {w : Rule}
    (ht : oneTest cs w = true) : w.test cs (65536 * 1023 * 10000) := by
  simp only [oneTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ht
  obtain ⟨⟨⟨hr, hl⟩,hb⟩,ht⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · have lower := LogFloor.lowerLog_bound hr
    have hl' : 2 ^ w.L ≤ 2 ^ LogFloor.lowerLog w.r := Nat.le_of_eq (congrArg (fun e => 2^e) hl)
    exact Nat.le_trans hl' lower
  · intro h
    exact taylorSound (hb.resolve_left (by omega))
  · intro h
    obtain ⟨⟨hl,he,hdiv⟩,hs⟩ := ht.resolve_left (by omega)
    exact ⟨hl,he,hdiv,taylorSound hs⟩

private def modulus (w : Rule) := (w.r^2)^w.b * (w.r^w.e)^w.t

private theorem restoreRow {cs : List Int} {w : Rule} {m : Nat}
    (hd : modulus w ∣ m) (ht : w.test (rems m cs) (65536 * 1023 * 10000)) : w.test cs (65536 * 1023 * 10000) := by
  refine ⟨ht.1, ?_, ?_⟩
  · intro h
    exact restore (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd) (ht.2.1 h)
  · intro h
    obtain ⟨hl, he, hw, hs⟩ := ht.2.2 h
    exact ⟨hl, he, hw, restore (Nat.dvd_trans (Nat.dvd_mul_left _ _) hd) hs⟩

private def modProd (ws : List Rule) := ws.foldl (fun x w => x * modulus w) 1

private theorem modDvd {w : Rule} {ws : List Rule} (hw : w ∈ ws) : modulus w ∣ modProd ws := by
  have invariant (ys : List Rule) (a : Nat) (h : w ∈ ys ∨ modulus w ∣ a) :
      modulus w ∣ ys.foldl (fun x u => x * modulus u) a := by
    induction ys generalizing a with
    | nil => exact h.resolve_left (by simp)
    | cons u us ih =>
      apply ih
      rw [List.mem_cons] at h
      rcases h with (rfl | hw') | hd
      · exact Or.inr (Nat.dvd_mul_left _ _)
      · exact Or.inl hw'
      · exact Or.inr (Nat.dvd_trans hd (Nat.dvd_mul_right _ _))
  exact invariant ws 1 (.inl hw)

private def batch : Nat → List Rule → List Int → Bool
  | 0, ws, cs => ws.all (oneTest cs)
  | k+1, ws, cs =>
    let i := ws.length / 2
    let l := ws.take i
    let r := ws.drop i
    batch k l (rems (modProd l) cs) && batch k r (rems (modProd r) cs)

private theorem batchSound {ws : List Rule} {cs : List Int} {k : Nat}
    (h : batch k ws cs = true) : ∀ w ∈ ws, w.test cs (65536 * 1023 * 10000) := by
  induction k generalizing ws cs with
  | zero =>
    rw [batch] at h
    exact fun w hw => oneSound (List.all_eq_true.mp h w hw)
  | succ k ih =>
    simp only [batch, Bool.and_eq_true] at h
    intro w hw
    rw [← List.take_append_drop (ws.length / 2) ws, List.mem_append] at hw
    rcases hw with hl | hr
    · exact restoreRow (modDvd hl) (ih h.1 w hl)
    · exact restoreRow (modDvd hr) (ih h.2 w hr)

private def pairCheck : List Rule → Nat → Bool
  | [], _ => true
  | w :: ws, a =>
    if Nat.gcd w.r a = 1 then pairCheck ws (a * w.r) else false

private theorem pairSound {ws : List Rule} {a : Nat} (h : pairCheck ws a = true) :
    (∀ w ∈ ws, Nat.Coprime w.r a) ∧ ws.Pairwise (fun i j => Nat.Coprime i.r j.r) := by
  induction ws generalizing a with
  | nil => simp
  | cons w ws ih =>
    rw [pairCheck] at h
    split at h
    · rename_i he
      obtain ⟨hl, hr⟩ := ih h
      constructor
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · exact he
        · exact (Nat.coprime_mul_iff_right.mp (hl v hv)).1
      · exact List.pairwise_cons.mpr
          ⟨fun v hv => (Nat.coprime_mul_iff_right.mp (hl v hv)).2.symm, hr⟩
    · cases h

theorem coprime0 : ws0.Pairwise (fun a b => Nat.Coprime a.r b.r) :=
  (pairSound (a := 1) (ws := ws0) (by native_decide)).2

theorem coprime1 : ws1.Pairwise (fun a b => Nat.Coprime a.r b.r) :=
  (pairSound (a := 1) (ws := ws1) (by native_decide)).2

theorem tests0 : ∀ w ∈ ws0, w.test F0 (65536 * 1023 * 10000) :=
  batchSound (k := 13) (ws := ws0) (cs := F0) (by native_decide)

theorem tests1 : ∀ w ∈ ws1, w.test F1 (65536 * 1023 * 10000) :=
  batchSound (k := 13) (ws := ws1) (cs := F1) (by native_decide)

end Giuga.Heights

