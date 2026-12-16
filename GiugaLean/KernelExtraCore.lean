import Lean.Elab.Term
import Heights
import Tables

/-!
Taylor divisibility tests for the two polynomial rule tables.
The congruence and restoration arguments follow TableTests.lean.
Each block is checked by reduction in the kernel.
-/
namespace Giuga.Strengthened.Extra
open Giuga.Polynomial Giuga.Heights
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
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
  | 0, _ :: _ => true
  | k+1, b :: bs => decide (step ^ (k+1) ∣ b.natAbs) && testTaylor step k bs

private theorem taylorZero (step : Nat) (cs : List Int) : taylor step 0 cs := by
  induction cs <;> simp_all [taylor]

private theorem taylorSound {step k : Nat} {cs : List Int}
    (ht : testTaylor step k cs = true) : taylor step k cs := by
  induction cs generalizing k with
  | nil => trivial
  | cons b cs ih =>
    cases k with
    | zero => exact taylorZero _ _
    | succ k =>
      rw [testTaylor, Bool.and_eq_true] at ht
      refine ⟨?_, ih ht.2⟩
      rw [← Int.natCast_pow, Int.ofNat_dvd_left]
      exact of_decide_eq_true ht.1

private def oneTest (cs : List Int) (w : Rule) : Bool :=
  decide (0 < w.r) &&
    (w.b == 0 || testTaylor (w.r^2) w.b (shift w.r cs)) &&
    (w.t == 0 || (decide (w.r < w.q ∧ 0 < w.e ∧ w.r^w.e ∣ w.q - 1) &&
      testTaylor (w.r^w.e) w.t (shift 1 cs)))

private theorem oneSound {cs : List Int} {w : Rule}
    (hl : w.L = LogFloor.lowerLog w.r) (ht : oneTest cs w = true) : w.test cs (65536 * 1023 * 10000) := by
  simp only [oneTest, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at ht
  obtain ⟨⟨hr,hb⟩,ht⟩ := ht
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
    (h : batch k ws cs = true) : ∀ w ∈ ws, w.L = LogFloor.lowerLog w.r → w.test cs (65536 * 1023 * 10000) := by
  induction k generalizing ws cs with
  | zero =>
    rw [batch] at h
    exact fun w hw hl => oneSound hl (List.all_eq_true.mp h w hw)
  | succ k ih =>
    simp only [batch, Bool.and_eq_true] at h
    intro w hw hlw
    rw [← List.take_append_drop (ws.length / 2) ws, List.mem_append] at hw
    rcases hw with hl | hr
    · exact restoreRow (modDvd hl) (ih h.1 w hl hlw)
    · exact restoreRow (modDvd hr) (ih h.2 w hr hlw)

/- Refer to the packed rule definitions in Tables without duplicating
their literals. This elaborator only supplies constant names. -/
open Lean in
elab "giugaRuleDef% " id:ident : term => do
  let name := mkPrivateNameCore `Tables (`Giuga.Heights ++ id.getId)
  let info ← getConstInfo name
  return mkConst info.name

private def decode : Nat → Nat → List Rule := giugaRuleDef% decode
private def unpack : Nat → Rule := giugaRuleDef% unpack

private theorem logLaw (n z : Nat) :
    ∀ w ∈ decode n z, w.L = LogFloor.lowerLog w.r := by
  induction n generalizing z with
  | zero =>
    change ∀ w ∈ ([] : List Rule), w.L = LogFloor.lowerLog w.r
    simp
  | succ n ih =>
    change ∀ w ∈ unpack z :: decode n (z >>> 56), w.L = LogFloor.lowerLog w.r
    exact List.forall_mem_cons.mpr ⟨rfl, ih _⟩

private def testBlock (cs : List Int) (ws : List Rule) :=
  batch 4 ws (rems (modProd ws) cs)

def Valid (cs : List Int) (ws : List Rule) : Prop :=
  ∀ w ∈ ws, w.test cs (65536 * 1023 * 10000)

theorem testBlock_sound {cs : List Int} {n z : Nat}
    (h : testBlock cs (decode n z) = true) : Valid cs (decode n z) := by
  intro w hw
  exact restoreRow (modDvd hw) (batchSound h w hw (logLaw _ _ w hw))

theorem doneBlocks (cs : List Int) : ∀ b ∈ ([] : List (List Rule)), Valid cs b := by simp

theorem prepend {cs : List Int} {b : List Rule} {bs : List (List Rule)}
    (hb : Valid cs b) (hbs : ∀ y ∈ bs, Valid cs y) : ∀ y ∈ b :: bs, Valid cs y :=
  List.forall_mem_cons.mpr ⟨hb, hbs⟩

theorem ofBlocks {cs : List Int} {bs : List (List Rule)}
    (h : ∀ b ∈ bs, Valid cs b) : Valid cs bs.flatten := by
  intro w hw
  obtain ⟨b, hb, hw⟩ := List.mem_flatten.mp hw
  exact h b hb w hw

end Giuga.Strengthened.Extra
