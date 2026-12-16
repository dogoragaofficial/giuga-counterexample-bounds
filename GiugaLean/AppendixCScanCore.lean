import AppendixCScanData

/-! Executable mathematical predicates shared by the Boolean computation and
its soundness proof. The data are prepared once for all quotients. -/
namespace Giuga.AppendixC.Sieve
set_option maxRecDepth 32000

structure Screen where
  r : Nat
  mask : Nat

def mark (r : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => mark r k ||| (1 <<< ((k*k)%r))

def prepare (r : Nat) : Screen := ⟨r, mark r r⟩

def weak (s : Screen) (j : Nat) : Bool :=
  if s.r < 5 then true else
    let a := j % s.r
    a != 0 && s.mask.testBit ((a*(a+s.r-4)) % s.r)

def accept (s : Screen) (j : Nat) : Bool :=
  weak s j && (s.r < 5 || j % s.r != 4 || (j+8*s.r) % (s.r*s.r) == 4)

def prepareRow (row : Nat × Nat) : Screen × Nat := (prepare row.1, row.2)

/-- Stop as soon as the excluded weight exceeds the remaining deficit. -/
def beats (j : Nat) : List (Screen × Nat) → Nat → Bool
  | [], _ => false
  | (s,d) :: xs, t =>
    if accept s j then beats j xs t
    else if t < d then true else beats j xs (t - d)

def residues (cs : List Screen) : List Nat :=
  (List.range 146965).filter fun b => cs.all (fun s => weak s b)

def run (cs : List Screen) (ds : List (Screen × Nat)) : Bool :=
  let bs := residues cs
  (List.range 6805).all fun q => bs.all fun b =>
    let j := b + 146965*q
    if 0 < j ∧ j ≤ 10^9 then
      if cs.all (fun s => accept s j) then beats j ds 41995410067 else true
    else true

end Giuga.AppendixC.Sieve
