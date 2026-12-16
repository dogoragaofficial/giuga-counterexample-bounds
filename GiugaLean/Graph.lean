import Product
import Local
import LogFloor

namespace Giuga.Graph
open Giuga.Product

structure Vertex where
  p : Nat
  crt : Nat
  g₀ : Nat
  g₁ : Nat
  spare : Nat
  ids : List Nat
  deriving Inhabited

def lookupRow (rows : List Vertex) (p : Nat) : Vertex :=
  (rows.find? (fun v => v.p == p)).getD default

def weights (rows : List Vertex) (lookup : Nat → Edge) (size : Nat) : Weights where
  upper := Giuga.LogFloor.upperLog
  crt p := (lookupRow rows p).crt
  g₀ p := (lookupRow rows p).g₀
  g₁ p := (lookupRow rows p).g₁
  spare p := (lookupRow rows p).spare
  pool := rows.map Vertex.p
  edges := (List.range size).map lookup

structure Checked (d : Design) (w : Weights) : Prop where
  cover : ∀ {n S}, Giuga.Local.Factors n S → Giuga.Interval.Core S → ∀ p ∈ S, p ≤ 740000 → p ∈ w.pool
  edges : ∀ e ∈ w.edges, e.valid
  upper : ∀ p ∈ w.pool, p^D ≤ 2^(w.upper p)
  vertex : ∀ p ∈ w.pool,
    2 * (recip p + d.coeff * w.upper p) ≤
    2 * (d.alpha * w.g₀ p + d.beta * w.g₁ p + 2 * d.mu * w.crt p) +
    w.spare p + incident w.edges p
  budget : 2 * d.cost + total w.pool w.spare + total w.edges Edge.price ≤ d.numerator

/-- 16-bit edge indices, least significant first. -/
def decodeIds : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % 65536) :: decodeIds n (z >>> 16)

/-- A 64-bit CRT credit, two 48-bit unscaled polynomial credits, a 96-bit
residual, a 16-bit degree and a list of 16-bit incident edge indices. -/
def decodeRows : List Nat → Nat → List Vertex
  | [], _ => []
  | p :: ps, z =>
    let k := (z >>> 256) % 65536
    let row : Vertex := ⟨p, z % 2^64, ((z >>> 64) % 2^48)*1023*10000, ((z >>> 112) % 2^48)*1023*10000,
        (z >>> 160) % 2^96, decodeIds k (z >>> 272)⟩
    row :: decodeRows ps (z >>> (272 + 16 * k))

/-- Each edge consists of two 20-bit prime endpoints and a 96-bit price. -/
def decodeEdges : Nat → Nat → List Edge
  | 0, _ => []
  | n+1, z =>
    ⟨z % 2^20, (z >>> 20) % 2^20, (z >>> 40) % 2^96⟩ :: decodeEdges n (z >>> 136)

def getEdge (es : Array Edge) (i : Nat) : Edge :=
  es[i]?.getD ⟨0,0,0⟩

end Giuga.Graph
