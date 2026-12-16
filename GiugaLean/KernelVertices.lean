import KernelVerticesSmall
import KernelVerticesHigh

/-!
The two graph checks below use the original packed vertex rows and the exact
array lookup from GraphChecks. Each half-block is evaluated by kernel reduction.
For the highest-degree vertices, the first block uses smaller pieces.
Rebuild the access and row files with generate_vertices.py.
-/
namespace Giuga.Strengthened
open Giuga.Product Giuga.Graph

theorem smallVertices : Small.rows.all (rowOK small Small.lookup Small.size) = true :=
  Giuga.VertexProof.SmallData.vertices

theorem highVertices : High.rows.all (rowOK high High.lookup High.size) = true :=
  Giuga.VertexProof.HighData.vertices

end Giuga.Strengthened

#print axioms Giuga.Strengthened.smallVertices
#print axioms Giuga.Strengthened.highVertices
