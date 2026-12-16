"""Reproduce the worked graph example in Appendix B.2 with Python 3.11.

Run from the repository root or supply the GiugaLean directory as argument.
This checks one vertex from the packed data, not the global graph bound.
"""
import ast
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

src = Path(sys.argv[1]) if len(sys.argv) > 1 else Path("GiugaLean")


def decode(node):
    """Only parse integer literals, additions and shifts in a packed block."""
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return node.value
    if isinstance(node, ast.BinOp):
        if isinstance(node.op, ast.Add):
            return decode(node.left) + decode(node.right)
        if isinstance(node.op, ast.LShift):
            return decode(node.left) << decode(node.right)
    raise ValueError("unexpected data expression")


def packed(name, prefix):
    with (src / name).open(encoding="utf-8") as stream:
        line = next(s for s in stream if s.startswith(prefix))
    expr = line[len(prefix):].strip().replace("<<<", "<<")
    return decode(ast.parse(expr, mode="eval").body)


def normalized_square(grid):
    """Return e, lo, hi bounding 103^65536 by [lo, hi] * 2^e / grid."""
    e = 6
    lo = hi = 103 * grid // 64
    for step in range(16):
        lo, hi = lo * lo // grid, (hi * hi + grid - 1) // grid
        e *= 2
        if lo >= 2 * grid:
            lo, hi = lo // 2, (hi + 1) // 2
            e += 1
        assert grid <= lo <= hi < 2 * grid
        if step == 0 and grid == 10**6:
            assert (e, lo, hi) == (13, 1295043, 1295044)
    return e, lo, hi


pool = packed("Pool.lean", "def chunk0 : List Nat := decode 256 ")
assert (pool >> (14 * 20)) % 2**20 == 103
graph = "GraphSmallData.lean"
rows = packed(graph, "def rows0 := decodeRows Giuga.Pool.chunk0 ")
for _ in range(14):
    count = (rows >> 256) % 2**16
    rows >>= 272 + 16 * count
assert rows % 2**256 == 0                     # all credits and spare vanish
assert (rows >> 256) % 2**16 == 1             # one listed edge
assert (rows >> 272) % 2**16 == 0             # index zero

edges = packed(graph, "def edges0 := decodeEdges 256 ")
a, b = edges % 2**20, (edges >> 20) % 2**20
price = (edges >> 40) % 2**96
assert (a, b) == (17, 103) and b - 1 == 6 * a

assert normalized_square(10**6) == (438206, 1367143, 1421427)
assert normalized_square(2**80)[0] == 438206
assert (103**65536).bit_length() == 438207
D = 65536 * 1023 * 10000
U = 10**16 * D
u = 438207 * 1023 * 10000
f = (U + 102) // 103
assert f == 65090609708737864077669903 and 103 * f - U == 9
assert u == 4482857610000
assert 2 * (f + 81577077 * u) == price == 130181950814316590167279806
print("Appendix B.2 passed. Vertex 103 lists edge (17, 103), weight", price)
