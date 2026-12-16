"""Extract the polynomial divisibility tables from the original verifier.

Run python3 generate_tables.py path/to/round-1/Giuga-740000/verify_740000.py
in the desired output directory. The supplied Python file is parsed as text.
Lean checks the generated data independently.
"""
from pathlib import Path
import ast, base64, hashlib, io, sys, zipfile

default_source = Path(__file__).resolve().parents[1] / 'round-1' / 'Giuga-740000' / 'verify_740000.py'
path = Path(sys.argv[1]) if len(sys.argv) > 1 else default_source
source = path.read_bytes()
if hashlib.sha256(source).hexdigest() != 'b80b170ebf166f0c37af63f421b72a3d65f22ddbe3eda41c2162010bb4ebd316':
    raise ValueError('Expected verify_740000.py from commit c380a2bc')
field, = [a for a in ast.parse(source).body if isinstance(a, ast.Assign)
          and isinstance(a.targets[0], ast.Name) and a.targets[0].id == 'EMBEDDED']
data = zipfile.ZipFile(io.BytesIO(base64.b64decode(ast.literal_eval(field.value))))

with open('Tables.lean', 'w', encoding='utf-8', newline='\n') as f:
    def emit(s): print(s,file=f)
    emit('''import Polynomial
import LogFloor

/-! Compact rule tables from the two attributed rule files in verify_740000.py.
Data by J. M. Grau Ribas and R. Sánchez Galán, CC BY 4.0,
https://doi.org/10.5281/zenodo.24840798. Only the triggers at most
740000 are needed. A zero multiplicity disables a trigger.
-/
namespace Giuga.Heights
open Giuga.Polynomial

private def unpack (w : Nat) : Rule :=
  let r := w % 1048576
  ⟨r, (w >>> 20) % 16, (w >>> 24) % 1048576, (w >>> 44) % 32,
    (w >>> 49) % 16, LogFloor.lowerLog r⟩

private def decode : Nat → Nat → List Rule
  | 0, _ => []
  | k+1, z => unpack z :: decode k (z >>> 56)
''')
    for i,name in enumerate(['rules_00.txt','rules_01.txt']):
        codes=[]
        for l in data.read(name).splitlines():
            r,b,q,e,t=map(int,l.split())
            if r>740000: b=0
            if q>740000: t=0
            if not (b or t): continue
            if not t: q=e=0
            assert 0<r<2**20 and b<16 and q<2**20 and e<32 and t<16
            codes.append(r + (b<<20) + (q<<24) + (e<<44) + (t<<49))
        chunks=[]
        for j in range(0,len(codes),256):
            c=codes[j:j+256]
            packed=sum(x<<(k*56) for k,x in enumerate(c))
            sym=f'chunk{i}_{j//256}'
            emit(f'private def {sym} : List Rule := decode {len(c)} 0x{packed:x}')
            chunks.append(sym)
        emit(f'def ws{i} : List Rule := ['+', '.join(chunks)+'].flatten')
    emit('end Giuga.Heights')

