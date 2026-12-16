"""Generate the congruence rows from the pinned verify_740000.py data.
Use Python with gmpy2. This generator creates candidate numbers only.
SystemsProof.lean checks the candidates again without trusting the generator.
"""
from pathlib import Path
import sys, ast, io, base64, json, zipfile, math
from gmpy2 import mpz, invert
default_source = Path(__file__).resolve().parents[1] / 'round-1' / 'Giuga-740000' / 'verify_740000.py'
source = Path(sys.argv[1]) if len(sys.argv) > 1 else default_source
field, = [x for x in ast.parse(source.read_bytes()).body if isinstance(x, ast.Assign)
          and isinstance(x.targets[0], ast.Name) and x.targets[0].id=='EMBEDDED']
data=zipfile.ZipFile(io.BytesIO(base64.b64decode(ast.literal_eval(field.value))))
def hx(z):
 z=int(z)
 if z.bit_length() <= 8192: return hex(z)
 d=z.bit_length()//2
 return f'(({hx(z>>d)} <<< {d}) + {hx(z % (1<<d))})'
out="""import Average
/-! Mixed congruence systems for the two branches at 740000. -/
namespace Giuga.Systems
open Giuga.Average

def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, z => z % 1048576 :: unpack k (z >>> 20)

"""
for tag in ['small','high']:
 spec=json.loads(data.read(tag+'.json'))
 names=[]
 for i in range(10):
  j=1<<i
  C=sorted(int(p) for p,b in spec["black"].items() if b&j)
  g=math.prod(map(mpz,C))
  ell=math.prod(mpz(r) for r,b,_ in spec["white"].values() if b&j)
  delta=sum(g//p for p in C)
  h=invert(delta,g)
  e=invert(g,ell)
  c=h+g*((e-h)*e%ell)
  bits=(g*g*ell).bit_length()
  name=tag+str(i)
  names.append(name)
  z=0
  for p in reversed(C):z=(z<<20)+p
  out+=f'def {name} : Row :=\n  ⟨unpack {len(C)} {hx(z)},\n   {hx(ell)},\n   {hx(c)},\n   {j}, {bits}⟩\n\n'
 out+=f'def {tag}Rows : List Row := ['+', '.join(names)+']\n\n'
Path('Systems.lean').write_text(out+'end Giuga.Systems\n', encoding='utf-8', newline='\n')
