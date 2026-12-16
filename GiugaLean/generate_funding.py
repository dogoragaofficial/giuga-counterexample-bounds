"""Generate FundingData.lean from the original two weighted congruence designs."""
from pathlib import Path
import ast, io, base64, json, zipfile, sys

here = Path(__file__).resolve().parent
path = Path(sys.argv[1]) if len(sys.argv)>1 else here.parent/'round-1'/'Giuga-740000'/'verify_740000.py'
embedded, = [v for v in ast.parse(path.read_bytes()).body
             if isinstance(v, ast.Assign) and isinstance(v.targets[0], ast.Name)
             and v.targets[0].id=='EMBEDDED']
archive = zipfile.ZipFile(io.BytesIO(base64.b64decode(ast.literal_eval(embedded.value))))

def pack(r,k,entries):
    assert 0<r<2**20 and 0<k<32 and len(entries)<16
    hd = r | (k<<20) | (len(entries)<<25)
    for i,(p,u) in enumerate(entries):
        assert 0<p<2**20 and 0<u<2**24
        hd |= (p | (u<<20)) << (29+i*44)
    return hd, 29+44*len(entries)

preamble = '''import Average
import LogFloor

/-! The two lists of weighted predecessor layers from verify_740000.py.
Data are packed in blocks of 128. Each layer has a 29-bit header
(base, exponent, number of shares) followed by 44 bits per share
(triggering prime, assigned coefficient), least significant first.
The verifier reconstructs system membership by divisibility from the
actual modulus, so the redundant membership mask is omitted. -/
namespace Giuga.Funding
open Giuga.Product Giuga.Average

def log (p : Nat) := Giuga.LogFloor.rawLower p

structure Pack where
  r : Nat
  k : Nat
  entries : List (Nat × Nat)

def Pack.layer (b : Pack) : Layer :=
  ⟨b.r, b.k, fun p => total b.entries (fun z => if z.1 = p then z.2 else 0)⟩

private def shares : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, z => (z % 1048576, (z >>> 20) % 16777216) :: shares n (z >>> 44)

private def unpack : Nat → Nat → List Pack
  | 0, _ => []
  | n+1, z =>
    let k := (z >>> 20) % 32
    let m := (z >>> 25) % 16
    ⟨z % 1048576, k, shares m (z >>> 29)⟩ :: unpack n (z >>> (29 + 44*m))
'''
out = [preamble]
for name in ['small','high']:
    spec=json.loads(archive.read(name+'.json'))
    data=[]
    for m,(r,mask,entries) in spec['white'].items():
        k=0
        while r**k<int(m): k+=1
        assert r**k==int(m)
        data.append((r,k,entries))
    data.sort(key=lambda t:(t[0],-t[1]))
    chunks=[]
    for i in range(0,len(data),128):
        items=data[i:i+128]
        z=0
        for item in reversed(items):
            v,bits=pack(*item)
            z=(z<<bits)|v
        nm=name+'Block'+str(i//128)
        out.append(f'private def {nm} : List Pack := unpack {len(items)} {hex(z)}')
        chunks.append(nm)
    out += [f'def {name}Packs : List Pack := [' + ', '.join(chunks) + '].flatten',
            f'def {name}Layers : List Layer := {name}Packs.map Pack.layer','']
out.append('end Giuga.Funding')
(here/'FundingData.lean').write_text('\n'.join(out)+'\n', encoding='utf-8', newline='\n')
