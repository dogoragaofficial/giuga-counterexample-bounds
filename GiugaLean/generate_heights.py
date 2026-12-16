"""Extract the two degree-ten polynomials from the original verifier.

Run python3 generate_heights.py path/to/round-1/Giuga-740000/verify_740000.py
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

def nat(z):
    # Balanced shifts keep the cost of parsing the million-bit integers modest.
    if z.bit_length() <= 16384:
        return '0x%x'%z
    shift=(z.bit_length()+1)//2
    return '(('+nat(z>>shift)+' <<< '+str(shift)+') + '+nat(z&((1<<shift)-1))+')'

def sint(z):
    return ('-' if z<0 else '')+'Int.ofNat '+nat(abs(z))

with open('Heights.lean', 'w', encoding='utf-8', newline='\n') as f:
    def emit(s): print(s,file=f)
    emit('''import Polynomial

/-! Exact coefficients of the two tables in verify_740000.py.
Data by J. M. Grau Ribas and R. Sánchez Galán, CC BY 4.0,
https://doi.org/10.5281/zenodo.24840798. The generator expands
hexadecimal data into balanced natural-number expressions.
-/
namespace Giuga.Heights
open Giuga.Polynomial
set_option exponentiation.threshold 3000000
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192

theorem lower : (2:Nat)^216985 ≤ 10^65319 := by decide +kernel
''')
    for i,(name,H,m) in enumerate([('polynomial_00.hex',2312805,2000081),('size_rebalanced_01.hex',2331733,2000029)]):
        zs=[int(c,16) for c in data.read(name).split()]
        emit(f'-- {name}')
        for j,c in enumerate(zs):
            emit(f'private def a{i}_{j} : Int := '+sint(c))
        emit(f'def F{i} : List Int := ['+', '.join(f'a{i}_{j}' for j in range(len(zs)))+']')
        emit(f'theorem length{i} : F{i}.length = 11 := by decide +kernel')
        emit(f'theorem mass{i} : mass F{i} (10^65319) < 2^{H} := by decide +kernel')
        emit(f'def rem{i} : List Int := '+str([z%m for z in zs]))
        emit(f'theorem reduced{i} : F{i}.map (fun c => c % {m}) = rem{i} := by decide +kernel')
    emit('end Giuga.Heights')

