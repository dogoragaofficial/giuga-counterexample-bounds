"""Rebuild every CRT residue from p mod p^2 and 1 mod ell.

Use Python 3.11 and gmpy2. Pass the original certificate directory as
the only argument. Reads embedded data without executing submitted code.
"""
import ast, base64, io, json, sys, zipfile
from math import prod
from pathlib import Path
from gmpy2 import mpz, invert

if not __debug__:
    raise SystemExit("Enable assertions")

def load_data(folder):
    source = (folder/'verify_740000.py').read_bytes()
    field, = [x for x in ast.parse(source).body if isinstance(x, ast.Assign)
              and isinstance(x.targets[0], ast.Name) and x.targets[0].id=='EMBEDDED']
    raw = base64.b64decode(ast.literal_eval(field.value))
    data = zipfile.ZipFile(io.BytesIO(raw))
    assert len(set(data.namelist())) == len(data.namelist()) == 7
    assert data.testzip() is None
    return data

def merge(x, y):
    a, d = x
    b, e = y
    z = a + d*((b-a)*invert(d, e) % e)
    assert z % d == a and z % e == b
    return z, d*e

def reduce_tree(xs):
    while len(xs)>1:
        xs = [merge(a,b) for a,b in zip(xs[::2],xs[1::2])] + (xs[-1:] if len(xs)%2 else [])
    return xs[0]

def direct_cf(x, y):
    peak = steps = 0
    while y:
        q, r = divmod(x, y)
        if q > peak:
            peak = q
        x, y = y, r
        steps += 1
    assert x == 1 and 4*(peak+1) < 2**32
    return steps, int(peak)

def reconstruct(spec, bit):
    C = [mpz(p) for p, mask in spec['black'].items() if mask & bit]
    layers = [mpz(r) for r, mask, _ in spec['white'].values() if mask & bit]
    ell = prod(layers)
    a, M = reduce_tree([(p,p*p) for p in C]+[(mpz(1),ell)])
    g = prod(C)
    c, rem = divmod(a, g)
    N = M//g
    assert rem == 0 and M == g*g*ell and N == g*ell and 0 < c < N
    return bit, len(C), len(layers), M.bit_length(), *direct_cf(N,c)

def run(folder):
    expected = [tuple(map(int,s.split()[1:])) for s in
                (folder/'expected.txt').read_text().splitlines() if s.strip().startswith('CRT ')]
    assert len(expected) == 30
    i = 0
    with load_data(folder) as data:
        for case in ('small','full','high'):
            spec=json.loads(data.read(case+'.json'))
            for k in range(10):
                row = reconstruct(spec, 1<<k)
                assert row == expected[i]
                print(case, *row, flush=True)
                i += 1
    print("All 30 direct reconstructions and unbatched Euclidean runs matched.")

if __name__ == '__main__':
    run(Path(sys.argv[1]))
