"""Regenerate the four packed star blocks and their combined certificate.
Run from GiugaLean in a disposable copy. The Lean proof checks the output.
"""
from pathlib import Path
from io import StringIO
import re, generate_other as g
D=(5,7,13,17,19)
g.LIMIT=1600000
g.prices={p:max(0,(10**12+p-1)//p-31250*(p.bit_length()-1))
          for p in g.odd_primes() if p in D or
          (p >= 23 and all((p-1)%r for r in D))}
stars=dict(list(g.stars(D,(3,)))[5:])
def slack(a):
    return g.prices[a]-sum(g.prices[b] for b in stars[a])
rank=sorted((a for a in stars if a < 16000),key=lambda a:-slack(a))[:390]
assert [(p,slack(p)) for p in rank]==[tuple(map(int,t)) for t in re.findall(
    r'\((\d+), (\d+)\)',Path('AppendixCScanData.lean').read_text(encoding="utf-8"))]
front=[(p,stars.pop(p)) for p in rank]
back=list(stars.items())
def pack(rs):
    z=m=b=0
    for p,ls in reversed(rs):
        assert len(ls)<4096
        b+=g.prices[p]
        m|=1<<(p//2)
        for q in reversed(ls):
            z=(z<<20)+q//2
            m|=1<<(q//2)
        z=(z<<32)+(len(ls)<<20)+p//2
    return z,m,b
out=StringIO()
def emit(x=''): print(x,file=out)
emit("""import AppendixCSieveCoverage
import AppendixCScanData

/-!
Kernel certificates for the static stars of Appendix C.1.

The 390 rows matching solo are packed first. Each remaining center is
charged in full. An odd p occupies bit p/2. The center and leaf half-
indices have 20 bits each, and a 12-bit leaf count follows the center.
Each chunk checks the decoded mask, all star inequalities and the total
cost. Chunks in the first part also check every advertised saving.
The optional generator is generate_packing.py.
-/
namespace Giuga.AppendixC.Sieve.Packing
set_option exponentiation.threshold 1000000
set_option maxHeartbeats 60000000
set_option maxRecDepth 32000
set_option Elab.async false
""")
masks=[]
pieces=[]
proof=''
total=mask=start=0
for fst,rows in [(True,front),(False,back)]:
    for rs in g.chunks(rows,limit=2800):
        i=len(masks)
        z,m,b=pack(rs)
        total+=b
        mask|=m
        masks.append('m'+str(i))
        emit(f'-- {len(rs)} stars covering {sum(1+len(ls) for p,ls in rs)} vertices.')
        emit(f'private def r{i} := decodeRows {len(rs)} {z:#x}')
        emit(f'def m{i} : Nat := {m:#x}')
        if fst:
            emit(f'def d{i} : Discounts := (solo.drop {start}).take {len(rs)}')
            start+=len(rs)
            emit(f'theorem c{i} : Good m{i} {b} d{i} :=')
            emit(f'  Good.full (ss := r{i}) (by decide +kernel) (by decide +kernel)')
            emit(f'    (by decide +kernel) (by decide +kernel)')
            pieces.append('d'+str(i))
        else:
            emit(f'theorem c{i} : Good m{i} {b} [] :=')
            emit(f'  Good.tail (ss := r{i}) (by decide +kernel) (by decide +kernel) (by decide +kernel)')
            pieces.append('([] : Discounts)')
        emit()
        proof=f'Good.join ({proof}) c{i}' if proof else 'c0'
assert start==390 and total==486292112175 and mask.bit_count()==61560
emit(f'def mask : Nat := {mask:#x}')
emit('theorem certified : Good mask 486292112175 solo := by')
emit(f'  have h := {proof}')
emit('  have hm : mask = '+' ||| '.join(masks)+' := by decide +kernel')
joined=pieces[0]
for piece in pieces[1:]: joined='('+joined+' ++ '+piece+')'
emit('  have hd : solo = '+joined+' := by decide +kernel')
emit('  rw [hm, hd]')
emit('  exact h')
emit()
emit('theorem covered : covers mask = true := by decide +kernel')
emit()
emit('end Giuga.AppendixC.Sieve.Packing')
emit()
emit('#print axioms Giuga.AppendixC.Sieve.Packing.certified')
emit('#print axioms Giuga.AppendixC.Sieve.Packing.covered')

# Separate modules bound peak memory during elaboration. Their public
# interface is a mask, a deduction list where applicable and a Good proof.
source=out.getvalue()
head=source[:source.index('-- 3 stars')]
blocks=source[len(head):source.index('def mask : Nat')]
chunks=re.split(r'(?m)(?=^-- [0-9]+ stars)',blocks)
chunks=[c for c in chunks if c.strip()]
assert len(chunks)==23
imports=[]
for letter,lo,hi in [('A',0,7),('B',7,13),('C',13,18),('D',18,23)]:
    name='AppendixCPacking'+letter
    imports.append('import '+name)
    body=head+''.join(chunks[lo:hi])+'end Giuga.AppendixC.Sieve.Packing\n'
    Path(name+'.lean').write_text(body,encoding='utf-8',newline='\n')
main='\n'.join(imports)+'\n\n'+head[head.index('/-!'):]+source[source.index('def mask : Nat'):]
Path('AppendixCSieveData.lean').write_text(main,encoding='utf-8',newline='\n')
print(f'{len(chunks)} blocks, {mask.bit_count()} vertices, total {total}')
