"""Independent audit of the enlarged allocation tables in Appendix A.

Run with CPython 3.11 and assertions enabled. Pass the GiugaLean folder.
Eligibility is reconstructed by factoring q-1 instead of replaying the
generator's progression search. Nothing is imported from the project.
"""
from pathlib import Path
from math import gcd,isqrt
from collections import defaultdict
import re,sys

L=10**12
B=368000
old=321053

def unpack(words,n,width):
    result=[]
    for i in range(n):
        result.append(words & ((1<<width)-1))
        words >>= width
    assert words==0
    return result

def decoded_list(s,name,width):
    m=re.search(r'^def '+name+r' (?:[^=]+)?= [\w.]+ (\d+) (0x[0-9a-f]+)$',s,re.M)
    return unpack(int(m[2],16),int(m[1]),width)

def decode_rows(s,regex,ref,width):
    bits=int(re.search(regex,s)[1],16)
    groups={}
    for p in ref:
        n=bits & ((1<<width)-1)
        bits>>=width
        groups[p]=unpack(bits & ((1<<(19*n))-1),n,19)
        bits>>=19*n
    assert bits==0
    return groups

def factors(x,spf):
    while x>1:
        p=spf[x]
        yield p
        while x%p==0:x//=p

def sizes(folder):
    assert __debug__
    ref=decoded_list((folder/'Reference.lean').read_text(encoding='utf8'),'primes',19)
    others=(folder/'AppendixAEnlargedData.lean').read_text(encoding='utf8')
    extra=decoded_list(others,'extra',19)
    base=decode_rows((folder/'Allocation.lean').read_text(encoding='utf8'),r'def rows : List Row := decodeRows primes (0x[0-9a-f]+)',ref,10)
    more=decode_rows(others,r'def groups := extend Critical.rows (0x[0-9a-f]+)',ref,8)
    costs=(folder/'AppendixAData.lean').read_text(encoding='utf8')
    # Smallest prime factors for factoring each eligible predecessor.
    spf=list(range(B+1))
    for p in range(isqrt(B),1,-1):
        for q in range(p*p,B+1,p):spf[q]=p
    # Greedy references are precisely the eligible primes which have
    # no earlier reference member dividing their predecessor.
    eligible=[q for q in range(17,B+1,2) if spf[q]==q and gcd(q-1,455)==1]
    reference={5,7,13}
    recipients=defaultdict(list)
    for q in eligible:
        parents=[p for p in factors(q-1,spf) if p in reference]
        if not parents:reference.add(q)
        else:
            p=min(parents,key=lambda p:(p==23,p))
            recipients[p].append(q)
            assert p<=old
    assert sorted(reference)==ref+extra
    assert (len(ref),len(extra))==(8135,1036)
    for p in ref:
        assert base[p]==[q for q in recipients[p] if q<=old]
        assert more[p]==[q for q in recipients[p] if q>old]
    print('Reference primes',len(ref),'additional sources',len(extra),'new assigned recipients',sum(map(len,more.values())))
    for b,k,reserve,n in ((334000,8146,17065904161620,281),(368000,8266,204459800493080,904)):
        def w(p): return max(0,(b*L-1)//p+1-L)
        capacity=sum(map(w,reference))
        assert capacity-(b-k)*L==reserve
        values=sorted(w(p)-sum(map(w,recipients[p])) for p in ref)
        assert values[0]>=0
        packed=decoded_list(costs,'costs'+str(b),48)
        assert len(packed)==n and values[:n]==packed and values[n-1]<values[n]
        assert sum(packed[:-1])<reserve<=sum(packed)
        print('Cutoff',b,'capacity',capacity,'reserve',reserve,'cost prefix',n,'maximum missing',n-1)
    print('Original and enlarged allocations, coverage, capacities and cost prefixes match.')

if __name__=='__main__':sizes(Path(sys.argv[1]))