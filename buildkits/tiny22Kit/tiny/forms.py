"""Independently enumerate every crooked 6- or 7-set with v<14,
and verify that every crooked 8-set has v>=14. Compare only translated shapes."""
from math import gcd
from itertools import combinations
from pathlib import Path
import hashlib
if not __debug__:raise RuntimeError()
root=Path(__file__).resolve().parent
def shapes(n=24):
    D={(i,j,k):sum(1<<p for p in range(i,k+1,gcd(j-i,k-i)))for i,j,k in combinations(range(n),3)}
    for h in (6,7,8):
        count=0
        minimum=99
        for R in combinations(range(1,n),h-1):
            X=(0,*R)
            if all(i*X[1]==x for i,x in enumerate(X)):continue
            m=sum(1<<i for i in X)
            count+=1
            loss=0
            for t in combinations(X,3):
                if D[t]&~m:loss+=1
                if loss>=14:break
            assert loss>=1
            minimum=min(minimum,loss)
            if loss<14:
                assert h in (6,7)
                yield m,loss
        print('DIRECT',h,count,'minimum (capped at 14)',minimum,flush=True)
def prepare():
    terms=list(shapes())
    target=root/'forms24.txt'
    target.write_text(''.join(str(m)+' '+str(v)+'\n'for m,v in terms))
    print(len(terms),hashlib.sha256(target.read_bytes()).hexdigest())
def terms(n):
    assert 22<=n<=24
    raw=(root/'forms24.txt').read_bytes()
    assert hashlib.sha256(raw).hexdigest()=='1425242176494e94fe362aefad976ae9eedff123b9107596692bc68b3d8506cd'
    terms=[]
    for s in raw.decode().splitlines():
        m,v=map(int,s.split())
        for i in range(n+1-m.bit_length()):
            terms.append(tuple(j for j in range(n)if m<<i>>j&1))
    terms.sort()
    assert len(set(terms))==len(terms)
    masks=[sum(1<<j for j in s) for s in terms]
    masks.extend(sum(1<<j for j in s) for s in combinations(range(n),5))
    keys={}
    # All long rows are mixed with the five-sets, in the order of their cores.
    for h in (5,6):
        for d in range(1,(n-1)//(h-2)+1):
            for x in range(n-(h-2)*d):
                C=sum(1<<(x+i*d) for i in range(h-1))
                for q in range(n):
                    if (C>>q)&1 or q in (x-d,x+(h-1)*d):continue
                    keys[C|1<<q]=(d,q%d,q,x)
    masks.sort(key=lambda m:keys.get(m,(n+1,0,0,0)))
    return masks
if __name__=='__main__':prepare()
