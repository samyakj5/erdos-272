from math import gcd,lcm
from itertools import combinations
from functools import cache
@cache
def cap(L,f):
    U=lcm(*range(1,L));t=min(L,f+1)
    C={}
    for step in range(1,t):
        for a in range(step-t+1,t):
            if a in [0,step] or gcd(a,step)>1:continue
            x=a*U//step
            H=frozenset(b*U//step for b in range(min(0,a),max(step,a)+1) if b not in [0,a,step])
            C[x]=H
    blocks={frozenset()}
    for H in set(C.values()):
        blocks.update([s|H for s in blocks if len(s|H)<=f-2])
    @cache
    def aligned(I,B):
        J=set(U*i for i in I)
        occupied={0,U**2,*[U*b for b in B]}
        best=min(1,len(I))
        seen=set()
        for a,b in combinations(sorted(J),2):
            for h in range(1,L):
                d=(b-a)//h
                for t in range(L-h):
                    c=a-t*d
                    if (c,d)in seen:continue
                    seen.add((c,d))
                    W={c+x*d for x in range(L)}
                    if not W & occupied and c-d not in occupied and c+L*d not in occupied:
                        best=max(best,len(J&W))
        return best
    result=[]
    for m in range(f-1):
        mx=0;ex=None
        for B in blocks:
            if sum(0<x<U for x in B)>m or sum(x<0 or x>U for x in B)>f-2-m:continue
            I=[x for x,H in C.items() if x not in B and H<=B]
            if len(I)>mx:mx=max(mx,aligned(tuple(I),B))
        result.append(min(L,mx))
    return tuple(result)
if __name__=='__main__':
 for L in range(6,11):
    f=12-L
    x=cap(L,f)
    print(L,f,x,sum((f-i-1)*(L-r)for i,r in enumerate(x)))
