"""Enumerate the exact labels that occur with two core terms in a progression."""
from itertools import combinations
from functools import cache
from collections import Counter
from math import gcd,comb,lcm
def audit(L,f,price=0,dbg=False):
    U=lcm(*range(1,L))
    P=frozenset(U*i for i in range(1,L+1))
    @cache
    def step(a,b,c):
        g=gcd(a-b,a-c)
        left=min(a,b,c);right=max(a,b,c)
        if (right-left)//g>=L:return None
        A=frozenset(range(left,right+1,g))-P
        if len(A)>f or 0 in A or (L+1)*U in A:return None
        return A
    def extend(a,b,dim):
        for h in range(1,dim):
            if (a-b)%h:continue
            g=(b-a)//h
            for j in range(h-dim+1,dim):
                if j!=0 and j!=h:yield a+g*j
    cells={}
    for a,b in combinations(P,2):
        for y in extend(a,b,L):
            if y in P:continue
            H=step(a,b,y)
            if H:cells.setdefault(H,set()).add((a,b,y))
    parts={frozenset()}
    for H in cells:
        parts.update([S|H for S in parts if len(S|H)<=f])
    ext=Counter(len(Y)for Y in parts)
    @cache
    def useful(y):
        out={}
        dim=min(L,f+1)
        M=lcm(*range(1,dim))
        for i in P:
            for z in set(extend(M*y,M*i,dim)):
                if z%M==0 and z//M in P:continue
                g=gcd(M*y-z,M*i-z)
                left=min(M*y,z,M*i);right=max(M*y,z,M*i)
                W=frozenset(range(left,right+1,g))
                if len(W)>dim or any(M*h in W for h in P if h!=i):continue
                if 0 in W or M*(L+1)*U in W:continue
                out.setdefault(z,[]).append(W)
        return M,out
    def worst(Y):
        limits=Counter()
        for y in Y:
            M,v=useful(y)
            J={M*j for j in Y}
            for z,ws in v.items():
                if z in J:continue
                limits[z]+=sum(len(w-J)-1<=f-len(Y)for w in ws)
        return max(limits.values(),default=0)
    def overlong(W):
        for a,b in combinations(sorted(W),2):
            if all(a+i*(b-a) in W for i in range(2,L+1)):
                return True
        return False
    best=float('inf');cases=[];trials=0
    for Y in parts:
        m=len(Y)
        bill=f*comb(L,2)-sum(len(v)for H,v in cells.items()if H<=Y)
        if bill>=max(0,price) and bill>=best:continue
        for y,z in combinations(Y,2):
            for i in P:
                h=step(y,z,i)
                if h is None or len(h|Y)>f:bill+=1
        for y,z,i in combinations(Y,3):
            h=step(y,z,i)
            if h is None or len(h|Y)>f:bill+=1
        if bill>=max(0,price) and bill>=best:continue
        bill+=comb(f-m,2)*max(0,L-4)+max(0,f-m-1-m//2)
        if m<f:bill+=(f-m)*(m*L-worst(Y))
        if bill>=max(0,price) and bill>=best:continue
        if overlong(P|Y):continue
        trials+=1
        if bill<best:best=bill;eg=Y
        if bill<price:
            cases.append((bill,tuple(sorted(y/U for y in Y))))
    print(L,f,ext,best,sorted(y/U for y in eg),len(cases),sorted(cases)[:30],flush=True)
    return best



if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    import sys
    from pathlib import Path
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from inactive2 import cap
    for L in (6,7):
        f=12-L
        limits=cap(L,f)
        print(L,f,limits,flush=True)
        assert max(limits)<=4 and max(limits[:2])<=3
        assert audit(L,f,120)>=120
    print('Size 12 with longest core 6 or 7 at price 120 passed.')
