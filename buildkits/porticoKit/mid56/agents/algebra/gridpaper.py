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
    def counts(Y):
        candidates=Counter()
        for y in Y:
            M,v=useful(y)
            J={M*j for j in Y}
            for z,ws in v.items():
                if z in J:continue
                candidates[z]+=sum(len(w-J)-1<=f-len(Y)for w in ws)
        return candidates
    def overlong(W):
        return any(all(a+i*(b-a) in W for i in range(2,L+1)) for a,b in combinations(sorted(W),2))
    def true_bill(X):
        def private(a,b,c):
            g=gcd(b-a,c-b)
            return any(x not in X for x in range(a+g,c,g))
        return sum(private(a,b,c)for a,b,c in combinations(sorted(X),3))
    def inactive(r):
        return min(sum(max(0,L-2-j+i+int(j==i+1))for i,j in combinations(q,2) if j-i<=2)
                   for q in combinations(range(f),r))
    def exceptional(X,Q):
        if Q>=price:return
        unit=lcm(*range(1,min(L,f+1)))*U
        from fractions import Fraction
        Y=tuple(sorted(Fraction(x,unit) for x in X if x%unit!=0 or not 1<=x//unit<=L))
        mirror=tuple(sorted(L+1-x for x in Y))
        which=min(Y,mirror)
        cases.add((Q,which))
    cases=set();trials=0
    M=lcm(*range(1,min(L,f+1)))
    for Y in parts:
        m=len(Y);r=f-m
        bill=f*comb(L,2)-sum(len(v)for H,v in cells.items()if H<=Y)
        for y,z in combinations(Y,2):
            for i in P:
                h=step(y,z,i)
                if h is None or len(h|Y)>f:bill+=1
        for y,z,i in combinations(Y,3):
            h=step(y,z,i)
            if h is None or len(h|Y)>f:bill+=1
        bill+=inactive(r)
        if bill>=price or overlong(P|Y):continue
        C=counts(Y) if r else Counter()
        top=sorted(C.values(),reverse=True)
        bill+=r*m*L
        if bill-sum(top[:r])>=price:continue
        if r:
            assert bill-sum(top[:r-1])>=price
        for Z in combinations(C,r):
            if bill-sum(C[t]for t in Z)>=price:continue
            X=frozenset(M*t for t in P|Y)|frozenset(Z)
            assert len(X)==L+f
            if overlong(X):continue
            trials+=1
            exceptional(X,true_bill(X))
    print('Size',L+f,'core',L,'supports',len(parts),'completions checked',trials,len(cases),flush=True)
    return sorted(cases)


if __name__=='__main__':
    for L,f,q in [(6,2,31),(5,2,20),(5,3,33),(4,3,18),(4,4,33)]:
        try:p=audit(L,f,q)
        except AssertionError:print('more candidates',L,f,q);continue
        for i,(c,Y) in enumerate(p):
            if i<30:print(c,tuple(map(str,Y)))
