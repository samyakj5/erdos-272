"""Sharp small-size private-triple prices and simultaneous exceptional supports."""
from paper31 import audit
from itertools import combinations
from functools import cache
from math import gcd,lcm
from collections import Counter
def private(X):
    X=set(X)
    return sum(any(h not in X for h in range(a+g,c,g)) for a,b,c in combinations(sorted(X),3)for g in [gcd(c-a,b-a)])
def norm(P):
    D=lcm(*(getattr(x,'denominator',1)for x in P))
    a=min(P);Q=tuple(sorted(int((x-a)*D) for x in P))
    assert gcd(*Q)==1
    assert private(Q)>0
    return Q
@cache
def exceptions(k,price,fee):
    assert k in (7,8)
    cases={}
    def add(V,loss):
        P=norm(V);R=tuple(P[-1]-x for x in reversed(P))
        assert len(V)==k and private(P)==loss
        for X in (P,R):
            assert X not in cases or cases[X]==price-loss
            cases[X]=price-loss
    for L in range(k-2,3,-1):
        if k==8 and price<=31 and L<6:continue
        if k==7 and price<=18 and L<5:continue
        for q,Y in audit(L,k-L,price):
            add(tuple(range(1,L+1))+tuple(Y),q)
    L=k-1
    disc=price-fee
    assert disc<=L*(L-1)//2
    for a in range(1,L):
        P=tuple(range(1,L+1))+(-a,)
        val=private(P)
        if val<disc:add(P,val+0);cases[norm(P)]-=fee;cases[norm(tuple(-i for i in P))]-=fee
    assert disc<=L*(L-1)//2-L//2
    return cases
@cache
def prog(v):
    if not v:return False
    a=v&-v
    v-=a
    if not v:return True
    b=v&-v
    d=(b//a).bit_length()-1
    while v:
        if v&b==0:return False
        v-=b;b<<=d
    return True
@cache
def board(n,k,q,f):
    data=exceptions(k,q,f)
    w=max(D[-1]for D in data)
    m=min(n,2*w+1)
    P=[(sum(1<<i for i in K)<<s,a) for K,a in data.items() for s in range(max(0,m-K[-1]))]
    V=[];W=[]
    for i,(X,wt)in enumerate(P):
        T=sum(1<<j for j,(Y,t) in enumerate(P)if i!=j and prog(X&Y))
        V.append(T);W.append(wt)
    return P,V,W
def score(M,W,V):
    while M:
        b=M&-M
        yield b.bit_length()-1
        M-=b
@cache
def bound(n,k,q,f):
    data=exceptions(k,q,f)
    w=max(D[-1]for D in data)
    if n>2*w+1:return bound(2*w+1,k,q,f)
    P,V,W=board(n,k,q,f)
    if not P:return 0
    order=sorted(range(len(P)),key=lambda i:(W[i],V[i].bit_count()),reverse=True)
    @cache
    def color(M):
        groups=[];val=0
        for i in order:
            if not (1<<i)&M:continue
            for j,g in enumerate(groups):
                if not g&(1<<i):
                    groups[j]|=V[i];break
            else:
                groups.append(V[i]);val+=W[i]
        return val
    @cache
    def cap(M):
        if not M:return 0
        if M.bit_count()<=3:
            return max(W[i]+cap(M&V[i])for i in score(M,W,V))
        return color(M)
    # Every clique has a first member in decreasing weight order.
    rem=(1<<len(V))-1
    mx=0
    for i in order:
        rem^=1<<i
        val=W[i]+cap(rem&V[i])
        mx=max(mx,val)
    # For small hulls, intersecting intervals fit at one anchor
    other=0
    for i in range(n):
        M=sum(1<<j for j,(X,t) in enumerate(P)if X.bit_length()>i and X&((1<<(i+1))-1))
        other=max(other,cap(M))
    return min(mx,other)
@cache
def total(n,k,q,f):
    return sum(bound((n-1)//g+1,k,q,f) for g in range(1,n))
if __name__=='__main__':
 for k,q,f in ((8,31,13),(8,31,17),(7,18,5)):
    print('support',k,q,f,len(exceptions(k,q,f)),max(t[-1]for t in exceptions(k,q,f)))
    for b in range(7,35):print(b,bound(b,k,q,f),end=', ')
    print()
    print('totals',[(n,total(n,k,q,f))for n in (80,95,104,115)])
