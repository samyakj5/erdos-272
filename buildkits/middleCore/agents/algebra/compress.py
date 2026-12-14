"""Interior unspanned triples plus clipped exterior anchor payment."""
from itertools import combinations
from fractions import Fraction
from math import gcd,lcm,comb
from functools import cache
from fabric2 import pack,price,private,norm
def supported(L):
    h=lcm(*range(1,L))
    P=frozenset(i*h for i in range(1,L+1))
    terms=set()
    for a,b in combinations(sorted(P),2):
        for j in range(1,L):
            if (b-a)%j:continue
            d=(b-a)//j
            for t in range(j-L+1,L):
                z=a+d*t
                if z in P:continue
                g=gcd(b-a,z-a)
                first=min(z,a);last=max(z,b)
                if last-first>g*(L-1):continue
                H=frozenset(range(first,last+1,g))-P
                if len(H)<=2 and 0 not in H and (L+1)*h not in H:terms.add(H)
    pairs={S|T for S in terms for T in terms if len(S|T)==2}
    for pair in sorted(tuple(sorted(H)) for H in pairs):
        yield norm([Fraction(u,h)for u in P|set(pair)])
@cache
def prices(P):
    X=set(P);g=dict.fromkeys(P,2)
    for x,y in combinations(P,2):
        d=y-x
        if x-d in X:continue
        w=[]
        while x in X:w.append(x);x+=d
        for z in w:g[z]=max(g[z],len(w))
    return g
@cache
def table(P,t):
    X=prices(P)
    n=len(P)
    return tuple((private(P[a:n-b]),sum(min(t,n-X[i])for i in P if i<P[a] or i>P[n-b-1]))
                 for s in range(1,4)for a in range(s+1)for b in [s-a])
def shapes(t=5,a=4,b=11,p=88):
    C={}
    for K in (8,9):
        for P in supported(K-2):
            if max(prices(P).values())>K-2:continue
            d=max(p-a*q-b*r for q,r in table(P,t))
            if d>0:C[P]=d
    return C
if __name__=='__main__':
    D=shapes()
    print('active exceptions',len(D),max([0]+[P[-1]for P in D]))
    if D:
        for P,v in sorted(D.items(),key=lambda y:-y[1])[:20]:print(v,P)
        R=pack(D)
        print('book',R)
        print('allowances',[(n,price(n,R))for n in (80,95,105,115)])
