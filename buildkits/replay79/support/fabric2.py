"""Finite primitive shapes and a weighted coloring bound on their intersections."""
from thread31 import prog,norm,private
from gridpaper import audit
from functools import cache
from math import comb
from fractions import Fraction
from collections import Counter
@cache
def data():
    cases={}
    def insert(K,L,V,p,q):
        P=norm(V)
        assert private(P)==p
        for Q in (P,tuple(P[-1]-x for x in reversed(P))):
            key=K,L,Q
            assert key not in cases or cases[key]==q-p
            cases[key]=q-p
    for K,L,q in [(7,4,21),(7,5,21),(8,6,32),(8,5,32),(9,7,42)]:
        for p,Y in audit(L,K-L,q):
            insert(K,L,tuple(range(1,L+1))+tuple(Y),p,q)
    for L,p in ((6,15),(7,21),(8,28),(9,28),(10,28)):
        for y in tuple(-a for a in range(1,L))+tuple(Fraction(2*a+1,2) for a in range(1,L)):
            X=tuple(range(1,L+1))+(y,)
            r=private(norm(X))
            if r<p:insert(L+1,L,X,r,p)
    for L,q in [(8,42),(9,42)]:assert not audit(L,2,q)
    return cases
def bag(k,j):
    C={}
    for (K,L,Q),v in data().items():
        if K<k:continue
        if K>=9 and j<9:continue
        # For identical primitive shapes the cheaper rate is always valid if multiple AP decompositions arise.
        C[Q]=max(C.get(Q,0),v)
    return C
def bits(mask):
    while mask:
        p=mask&-mask;mask-=p;yield p.bit_length()-1
def pack(C,exact=False):
    P=sorted(((sum(1<<x for x in Q),v,Q[-1])for Q,v in C.items()),reverse=True)
    L=max(w for A,v,w in P)
    # Place the earliest starting member at zero. Later members have start at most L.
    rows=[(X<<s,v,s+w,i,s)for i,(X,v,w)in enumerate(P)for s in range(L+1)]
    order=sorted(range(len(rows)),key=lambda i:rows[i][1],reverse=True)
    adj={}
    def graph(i):
        if i in adj:return adj[i]
        X=rows[i][0]
        v=sum(1<<j for j,(Y,p,h,u,s) in enumerate(rows)if i!=j and prog(X&Y))
        adj[i]=v;return v
    @cache
    def greedy(mask):
        colors=[];v=0
        for i in sorted(bits(mask),key=lambda j:rows[j][1],reverse=True):
            for t,color in enumerate(colors):
                if (color>>i)&1==0:
                    colors[t]=color|graph(i);break
            else:
                colors.append(graph(i));v+=rows[i][1]
        return v
    def search(mask,weight,best):
        if not mask:return max(weight,best)
        if greedy(mask)+weight<=best:return best
        if not exact:return max(best,weight+greedy(mask))
        for i in sorted(bits(mask),key=lambda j:rows[j][1],reverse=True):
            mask^=1<<i
            best=search(mask&graph(i),weight+rows[i][1],best)
            if weight+greedy(mask)<=best:break
        return best
    bounds=[0]
    for b in range(1,2*L+2):
        full=sum(1<<j for j,(Y,p,h,u,s) in enumerate(rows)if h<b)
        best=bounds[-1]
        for i in range(0,len(rows),L+1):
            if rows[i][2]>=b:continue
            full^=1<<i
            mask=full&graph(i)
            best=search(mask,rows[i][1],best)
        bounds.append(best)
    greedy.cache_clear()
    return bounds
def price(n,res):
    return sum(res[min((n-1)//g+1,len(res)-1)]for g in range(1,n))
if __name__=='__main__':
    import sys
    exact='--exact' in sys.argv
    for k,j in ((8,8),(9,9),(7,8),(8,9),(7,9)):
        C=bag(k,j)
        print('support',k,j,len(C),max(t[-1] for t in C),flush=True)
        R=pack(C,exact)
        print(k,j,R,flush=True)
        print('totals',[(n,price(n,R))for n in (80,95,104,115)],flush=True)
