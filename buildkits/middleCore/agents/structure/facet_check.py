"""Finite upper bounds for the reciprocal crooked diagonal costs on a retained AP7."""
from zero18 import *
from fractions import Fraction as Rat
def bits(x):
    while x:
        b=x&-x
        yield b
        x^=b
def labels(H):
    l=lo(H); d=step(H)
    return [H^(1<<hi(H)),H^(1<<l),sum(1<<(l+d*i) for i in (0,2,4,6)),sum(1<<(l+d*i) for i in (0,3,6))]
def test_cost(H, verbose=False):
    D=labels(H)
    sub=(1<<n)-1-H
    B=list(bits(sub))
    exc=[[] for j in D]
    M=[{} for j in D]
    APX=[[a for a in A if a&H==P] for P in D]
    for j,P in enumerate(D):
        y=sub
        while y:
            Y=P|y
            y=(y-1)&sub
            if Y in A or diag[Y]>=1000 or Y in gap:continue
            g=comb(Y.bit_count()-1,2)-diag[Y]
            assert g>=1
            t=Y
            for a in APX[j]:
                if a&Y==a:t&=~a
            if not t:
                exc[j].append((Y,Rat(1,g)))
                continue
            w=Rat(1,g*t.bit_count())
            for b in bits(t):
                if b not in M[j]:M[j][b]={}
                M[j][b][Y]=w
    cost=sum(w for C in exc for x,w in C)
    if verbose:print('Empty-tail contribution',cost)
    for b in B:
        # At most one row on each facet can mark b. Simultaneous markers
        # from distinct facets must have AP intersections through b.
        opt=[{} for j in D]
        for i in range(4):
            grow={}
            for j in range(4):
                if j!=i:
                    p=D[i]&D[j]
                    cand=[a for a in A if a&b and a&H==p]
                    grow[j]=[a for a in cand if any(a&x==a for x in M[j].get(b,{}))]
            for x,w in M[i].get(b,{}).items():
                allowed=(1<<i)+sum(1<<j for j,C in grow.items() if any(x&a==a for a in C))
                opt[i][allowed]=max(opt[i].get(allowed,0),w)
        best=Rat(0)
        choices=0
        for Q in range(1,16):
            v=0
            for i in range(4):
                if Q>>i&1:
                    r=max((w for X,w in opt[i].items() if Q&X==Q),default=0)
                    if r==0:break
                    v+=r
            else:
                if v>best:best=v;choices=Q
        if verbose:print(lo(b),str(best),choices)
        cost+=best
    return cost
if __name__=='__main__':
    for H in sorted(A):
        if H.bit_count()==7 and H<=reverse(H):
            val=test_cost(H)
            print('H',H,'step',step(H),'upper',val)
            assert val<12
