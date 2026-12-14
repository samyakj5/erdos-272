"""Exact budgets at prices 32 and 21 and capacities for each directed residue pair."""
from floodline import *
from floodline import choices as opts_for
import floodline
assert crochet.fee2.__module__=='rowan'
@lru_cache(50000)
def capacity(n,d,L,o,a,t,z,e,H):
    grid,opts=opts_for(n,d,L,o,a,t)
    acc=[[0]*d for i in range(o+1)]
    for r,start,finish,lo,hi,ext,inside in opts:
        mask=price_mask(a,t,d,start,finish,z,e)
        labs=((mask>>1)&~inside)<<o
        if mask&1:labs|=ext
        if labs:
            for i in range(lo,hi+1):acc[i][r]|=labs
    wh=pair=tri=many=0
    for i,lines in enumerate(acc):
        board=((1<<n)-1)<<(o-i)
        lines=[u&board for u in lines]
        incoming=[]
        for r,u in enumerate(lines):
            g=grid[r]
            hits=[v&g for q,v in enumerate(lines)if q!=r and v&g]
            best=max(map(int.bit_count,hits),default=0)
            incoming.append(max(2,best))
            if not u:continue
            ct=u.bit_count()
            pair=max(pair,ct+best)
            if len(hits)<2:continue
            # An off-centre label occurs on each of the other core residues.
            possible=min(H-1,len(hits))
            if ct+possible<=many:continue
            f=max((sum(1 for v in hits if v&(1<<j)) for j in range(r,n+o,d)),default=0)
            if f>=2:many=max(many,ct+min(H-1,f))
        tri=max(tri,sum(sorted(incoming,reverse=True)[:3]))
    return pair,tri,many
def fullcap(n,d,L,H,o,z,w,e,a,t,m,q):
    old=floodline.former(n,d,L,H,o,z,w,e,a,t,m,q)
    b=(n+d-1)//d
    if min(a,t)<=0 or n-o!=w or a+t-1!=w or d<2 or b>2*L-3:return old
    pair,tri,many=capacity(n,d,L,o,a,t,z,e,H)
    leaves=max(0,min(H-1,d-1,n-(L-1)*d-1))
    full=max(3,leaves)
    assert full==crochet.fee2(n,d,L,H,1,1,1,0,min(a,t),o,z,e,INF,n)[0]
    return min(old,max(0,max(min(m+1,pair),min(m+3,tri),2*H,many)-full))
undertow.fullcap=fullcap
import walnut
def pair_on_arm(s,d,l,x,y):
    # Positions of the progression from x through y.
    return min(l-1,(y-s)//d)-max(0,(x-s+d-1)//d)+1>=2
def hit(s,d,l,q):
    return max(0,(-q-s+d-1)//d)<=min(l-1,(q-s)//d)
@lru_cache(25000)
def bounds6(n,a,t,q):
    if q>=min(a,t):return n
    B=n+1-t;E=n+1-a
    def price(s,d,l):
        v=n-l
        if pair_on_arm(s,d,l,1-a,0):v=min(v,n-a+(3 if l==6 else 9))
        if pair_on_arm(s,d,l,0,t-1):v=min(v,n-t+(3 if l==6 else 9))
        return v
    def labels(s,d):
        if s<1-B or s+5*d>E-1 or 5*d>=n:return 1
        if not hit(s,d,6,q):return 2*q+1
        return max(1,price(s,d,6))
    top=max(16,2*q+1)
    for d in range(1,(n-1)//4+1):
        for s in range(1-B,E-4*d):
            left=labels(s-d,d)
            right=labels(s,d)
            top=max(top,1+right)
            if 6*d>=n:left,right=1,max(left,right)
            m=(n-7+left+right)//2
            if m<=top:continue
            if not hit(s-d,d,7,q):continue
            top=max(top,min(m,price(s,d,5)))
    return top
origshort=walnut.short_limit
def limitedshort(B,X):
    old=origshort(B,X)
    if B.K==B.H==8 and old>16:
        return min(old,bounds6(B.N,X.A,X.T,X.mid))
    return old
walnut.short_limit=limitedshort
