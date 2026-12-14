"""Split the small and large numbers of k-members on the paired branch."""
from haw import *
import hickory
@cache
def crowded_total(n,k):
    j=k-1
    C=lambda q:q*(n-2)-comb(q,2)+trellis.direct(n,2,k+1,10)[q]
    terms=[j*C(j)-j*comb(j,2)+2*(C(1)-j)]
    for b in range(1,j):
        terms.append(b*C(k)-k*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))+C(1)-j)
    return max(terms)
def paired_test(B,G,goal,level=2,limit=8,dbg=False):
    n=B.N;k=B.K;L=B.lower()
    if B.branch!=2 or not B.pair or B.H>k:return INF
    assert n==B.M and B.H==B.V==k and k in (7,8)
    X=Geometry(B,G,level)
    W=[0,X.near(1)]
    larger=(crowded_total(n,k)+W[1])//2
    region=tariff.projected(n,n,G)
    if not region:return -1
    adj=n-2*k-1
    fee=fee32.bill(n,8)
    d=directbase(B)-lantern.bounty(X)
    if L==8:
        # Price all larger rows at 32 with eleven units per single-label row.
        prices=[(32,32*(n-adj)+fee+11*W[1])]
    else:prices=[]
    paid=0;held=[]
    for i in range(7):
        small=(d+W[1])//2-adj-paid
        for q,val in prices:
            base=tariff.baseline(B,L,q,held)
            small=min(small,(4*((region[0]+val-base)//q+2)+1+B.budget4())//4+1)
        if dbg:print('junco',i,larger-paid-goal,small-goal,paid)
        if max(small,larger-paid)<=goal:return goal
        if i==6:break
        if len(W)==2:W.append(W[1]+X.near(2))
        extra=adj if larger-paid<=goal else 0
        vals=hickory.stepcosts(B,G,L,[(goal+extra+paid+1)*t-w-1 for t,w in enumerate(W,1)])
        if held:vals=[max(a,b)for a,b in zip(vals,held)]
        if vals==held:break
        held=vals;paid=sum(held)
    return INF
before_junco=stitch.price
def separate_pairs(B,G,goal,level=2,limit=8,dbg=False):
    val=before_junco(B,G,goal,level,limit,dbg)
    if val<=goal:return val
    return min(val,paired_test(B,G,goal,level,limit,dbg))
stitch.price=separate_pairs
