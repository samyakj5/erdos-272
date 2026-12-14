"""Employ the overlap alternatives separately in the small k-member branch."""
from pinecone import *
@cache
def richbase(B):
    k=B.K;h=B.H;n=B.N;j=k-1
    L=k+1
    rates=trellis.direct(n,2,L,10)
    C=lambda x:x*(n-2)-comb(x,2)+rates[x]
    r=k-int(h>k)
    terms=[C(h)+(b-1)*C(r)-r*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))+C(1)-j for b in range(1,j)]
    if h==k:
        terms+=[j*C(j)-j*comb(j,2)+2*C(1),directbase(B)-2*max(0,n-2*k-1)]
    return max(terms)
def richclip(B,G,goal,level=2,limit=8,dbg=False):
    if B.branch==2 and B.pair:
        X=Geometry(B,G,level);L=B.lower()
        U=X.near(1)
        raw=(richbase(B)+U)//2
        if raw<=goal:return raw
        W=[0,U,U+X.near(2)]
        held=0
        for i in range(6):
            vals=stepcosts(B,G,L,[(goal+held+1)*t-w-1 for t,w in enumerate(W,1)])
            if sum(vals)<=held:break
            held=sum(vals)
            if raw-held<=goal:return goal
    return pinecost(B,G,goal,level,limit,dbg)
stitch.price=richclip
