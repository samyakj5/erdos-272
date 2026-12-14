"""Use private payments of linear short rows with the uniform shape book."""
from shore import *
import linear7,pinecone
oldclips=pinecone.clipscore
oldcredits=stitch.short_credits
@cache
def shortcredit(B):
    val=oldcredits(B)
    if B.branch==2 and not B.pair and B.K==7 and B.N<=91:
        val=max(val,tariff.reserve(B)-linear7.clique(B.N,7))
    return val
stitch.short_credits=shortcredit
def newprice(B,L,U,T,reserve,m=INF):
    for q,v in equalized(B,L,U,T,reserve,m):
        if B.branch==2 and B.K==7 and L==8:
            assert reserve==tariff.reserve(B)
            paid=shortcredit(B)
            w=((q-32)*(T-paid)+(q-10)*U+1)//2+fee32.bill(B.N,L)
            v=min(v,q*reserve-11*paid+w)
        yield q,v
lilac.prelaurel=newprice
sallow.prelaurel=newprice
def clip(B,G,goal,level=2,dbg=False):
    if B.branch!=2 or B.K!=7 or B.pair:return oldclips(B,G,goal,level,dbg)
    X=Geometry(B,G,level);L=B.lower();k=B.K
    rho=lantern.bounty(X)
    relief=0
    U=X.near(1)
    value=(directbase(B)-rho-2*int(rho>0)+U)//2-relief
    if value<=goal:return value
    W=[0,U,U+X.near(2)]
    held=0
    for _ in range(7):
        x=sum(pinecone.stepcosts(B,G,L,[(goal+relief+held+1)*t-w-1 for t,w in enumerate(W,1)]))
        if x<=held:break
        held=x
        if value-held<=goal:break
    return max(value-held,goal)
pinecone.clipscore=clip
