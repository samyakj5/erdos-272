"""Rooted shallow first shortfall at t=2."""
from private import *
@cache
def low_steps(M):
    return [(1,*div[g])for g in range(1,M)]
def divisorprice(M,W,H,mins=1):
    best=sum(W)
    for lo in [mins,(2*mins+len(W))//3,(mins+2*len(W))//3]:
        if lo>=len(W):continue
        cap=sum(W[:lo])
        vals=[sum(W[d]for d in G if lo<=d<len(W)) for G in low_steps(M)]
        best=min(best,cap+sum(sorted(vals*2,reverse=True)[:H]))
    return best

@lru_cache(100000)
def rootcost(M,N,L,H,A,o,z,w):
    terms=[0]
    for d in range(1,(M-1)//(L-1)+1):
        b=S.bnd(M,d)
        W=L-1 if d==1 else min((L-3)*d+1,max((L-4)*d+2,N+1-(L-1)*d))
        if L<4:W=1
        W2=d*(2*L-6)+2
        s=M-w+separator(w,A,d)
        e=min(s,active(W,o,z,M),S.eligible(M,S.m(M)-A,W))
        e2=min(e,active(W2,o,z,M),S.eligible(M,S.m(M)-A,W2)) if b>=2*L-2 else 0
        terms.append(e+e2+(2 if L==3 and d%2==0 else 0))
    return divisorprice(M,terms,H)
def gate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=pinch(B,G,limit,level,refined,dbg,early)
    if B.H<=B.K or (early is not None and old[0]<=early):return old
    A=max(0,S.m(B.N)-G.D//4+3)
    uc=rootcost(B.M,B.N,B.lower()-1,B.V,A,G.hi,G.hz,B.M-G.lo)
    R=min(star(B.M,1,B.V),(star(B.M,2,B.V)+uc)//2)
    Y=Geometry(Improved(B.N,B.M,B.K,B.U,B.H,B.V,True),G,level)
    w=0
    for s in range(1,min((B.H-2)//3+1,limit)+1):
        if s>1:w+=Y.near(s-1)
        old=min(old,(R+(avoided(B,s)+w)//s,s,'gate'))
    return old
verifier.estimate=gate
if __name__=='__main__':
    for line in open('tinysample.log'):
        p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
        if B.N>150 or delta<=0:continue
        v,t,form=gate(B,G)
        q=(B.budget4()+G.minimum(B.N))//4
        print(B.N,B.K,B.H,B.branch,c-q,v-q,form,t,flush=True)
