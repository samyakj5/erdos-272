"""Apply the grid loss also to numerical bounds that use no nonunit regular allowance."""
from flank import *
import flank
from tilt import pocket,adjcost
from field import raysweep
from pivot import across
from crevice import crevice
from bridge import fast_anchor,prices
from private import shape
from seated import rootplus

def independent(B,G,X,near,level,limit):
    M=B.M;N=B.N;k=B.K;L=B.lower();o=G.hi
    w=0;v=0
    base=crevice(B,G,level)[0]
    for t in range(1,len(near)+2):
        if t>1:w+=near[t-2];v+=(2*t-1)*near[t-2]
        base=min(base,(min(raysweep(X,t),across(X,t))+w)//t)
        ext=o*star(M,t,k)+(star(M,t,B.V)-star(M,t,k) if o else 0)
        base=min(base,(ext+G.hz*star(M,t,1)//(L-1-t)+v)//(t*t))
    for t in range(2,min(6,L-2)+1):
        ext=o*star(M,t,k)+(star(M,t,B.V)-star(M,t,k) if o else 0)
        edge=shape(B,G,t) if t<=3 else fast_anchor(B,G,t)
        base=min(base,min((ext*y+edge*z+sum(c*w for c,w in zip(C,near)))//d for y,z,C,d in prices(L,t)))
    if B.H>k:
        A=max(0,S.m(N)-G.D//4+3)
        U=Improved(N,M,k,k,B.H,B.V,True)
        Y=Geometry(U,G,level)
        u=rootplus(M,N,L-1,B.V,A,o,G.hz,M-G.lo,min(X.A,X.T))
        R=min(star(M,1,B.V),(star(M,2,B.V)+u)//2)
        off=[Y.near(i)for i in range(1,(B.H-2)//3+1)]
        for t in range(2,min(3,B.H-2)+1):
            base=min(base,R+pocket(U,G,t,off,o,True))
    return base

def reduced(B,G,goal,level=2,limit=8,dbg=False):
    if not level or B.K<7:return (INF,0,'reservoir')
    X=Geometry(B,G,level);L=B.lower()
    assert limit>=(L-2)//3+1
    near=[X.near(i)for i in range(1,(L-2)//3+1)]
    W=[0]+list(accumulate(near))
    u=independent(B,G,X,near,level,limit)
    c=min((B.cost(t)-center.bounty(X)+w)//t for t,w in enumerate(W,1))
    upper=min(u,c)
    if B.branch==1:
        price=gain(B)-B.K
        many=min((adjcost(B,t)+w)//t for t,w in enumerate(W,1))
        upper=min(upper,max(u-price,many))
    if dbg:print('raw',u-goal,'upper',upper-goal)
    def project(B,L,allow):return sum(stepcosts(B,G,L,allow))
    ar.gridloss=project
    try:
        value=ar.subtract(B,X,L,W,upper,0,goal,dbg)
    finally:ar.gridloss=cv.gridloss
    return value,L,'reservoir'
def flow(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=finish(B,G,limit,level,refined,dbg,early)
    if not level:return old
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    if old[0]<=goal:return old
    v=min(old,tariff.newer(B,G,goal,level,limit,dbg))
    if v[0]<=goal:return v
    w=min(v,reduced(B,G,goal,level,limit,dbg))
    if w[0]<=goal:return w
    return min(w,depthprice(B,G,goal,level,limit,dbg))
verifier.estimate=flow
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
