"""Private incidences at all broken pairs in the ordinary union."""
from pier import *
import arm_list,fabric2
@cache
def fees(q,p):
    cost={X:4*(q-v)for X,(f,v)in arm_list.DATA.items()if f==2 and v<q}
    # Two progressions of length five with intersection three.
    for j in range(3):
        Y=set(range(5))|set(range(-2*j,9-2*j,2))
        X=tuple(sorted(y-min(Y)for y in Y))
        assert len(X)==7
        cost[X]=max(cost.get(X,0),4*(q-10)-2*p,4*q-4*p)
    return fabric2.pack(cost)
@cache
def rates(n,q,p):
    return fabric2.price(n,fees(q,p))
@cache
def budgets(B,G):
    n=B.N;h=B.H;k=B.K
    o=G.hi;z=G.hz
    T=star(n,3,k)*o+(star(n,3,h)-star(n,3,k)if o else 0)
    Q=z*(n-G.lo-2)
    return Q,T
def rowprice(B,G,U,dbg=False):
    Q,T=budgets(B,G)
    best=INF
    for q,p in [(37,37),(35,35),(33,33),(32,30)]:
        base=min(4*19,40+p,3*p,32+2*p)
        cost=4*Q+p*T+(4*q-base)*U+rates(B.N,q,p)
        top=cost//(4*q)
        if dbg:print('dual',Q,T,U,q,p,rates(B.N,q,p),top)
        best=min(best,top)
    return best
def projected(B,G,goal,level=2,limit=8,dbg=False):
    prev=giant_clip(B,G,goal,level,limit,dbg)
    if prev<=goal or B.K not in (7,8) or B.branch!=1:return prev
    X=Geometry(B,G,level);U=X.near(1)
    raw=rowprice(B,G,U,dbg)
    held=0
    for i in range(8):
        if raw<=goal+held:return goal
        vals=pinecone.stepcosts(B,G,B.K,[goal+held,2*(goal+held+1)-U-1])
        v=sum(vals)
        if v<=held:break
        held=v
    if dbg:print('bay',raw,goal,held,raw-goal-held)
    if raw<=goal+held:return goal
    return prev
stitch.price=projected
