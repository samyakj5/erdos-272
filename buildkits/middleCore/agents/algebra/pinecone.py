"""Clipped pair costs on the measured family and an interval through a six-term core."""
from mapleleaf import *
@cache
def ordered5(n):
    C=lambda q:q*(n-2)-comb(q,2)+trellis.direct(n,2,7)[q]
    j=5;a=2
    vals=[b*C(8)-8*comb(b,2)+(j-b)*C(8-b)-(8-b)*(comb(j,2)-comb(b,2))+a*C(a)-a*a*(a+2*j-1)//2 for b in range(1,j)]
    return max(*vals,5*C(8)-80+C(2)-10+C(1)-6)
def limit6(X):
    a=min(X.A,X.T);q=X.mid;d=(X.B.N-1)//5
    o=X.G.hi;z=X.G.hz
    if a<=q+d or (a-q)*(a-d)<=z:return INF
    return max(2*q+1,o+4+max(z//(a-q-d),z//(a-q)+z//(a-d)))
def six(B,X,t,rho,s):
    v=payment(B,X,t,rho,s)
    if t==2 and B.K==B.H==8:
        u=ordered(B.N)+min(limit6(X),s)
        z=max(u,ordered5(B.N)+s)-2*gain(B)+3
        if rho>0:z-=rho+4
        v=min(v,z)
    return v
bud2.dense2=six
@cache
def directbase(B):
    n=B.N;k=B.K;L=B.lower();h=B.H
    rates=trellis.direct(n,2,L,10)
    assert all(b>=a-(L-4)for a,b in zip(rates,rates[1:]))
    C=lambda q:q*(n-2)-comb(q,2)+rates[q]
    r=k-int(h>k)
    def bounds(j,u,v):
        a=u-j;b=v-j
        return C(h)+(j-1)*C(r)-r*comb(j,2)+min(a*C(b)-b*a*(a+2*j-1)//2,b*C(a)-a*b*(b+2*j-1)//2)
    if B.branch==2:
        return bounds(k-1 if B.pair else 1,k,k)
    d=max(0,gain(B)-shortreserve(n,k))
    return max(
        max(bounds(j,k,k)for j in range(2,k-1))-2*gain(B),
        max(bounds(j,k-1,k)for j in range(1,k-1))-2*(gain(B)-1),
        max(bounds(j,k-2,k)for j in range(1,k-2))-2*d,
        max(bounds(j,k-1,k-1)for j in range(2,k-1))-2*max(d,shortgain(B)))
def clipscore(B,G,goal,level=2,dbg=False):
    X=Geometry(B,G,level);L=B.lower()
    one=X.near(1)
    v=(directbase(B)-lantern.bounty(X)+one)//2
    if v<=goal:return v
    W=[0,one]
    if L>=8:W.append(one+X.near(2))
    d=max(0,gain(B)-shortreserve(B.N,B.K))if B.branch==1 else 0
    held=0
    for i in range(7):
        vals=stepcosts(B,G,L,[(goal+d+held+1)*t-w-1 for t,w in enumerate(W,1)])
        b=sum(vals)
        if b<=held:break
        held=b
        if v-held<=goal:break
    if dbg:print('direct',v-goal,'held',held,'gap',v-held-goal)
    return max(v-held,goal)
earlierpine=stitch.price
def pinecost(B,G,goal,level=2,limit=8,dbg=False):
    value=earlierpine(B,G,goal,level,limit,dbg)
    if value<=goal:return value
    return min(value,clipscore(B,G,goal,level,dbg))
stitch.price=pinecost
