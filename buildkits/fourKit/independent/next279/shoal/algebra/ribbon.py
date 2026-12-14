"""Uniformly charge roots in a central interval via other short central witnesses."""
from witnesshub import *
from rungs import rung
import rungs,march
if '--boost' in sys.argv:rungs.seat_slots=center.seat_slots
@dataclass(frozen=True)
class Thin(Slender):
    @lru_cache(9000)
    def budget4(self):
        p=super().budget4()
        if self.branch==2 and not self.pair and self.H>self.K:
            p+=4*max(0,(self.M-1)//(self.K-1)-self.V)
        return p
march.Slender=Thin
@lru_cache(150000)
def outer(M,o,z,R):
    d=R+1
    if d*d<=z:return ()
    # y_i is ith position from the opposite end; A_i >= d+i-1
    r=z//d
    v=0
    Z=interest(M,o+2*d-ceilroot(4*(d*d-z)),M-1-2*R)
    vals=[0]
    for i in range(1,31):
        u=d+i-1
        cut=r if u-d>=r else min(2*r,u+d-ceilroot(4*(u*d-z)))
        v+=o+cut
        vals.append(v+Z[i])
    return tuple(vals)
# For xi=v or v-1, loss by requiring a common subset among all central regular short members.
@lru_cache(180000)
def wide(N,M,L,width,j,b,hi):
    if b<2 or j<L:return 0
    return sanction(N,M,L,width,j,b,max(1,hi))
@lru_cache(16000)
def expense(k,V,M,b,t):
    return star(M,t,V)+(b-1)*star(M,t,k)-k*comb(b,2) if b else 0
def regioncost(M,k,V,t,j,C):
    return [expense(k,V,M,h,t)+(j-h)*C[j-h] for h in range(min(k,j)+1)]
@lru_cache(250000)
def sideMiss(a,b,z,e):
    # If all terms of some member are on the left, the first r rows by p are absent.
    if min(a,b)<=0:return 10**5
    r=min(a-1,(e+z)//b) if a>0 else 0
    if (e+z)//b>=a:return 10**5
    while r>0:
        u=b-z//(a+1-r)
        if u<=0 or u*r<=e:break
        r=e//u
    return r
@cache
def shortage(N,d,L,j,left,right):
    v=(N-1)//d+1
    a=left//d+1;b=right//d+1
    return tuple((s,max(0,min(s,v-s+1)-max(0,s-a)-max(0,s-b))) for s in range(L,min(j,v)+1))
@lru_cache(220000)
def coverTax(N,M,L,j,b,hi,left,right):
    recover=[0]*(max(1,hi)+1)
    lost=0
    left=max(-1,left);right=max(-1,right)
    for d in range(2,(N-1)//(L-1)+1):
        if left<d or right<d:
            if left//d+right//d+2<=L:break
        values=shortage(N,d,L,j,left,right)
        pay=sum(v for _,v in values)
        if pay==0:continue
        lost+=pay
        for u in range(b-1,min(j,hi//d+1)):
            recover[d*u]+=sum(min(v,max(0,s-u))for s,v in values)
    return lost-max(recover)

def attempt(B,G,goal,old,dbg=False,only=True):
    N=B.N;M=B.M;k=B.K;L=B.lower()
    X=Geometry(B,G,2);o=G.hi;z=G.hz;A=X.A;T=X.T
    tmax=(L-2)//3+1
    pay=[0]+list(accumulate(X.near(i)for i in range(1,tmax)))
    rank=rung(B,G)
    layer=old[0] if old[2] in ('center','discount','economy','field','pivot','skipend','seat','private') else INF
    layer=min(layer,min((B.cost(t)+pay[t-1])//t for t in range(1,tmax+1)))
    hires=min(rank[0],layer)
    if hires<=goal:return (hires,0)
    need=hires-goal
    best=(INF,0)
    start=isqrt(z)
    if start>=min(A,T):return best
    left=A-1-sideMiss(A,T,z,G.he)
    right=T-1-sideMiss(T,A,z,G.he)
    # For any fixed h, the bound is max(P(t)+ordinary witnesses), so precompute admitted residual costs.
    allowances=[max(t*(goal+1)-pay[t-1]-1-expense(k,B.V,M,h,t)for t in range(1,tmax+1))for h in range(k+1)]
    for inc in (0,3,7,11,16,21,26,32):
        R=start+inc
        if 2*R+L+1>M or R>=min(A,T):break
        C=outer(M,o,z,R)
        hi=M-G.lo-2*R-1
        def tax(L,j,b):
            w=coverTax(N,M,L,j,b,hi,left-R,right-R)
            return max(w,wide(N,M,L,o+2*R,j,b,hi)) if '--full' in sys.argv else w
        for j in range(L,min(24,hi+1)+1):
            h=0
            while h<=k and (j-h)*C[j-h]<=allowances[h]:h+=1
            if h<2:break
            if h>k:h=k+1
            # h first possible common size.
            u=layer-tax(L,j,h)
            if hires<layer:u=min(u,hires-tax(L+1,j,h))
            best=min(best,(u,R,j,h))
            if not dbg and best[0]<=goal:return best
    return best
def evaluate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if early is not None:
        early=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//6))//4)
    rank=rung(B,G,level,limit,dbg)
    if early is not None and rank[0]<=early:return rank
    old=launch(B,G,limit,level,refined,dbg,early)
    if not level or (early is not None and old[0]<=early):return min(old,rank)
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    if '--just' not in sys.argv and attempt(B,G,early,old)[0]<=early:return early,0,'bank'
    if '--spoke' in sys.argv:
        if combo(B,G,rank[0],early,B.lower()+1):return early,0,'deep'
    return min(old,rank)
verifier.estimate=evaluate
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
