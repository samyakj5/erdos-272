"""Weighted anchoring by private positions inside one long ordinary interval."""
from clusters import *
import toll
from math import gcd
from functools import cache
from itertools import accumulate
DUNIT=120
@cache
def refine(k,t,p):
    a=k-1-t
    best=0
    for b in range(1,t+1):
        for x in range(b,k):
            w=max(k-x-1,p)
            best=max(best,b*(a+b-x)-t*(w-w//p))
    return best
@cache
def frac(k,t,d):
    return sum(refine(k,t,p) for p in pr[d])
@lru_cache(400)
def fees(M,k,t):
    a=k-1-t
    assert a>=t
    P=[]
    for g in range(1,M):
        for grp,bd,sz in toll.groups(g):
            c=bd*t*a-sz*t; duties=[g]
            for h,U in grp:
                if h==1:duties.extend(d for u,d,primes in U)
                r=min(2*t,(M-1-g)//(g//h))
                c+=sum(len(primes)==1 and u//h==primes[0] for u,d,primes in U)*r*a-t*rebate(h,t,r)
            c+=sum(frac(k,t,d) for d in duties)
            if c>0:P.append((c*DUNIT,duties,g))
    fee=[0]*M
    hmax=max(10,2*M//25)
    costs=[10**20]*(hmax+1)
    for rep in range(15):
        top={}
        for c,ds,g in P:
            amt=c-sum(fee[d] for d in ds)
            if amt>top.get(g,(0,))[0]:top[g]=(amt,ds)
        best=sorted([q for q in top.values() for _ in range(2)],reverse=True)
        c=2*sum(fee)
        for j in range(1,hmax+1):
            if j<=len(best):c+=best[j-1][0]
            costs[j]=min(costs[j],c//DUNIT)
        bonus=[-2]*M
        for v,ds in best[:k]:
            for d in ds:bonus[d]+=1
        for d in range(1,M):
            fee[d]=max(0,fee[d]+bonus[d]*DUNIT*t*a//(10+rep*2))
    return costs

@lru_cache(50000)
def exactcost(B,t,v):
    k=B.K;h=B.V;M=B.M;L=B.lower();a=L-1-t
    F=fees(M,L,t)
    X=t*(M-2)+(a-t)*v
    C=[q*X-t*comb(q,2)+F[q] for q in range(h+1)]
    def cross(j,u,w):
        x=u-j;y=w-j
        return C[h]+(j-1)*C[k]-t*k*comb(j,2)+min(x*C[y]-t*y*(comb(x,2)+j*x),y*C[x]-t*x*(comb(y,2)+j*y))
    if B.branch==2:
        val=max(cross(j,k,k) for j in (1,k-1))
        return val,val
    def price(s):return (a+t)*t*s
    base=max([cross(j,k,k)-price(gain(B)) for j in range(2,k-1)]
                  +[cross(j,k-1,k)-price(gain(B)-1) for j in range(1,k-1)]
                  +[cross(j,k-2,k) for j in range(1,k-2)]
                  +[cross(j,k-1,k-1)-price(shortgain(B)) for j in range(2,k-1)])
    terms=[cross(j,k,k) for j in range(3,k-2)]
    j=k-2
    small=[]
    for b in range(1,j):
        z=C[h]+(b-1)*C[k]-t*k*comb(b,2)+(j-b)*C[k-b]-t*(k-b)*(comb(j,2)-comb(b,2))
        terms.append(z+2*C[2]-2*t*(2*j+1))
        small.append(z+C[1]-t*j-price(shortgain(B)))
    for u in (k-2,k-1):
        for w in range(u,k):
            extra=((k-u)**2+(k-w)**2)*C[1]
            if u==k-2 and B.H<=k:terms.append(extra+min(u*C[w]-t*w*comb(u,2),w*C[u]-t*u*comb(w,2)))
            for j in (1,2):terms.append(extra+cross(j,u,w))
    small.append(max(terms)-price(gain(B)-k))
    small.extend(cross(j,k-2,k) for j in range(1,k-2))
    small.extend(cross(j,k-1,k-1)-price(shortgain(B)) for j in range(2,k-2))
    return min(base,max(small)),base

def engage(B,G,dbg=False):
    X=Geometry(B,G,2)
    Y=Geometry(replace(B,branch=2),G,2)
    M=B.M;k=B.K;L=B.lower()
    best=(10**9,0);best2=best
    U=U2=V=V2=wp=sp=0
    if k<7:return best,best
    rep=multi(X) if B.branch==1 else 0
    for t in range(1,(L-2)//3+2):
        if t>1:
            j=X.near(t-1);U+=j;U2+=(2*t-1)*j
            if B.branch==1:
                y=Y.near(t-1)
                z=min(j,y+rep+min(chosen_singles(M,k,t-1),triple_packing(M,k,t,0)))
                wp+=z;sp+=(2*t-1)*z
                V+=y;V2+=(2*t-1)*y
                s=min(wp,V+(t-1)*rep+triple_packing(M,k,t,1))
                r=min(sp,V2+(t*t-1)*rep+triple_packing(M,k,t,2))
        else:s=r=0
        a=L-1-t
        if a<t:continue
        if B.branch==2:s=U;r=U2
        v=G.hi
        tx=v*star(M,t,k)+(star(M,t,B.V)-star(M,t,k) if v else 0)
        edge=G.hz*star(M,t,1)*a//(L-2)
        cost,base=exactcost(B,t,v)
        got=(cost+a*U+U2+tx+edge)//((L-1)*t)
        low=(base+a*s+r+tx+edge)//((L-1)*t)
        if dbg:print(t,cost,base,a,U,U2,s,r,tx,edge,got,low,fees(M,L,t)[k])
        best=min(best,(got,t))
        best2=min(best2,(low,t))
    return best,best2
