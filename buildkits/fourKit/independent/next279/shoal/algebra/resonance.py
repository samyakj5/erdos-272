"""Charges through exterior terms from the interior progression and its possible extensions."""
from plusfleet import *
from math import gcd
from functools import cache,lru_cache
def ceildiv(p,q):return (p+q-1)//q
def nongrid(K,x,w,p,delta):
    # For an exterior term not on the extended core (off/other).
    r=K-w;m=K-x
    return max(0,m-1),max(0,min(m-1,r-ceildiv(r,delta)+p))
@cache
def bills(L,t,u,delta):
    # Trade exterior root costs (t) for broken pairs (u).
    assert 2<=u<=L-2 and max(t,u)>(L-2)//3
    s=(L-2)//3
    allfee=[[]for i in range(max(t,u))]
    for f in range(1,max(t,u)+1):
        K=max(L,f+2)
        b=min(t,f);v=min(u,f)
        for x in range(K+1):
            m=K-x
            # q>0 implies m>=3.
            if f<=s:
                g=max(f,min((K-f)//2,K-2*f-1))
                for e in range(min(x,f)+1):
                    c=x-e;r=f-e
                    h=max(0,r*(K-f-c-r-1))
                    p=min(r,max(0,g-x))
                    q=max(h,p*(K-x-1-p),max(0,v-x)*(K-1-v),max(m-2,1))
                    allfee[f-1].append((e*min(t,g)+c*b,v*q+(min(u,g)-v)*h,0))
            else:
                q=max(1,m-2,max(0,v-x)*(K-1-v))
                allfee[f-1].append((x*b,v*q,0))
            if x<f:continue
            if m<2:
                allfee[f-1].append((x*b,0,0))
                continue
            for w in range(f,x+1):
                for p in range(w+1):
                    for j in ([2] if p>0 else range(2,delta+1)):
                        off,on=nongrid(K,x,w,p,j)
                        if w>f and min(off,on)>f and f<max(t,u):continue
                        pay=p*min(t,max(f,off))+(w-p)*min(t,max(f,on))+(x-w)*b
                        allfee[f-1].append((pay,0,0 if p or j==delta else j))
    def slim(A):
        out=[]
        for x,y,j in sorted(set(A)):
            if not any(a<=x and b<=y and (c==j or c==0)for a,b,c in out):out.append((x,y,j))
        return out
    return [slim(a) for a in allfee]
@cache
def tariffs(L,t,u,delta):
    V=[list(z) for z in bills(L,t,u,delta)];s=(L-2)//3
    for i in range(s+1,len(V)):V[s]+=V[i]
    V=V[:s+1]
    ret=[]
    for a in range(1,14):
        for b in range(1,min(7,a+1)):
            if gcd(a,b)>1:continue
            Z=[min(a*x+b*y for x,y,c in fee if not c)for fee in V]
            for i in reversed(range(len(Z)-1)):Z[i]=min(Z[i],Z[i+1])
            charge=tuple(max([0]+[v-a*x-b*y for v,f in zip(Z,V)for x,y,c in f if c==j])for j in range(2,delta))
            ret.append((a,b,Z[-1],tuple(y-x for x,y in zip(Z,Z[1:])),charge))
    return ret
@cache
def skipped(M,o,j):
    # Need at least two terms inside at distance >= j grid units, plus at least j more to the new term.
    r0=j+1
    cap=0
    for d in range(1,(M-1)//(2*j)+1):
        h=(M-1)//d+1
        cap+=min(2*(h-r0-j+1),o//d+2*j+2)
    return cap
def fees(M,L,o,t,u,delta):
    return tuple(skipped(M,o,j)for j in range(2,delta))
def score(B,G,t,u,delta=4,debug=False):
    L=B.lower();M=B.M;k=B.K;o=G.hi
    X=Geometry(B,G,2)
    near=[X.near(i) for i in range(1,(L-2)//3+1)]
    e=o*star(M,t,k)+(star(M,t,B.V)-star(M,t,k)if o else 0)
    q=shape(B,G,u)
    cap=fees(M,L,o,t,u,delta)
    def dot(x,y):return sum(i*j for i,j in zip(x,y))
    best=min(((a*e+b*q+dot(dz,near)+dot(c,cap))//h,(a,b,h,dz,c))for a,b,h,dz,c in tariffs(L,t,u,delta))
    if debug:print(t,u,o,e,q,near,cap,best)
    return best
if __name__=='__main__':
 for B,G,v in read('../checks/hunt1.log'):
    if B.N not in [160,195] or v[0]<0 or B.H>B.K:continue
    target=(B.budget4()+G.minimum(B.N))//4
    L=B.lower()
    best=min((score(B,G,t,u,delta)[0]-target,t,u,delta)for t in range(max(3,(L-2)//3+1),min(L,8))for u in (2,3,4)for delta in (2,3,4))
    print(B.N,B.K,B.branch,v[0],best,flush=True)
    score(B,G,*best[1:],True)
