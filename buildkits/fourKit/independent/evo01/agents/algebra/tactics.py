"""Charges through exterior terms from the interior progression and its possible extensions."""
from partners import *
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
                    allfee[f-1].append((e*min(t,g)+c*b,v*q+(min(u,g)-v)*h,0,0))
            else:
                q=max(1,m-2,max(0,v-x)*(K-1-v))
                allfee[f-1].append((x*b,v*q,0,0))
            if x<f:continue
            if m<2:
                allfee[f-1].append((x*b,0,0,0))
                continue
            for w in range(f,x+1):
                for p in range(w+1):
                    for j in (range(2,delta+1) if p==0 or (p==1 and f==2 and x==f) else [delta]):
                        mixed=(p==1 and f==2 and x==f)
                        off,on=nongrid(K,x,w,p,j if not p or mixed else 2)
                        if w>f and min(off,on)>f and f<max(t,u):continue
                        pay=p*min(t,max(f,off))+(w-p)*min(t,max(f,on))+(x-w)*b
                        allfee[f-1].append((pay,0,0 if j==delta else j+2 if p else j,x if x==f and x<=3 else 0))
    def slim(A):
        out=[]
        for x,y,j,r in sorted(set(A)):
            if not any(a<=x and b<=y and (c==j or c==0)and (d==r or d==0)for a,b,c,d in out):out.append((x,y,j,r))
        return out
    return [slim(a) for a in allfee]
@cache
def skipped(M,o,j,L):
    # Need at least two terms inside at distance >= j grid units, plus at least j more to the new term.
    r0=3
    cap=0
    for d in range(1,(M-1)//max(4,L-1)+1):
        h=(M-1)//d+1
        cap+=min(2*(h-r0-1),(o+2*d-2)//d,4 if j==2 else 8)
    return cap
@cache
def mixskip(M,o,j,L):
    return sum(min(o,2*j*d) for d in range(1,(M-1)//(L-2)+1))
@cache
def stars(r,d,v):
    if r!=2:return r*d*v
    return min(2*d*v,max(d*(3*v//2),(d+3)*v))
def orbit(w,o,L,r):
    D=(w-1)//(L-r-1)
    return sum(max((o*(D//d)+r-1)//r,stars(r,d,D//d)) for d in range(1,D+1))
@cache
def tariffs(L,t,u,delta):
    V=[list(z) for z in bills(L,t,u,delta)];s=(L-2)//3
    for i in range(s+1,len(V)):V[s]+=V[i]
    V=V[:s+1]
    ret=set()
    for a in range(1,23):
        for b in range(1,min(13,a+1)):
            if gcd(a,b)>1:continue
            for R in ((1,2,3),(1,2),(2,3),(2,),()):
                Z=[min(a*x+b*y for x,y,c,d in fee if not c and d not in R)for fee in V]
                for i in reversed(range(len(Z)-1)):Z[i]=min(Z[i],Z[i+1])
                if 2 in R and 1 in R:
                    free=[min(a*x+b*y for x,y,c,d in fee if not c and d==2)for fee in [V[1]]]
                    Z[0]=min(Z[0],min(a*x+b*y for x,y,c,d in V[0]if not c and d==1)+max(0,(Z[1]-free[0])//2))
                rates=[(v-a*x-b*y,c,d)for v,f in zip(Z,V)for x,y,c,d in f if c or d]
                charge=tuple(max([0]+[val for val,c,d in rates if d==r and not c])for r in (1,2,3))
                skip=tuple(max([0]+[val-(charge[d-1] if d else 0)for val,c,d in rates if c==j])for j in range(2,delta+2))
                ret.add((a,b,Z[-1],tuple(y-x for x,y in zip(Z,Z[1:])),skip,charge))
    return sorted(ret)
def score(B,G,t,u,delta=4,debug=False):
    L=B.lower();M=B.M;k=B.K;o=G.hi
    X=Geometry(B,G,2)
    near=[X.near(i) for i in range(1,(L-2)//3+1)]
    e=o*star(M,t,k)+(star(M,t,B.V)-star(M,t,k)if o else 0)
    q=shape(B,G,u)
    assert delta==4;cap=(skipped(M,o,2,L),skipped(M,o,3,L),mixskip(M,o,2,L),mixskip(M,o,3,L))
    obs=tuple(orbit(M-G.lo,o,L,r) for r in (1,2,3))
    def dot(x,y):return sum(i*j for i,j in zip(x,y))
    def orb(f):
        return min(dot(f,obs),max(2*f[0],f[1])*obs[1]+f[2]*obs[2])
    cost=frontier(B,o,t)
    best=min(((max(a*e-h*s for e,s in cost)+b*q+dot(dz,near)+(max(c[:2])-c[1])*cap[0]+c[1]*cap[1]+(max(c[2:])-c[3])*cap[2]+c[3]*cap[3]+orb(f))//h,(a,b,h,dz,c,f))for a,b,h,dz,c,f in tariffs(L,t,u,delta))
    if debug:print(t,u,o,e,q,near,cap,obs,best)
    return best
def cases():
    for line in open('../../independent/next279/checks/hunt2.log'):
        p=line.index(') (')+1;B=eval(line[:p]);delta,case,geo,c,G=eval(line[p+1:])
        if B.N>170 or delta<0:continue
        yield B,G
if __name__=='__main__':
 for B,G in cases():
    target=(B.budget4()+G.minimum(B.N))//4
    L=B.lower()
    best=min((score(B,G,t,u,delta)[0]-target,t,u,delta)for t in range(max(3,(L-2)//3+1),min(L,8))for u in (2,3,4)for delta in (4,))
    print(B.N,B.K,B.H,B.branch,best,flush=True)
    score(B,G,*best[1:],True)
