"""Ordinary interval incidence pressure."""
from deep import *
from math import gcd
from collections import Counter
@cache
def nr(g):return 1+nr(g//pr[g][0]) if g>1 else 0
@cache
def widthc(g):
    return max(Counter(nr(d) for d in (1,*div[g])).values())-1
@cache
def excess(M,g):
    S=list(accumulate([0]+[widthc(gcd(g,i)) for i in range(1,M-g)]))
    m=[max(S[j+r]-S[j]for j in range(len(S)-r))for r in range(len(S))]
    return [max(m[i]+m[r-i]for i in range(r+1))for r in range(len(S))]
@cache
def rawI(M,o):
    vals=[]
    for g in range(1,M):
        z=excess(M,g)[min(o,M-1-g)]
        vals.extend([z,z])
    return [0]+list(accumulate(sorted(vals+[0]*M,reverse=True)))
@cache
def inside(M,t,r,s,o):
    return star(M,t,s-r)+r*o+rawI(M,o)[r]
@cache
def pressure(M,h,k,t,o,s,r,common=1,mode=0):
    # More than M−2 rows with ≥r positions inside and size ≤s
    A=star(M,t,k)
    B=star(M,t,h)
    Z=inside(M,t,r,s,o)
    p=0
    for e in range(r,s+1):
        x=s-e
        val=s*A-k*comb(s,2)+B-A
        loss=sorted(max(0,A-Z+r*x+(s-r-k)*(x+j)) for j in range(e))
        val-=sum(loss[:max(0,e-common)])
        p=max(p,val)
    return p
def data(B,G,maxs=12):
    M=B.M;k=B.K;h=B.V
    X=Geometry(B,G,2)
    L=B.lower();o=X.outside
    c=(G.minimum(B.N)+B.budget4())//4+1
    print('case',k,h,B.branch,'o',o,'target',c)
    w=0
    P=[L]*0
    for t in range(1,(L-2)//3+2):
        if t>1:w+=X.near(t-1)
        cost=t*c-w
        if cost<=0:continue
        result=[]
        for s in range(L,maxs+1):
            m=max((r for r in range(s+1)if pressure(M,h,k,t,o,s,r)>=cost),default=-1)
            result.append(s-m)
        print(' t',t,'cost',cost,'e',result,'J',rawI(M,o)[k])
if __name__=='__main__':
 for line in open('sampledeep.log'):
  p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
  if B.H>B.K:continue
  data(B,G)
