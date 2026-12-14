"""Explore the short-avoider bound at individual boards. No proof by sampling.

Examples
    python3 probe_lower.py 200 350 650
    python3 probe_lower.py 200 --dense --top 5
    python3 probe_lower.py 200 --case 10 11 .08 .5 .75 0

The six case parameters are the second-largest and largest avoider thresholds
k,h, ordinary interval deficit delta, then fractions from 0 to 1 for the
exterior width o, actual uncovered edges z, and pivot displacement a.
By default cases use h in [k,floor(.08 n)]. Set --h to select one value.

For a new inequality, pass extra(B,G,base) to probe() or edit extra below.
It returns a triple (new upper count, parameter t, method name). For example,
try small-fringe or ray improvements by overriding Geometry.step or Rays.refined
in lower.py. The same bounds are used in verify_lower.py and the certificate.
"""
from lower import *
from math import sqrt
from argparse import ArgumentParser
from collections import namedtuple

Profile=namedtuple('Profile','excess ratio n k h delta exterior edges pivot o z e a t method rooted count room')

def extra(B,G,base):
    """Optional new inequality for this experiment.

    B.through=False counts crooked rows of size >= k.
    B.through=True  counts crooked rows avoiding the hardest point.
    G.lo, G.lz, G.le, G.la give the exact four geometric parameters.
    """
    return base

def makegeo(n,delta,exterior,edges,pivot):
    D=min((n+1)**2,round(4*delta*n*n))
    maxo=n+1-ceilroot(max(0,(n+1)**2-D))
    o=min(n-3,int(exterior*maxo))
    d=o*(2*n+2-o)
    width=n+1-o
    a=min(width-2,int(pivot*isqrt(D-d)))
    a=max(width%2,a-(width-a)%2)
    A=(width-a)//2
    T=(width+a)//2
    total=max(3,(D-d-a*a)//4)
    if total>=A*T:return None
    z=min((A-1)*(T-1),round(edges*(total-3)))
    e=total-z
    return Geo(d+a*a+4*total,o,o,z,z,e,e,a,a)

def case(n,k,h,delta,exterior,edges,pivot,extra=extra,dbg=False,limit=8,refined=True):
    assert 2<=k<=h<=2*n//25
    G=makegeo(n,delta,exterior,edges,pivot)
    if G is None:return None
    best=None
    for rooted in (False,True):
        B=Band(n,n,k,k,h,h,rooted)
        if dbg:print(B,G,'room', (B.budget4()+G.D)//4)
        base=estimate(B,G,dbg=dbg,limit=limit,refined=refined)
        count,t,method=min(base,extra(B,G,base))
        room=(B.budget4()+G.D)//4
        margin=count-room
        p=Profile(margin,round(margin/n**2,7),n,k,h,delta,exterior,edges,pivot,
                  G.lo,G.lz,G.le,G.la,t,method,rooted,count,room)
        if best is None or p<best:best=p
    return best

def probe(n,ks=None,hs=None,deltas=None,ofs=None,zs=None,ps=None,dense=False,
          top=3,extra=extra,limit=8,refined=True):
    if deltas is None:
        deltas=(.005,.015,.03,.045,.06,.075,.09,.105,.12,.14,.16,.185,.21,.235)
    if ofs is None:ofs=(0,.25,.5,.75,1) if dense else (0,.5,1)
    if zs is None:zs=(1,.85,.65,.45,.25,0) if dense else (1,.7)
    if ps is None:ps=(0,.35,.7) if dense else (0,)
    z=2*n//25
    if ks is None:ks=range(max(2,int(.28*sqrt(n))),min(z,int(1.3*sqrt(n)))+1)
    out=[]
    for k in ks:
        hv=hs if hs is not None else sorted({k,min(k+1,z),min(2*k,z),z} if dense else {k,z})
        for h in hv:
            if not k<=h<=z:continue
            for d in deltas:
                for of in ofs:
                    for edge in zs:
                        for pf in ps:
                            if of==1 and (edge!=zs[0] or pf!=ps[0]):continue
                            hit=case(n,k,h,d,of,edge,pf,extra=extra,limit=limit,refined=refined)
                            if hit is not None:out.append(hit)
    return sorted(out,reverse=True)[:top]

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument('ns',nargs='+',type=int)
    p.add_argument('--case',type=float,nargs=6)
    p.add_argument('--top',type=int,default=1)
    p.add_argument('--dense',action='store_true')
    p.add_argument('--h',type=int,nargs='+')
    p.add_argument('--k',type=int,nargs='+')
    p.add_argument('--limit',type=int,default=8)
    p.add_argument('--old-rays',action='store_true')
    opts=p.parse_args()
    for n in opts.ns:
        if opts.case:
            k,h,*v=opts.case
            print(case(n,int(k),int(h),*v,dbg=True,limit=opts.limit,refined=not opts.old_rays))
        else:
            for row in probe(n,ks=opts.k,hs=opts.h,dense=opts.dense,top=opts.top,
                             limit=opts.limit,refined=not opts.old_rays):
                print(row,flush=True)
if __name__=='__main__':main()
