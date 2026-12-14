"""Charging through nearest positions on both sides of the pivot."""
from center import *

@lru_cache(200000)
def bars(side,o,z,e):
    vals=[]
    for q in range(isqrt(e),side-isqrt(z)):
        w=q+1
        m=2*w-ceilroot(4*(w*w-e))
        f=m*w-m*m//4
        a=side-q
        R=o+2*a-ceilroot(4*(a*a-z))
        vals.append((m,R,e*R,(e-f)*R))
    return tuple(vals)
def across(X,t):
    B=X.B;G=X.G
    E=bars(min(X.A,X.T),G.hi,G.hz,G.he)
    if not E:return INF
    n=B.M;k=B.K
    unit=star(n,t,k)
    return star(n,t,B.V)+min(max(r,m*unit+s) for m,R,r,s in E)
def pivot(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    X=Geometry(B,G,level)
    best=(INF,0,'skip')
    w=0
    for t in range(1,min((B.lower()-2)//3+1,limit)+1):
        v=across(X,t)
        if v==INF:break
        if t>1:w+=X.near(t-1)
        best=min(best,((v+w)//t,t,'pivot'))
        if early is not None and best[0]<=early:return best
    return min(best,center(B,G,limit,level,refined,dbg,early))
verifier.estimate=pivot
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:survey(*args)
    else:
      for fn in ['pan.log','center7.log']:
       for line in open(fn):
        if 'Geo(' not in line:continue
        p=line.index(') ')+1;B=eval(line[:p]);i=line.index('Geo(');j=line.index(')',i)+1;G=eval(line[i:j])
        v,t,form=pivot(B,G)
        print(B.K,B.H,B.branch,B.pair,v-(B.budget4()+G.minimum(B.N))//4,t,form,G.he,G.hz)
