"""Combine skipped-endpoint charges and the earlier methods."""
from resonance import *
def coeffs(A):
    a,b,d,V,C=A
    return tuple([a,b]+list(V)+list(C)+(4-len(C))*[0]+[d])
@cache
def screens(L):
    used=[]
    for u in (2,3,4):
        ar=[]
        for t in range(max(3,(L-2)//3+1),min(L+1,10)):
            for delta in (2,3,4,5):
                for A in tariffs(L,t,u,delta):
                    w=list(coeffs(A))
                    # Dominance for the same t,u only
                    v=tuple(w)
                    def le(a,b):return all(x*b[-1]<=y*a[-1] for x,y in zip(a[:-1],b[:-1]))
                    if any(k==t and le(r,v)for k,r in ar):continue
                    ar=[(k,r)for k,r in ar if k!=t or not le(v,r)]
                    ar.append((t,v))
        used.append((u,ar))
    return used
@lru_cache(50000)
def front(M,L,k,h,o):
    groups=[]
    for u,g in screens(L):
        c=[skipped(M,o,j)for j in range(2,6)]
        opts=[]
        for t,r in g:
            e=o*star(M,t,k)+(star(M,t,h)-star(M,t,k)if o else 0)
            v,b,a=r[-1],r[1],r[0]*e+sum(x*y for x,y in zip(r[-5:-1],c))
            C=list(r[2:-5])+[0]*3
            e1,e2,e3=C[:3]
            if len(C)>6:continue
            def le(x,y):return all(m*y[-1]<=n*x[-1]for m,n in zip(x[:-1],y[:-1]))
            y=(a,b,e1,e2,e3,v)
            if not any(le(x,y)for x in opts):
                opts=[x for x in opts if not le(y,x)]
                opts.append(y)
        groups.append((u,opts))
    return groups
def pulse(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    best=steep(B,G,limit,level,refined,dbg,early)
    L=B.lower()
    if not level or not 7<=L<=13 or (early is not None and best[0]<=early):return best
    X=Geometry(B,G,2)
    near=[X.near(i)for i in range(1,(L-2)//3+1)]
    i,j,k=(near+[0]*3)[:3]
    for u,opts in front(B.M,L,B.K,B.V,G.hi):
        y=shape(B,G,u)
        got=min((a+b*y+d*i+e*j+f*k)//v for a,b,d,e,f,v in opts)
        best=min(best,(got,u,'skipend'))
        if early is not None and best[0]<=early:break
    return best
verifier.estimate=pulse
if __name__=='__main__':
 args=[int(x)for x in sys.argv if x.isdigit()]
 if args:trial(*args)
 else:
    for L in range(7,13):
        print(L,[(u,len(a))for u,a in screens(L)],flush=True)
