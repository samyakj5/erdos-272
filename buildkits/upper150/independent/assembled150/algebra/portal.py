"""Gate for exceptional rows whose labels enter a long actual interval."""
from tiny import *
from duels import dual
from sharper import *
from sharp import ecap
from slim import slim
from math import isqrt
import functools

@lru_cache(250000)
def cells(a,b,e):
    """An actual retained central interval of length <=R must be present."""
    if min(a,b)<=0 or a*b<=e:return INF
    if a>b:a,b=b,a
    j=isqrt(2*e)
    if j*(j+1)//2<=e:j+=1
    if j<=a:return j
    # T(j)-T(j-a) = ja - a(a-1)/2 for a<=j<=b
    v=(e+a*(a-1)//2)//a+1
    if v<=b:return v
    # For j>b, missing cells count T(a+b-j-1)
    lo,hi=b,a+b-1
    while hi-lo>1:
        r=(lo+hi)//2
        if (a+b-r)*(a+b-r-1)//2<a*b-e:hi=r
        else:lo=r
    return hi
def gates(L,s,d,v,w,a,b,e):
    if v<(L-s-2)*d+1 and w>=(s+2)*d:return 0
    if w<(s+2)*d:return INF
    if a>b:a,b=b,a
    # Exceptions with 2 or more points of the core inside.
    ref=0
    if L>=2*s+3 and not d%2:ref+=1
    if L>=2*s+3 and s>=2 and not d%3:ref+=1
    if s>3 or L<2*s+3:return INF
    exc=0
    if s==3 and d%5==0:pass
    if v>=(L-s-2)*d+1:
        t=(s+1)*d
        exc=d*ref*((min(a-t,b)<=0 or (a-t)*b<=e)+(min(b-t,a)<=0 or (b-t)*a<=e))
    if v<(L-2)*d+1:return exc
    def strip(j):
        if s==1:
            return 1+e//(a-j) if a>j and (a-j)*b>e else INF
        return cells(a-j,b,e)
    # core has at most one term inside; delete innermost term when the label is deep
    c=strip((s+1)*d//2)
    h=strip(d)
    return exc+min(c*(v//(L-1)),h*(v//(L-s-1)))

prior=Geometry.near
@lru_cache(maxsize=100000)
def recalc(N,M,k,G,s,debug=False):
    B=Improved(N,M,k,k,k,k)
    X=Geometry(B,G,2)
    o=G.hi;z=G.hz;u=isqrt(2*z)
    v=X.outside;a=X.A-u;b=X.T-u
    c=u0=0
    L=k-s
    for d in range(1,1+(M-1)//(L-1)):
        old=X.step(s,d)
        e0=min(ecap(N,M,s,k,d,G.D),active((k-2*s-3)*d+2,o,z,M))
        seed=opp(N,M,G,k,d) if (k-2)*d<M else 0
        m,S=dual(M,k,d,e0,seed) if s==2 else (seed if s==1 else old,s*old)
        lim=gates(L,s,d,v,N-v,a,b,G.he)
        part=INF
        if lim<min(old,m):
            part=slim(M,k,s,d,v)
            if s==2:
                ext,w=dual(M,k,d,v,seed)
                part=min(part,ext)
                S=min(S,w+s*lim)
            elif s==1:
                from walls import one
                part=min(part,one(M,k,d,v,v))
        new=min(old,m,part+lim)
        c+=new;u0+=min(S,s*new)
        if debug:print('d',d,'old',old,'e',e0,'ext',part,'gate',lim,'cap',m,'new',new)
    return c,u0
def portal(X,s):
    v=prior(X,s)
    if s!=2 or X.B.lower()<8 or X.level<2:return v
    k=X.B.lower()
    m,a=recalc(X.B.N,X.B.M,k,X.G,s)
    return min(v,m,(a+prior(X,1))//2)
Geometry.near=portal
if __name__=='__main__':
 args=[int(x)for x in sys.argv if x.isdigit()]
 if args:trial(*args)
 else:
  for line in open('sample160.log'):
    p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
    if B.lower()<8:continue
    X=Geometry(B,G,2)
    db='--dbg' in sys.argv and B.K==11 and B.H==11 and B.branch==1
    if db:recalc(B.N,B.M,B.lower(),G,2,True)
    p2=portal(X,2)
    v,t,form=steep(B,G)
    q=(B.budget4()+G.minimum(B.N))//4
    print(B.K,B.H,B.branch,'W1',prior(X,1),'W2',prior(X,2),p2,'margin',v-q,t,form)

