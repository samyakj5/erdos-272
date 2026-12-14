"""Sharper charges on exterior labels and broken pairs."""
from deep import *
import slices as prev
@cache
def edgefees(M,t):
    results=[0]
    for g in range(1,M):
        J=0
        for grp,bd,sz in plus.ideal_groups(g):
            a=t*bd-sz
            for h,p in grp:
                r=min(2*t,(M-1-g)//(g//h))
                a+=p*r-rebate(h,t,r)
            J=max(a,J)
        results.append(J+len(div[g]))
    return results
@cache
def diagonal(M,t,w):
    F=edgefees(M,t)
    vals=[]
    for m in range(2,2*t+12):
        total=high=0
        for j in range(1,w):
            total+=j*(F[w-j]-m)
            high=max(high,total)
        vals.append((m,high))
    return tuple(vals)
@lru_cache(40000)
def profiles(M,t,lo,hi):
    if hi<=1:return ((0,0),)
    terms=[diagonal(M,t,w)for w in range(max(2,lo),hi+1)]
    return tuple(max(row) for row in zip(*terms))
@lru_cache(50000)
def anchor(M,N,L,t,o,w,z,a):
    if z==0:return 0
    D=max(1,(w-1+a)//2,isqrt(z)+1)
    fee=min(x*z+y for x,y in profiles(M,t,N-o,w))
    base=D*z+z*z//D+z*(o-2)+fee
    cut=(M-1)//(L-1-t)-1
    side=max(1,N-o-cut-D)
    num=min(z,(z//side)**2)
    if side*side>z:num=min(num,(side-isqrt(side*side-z))**2)
    return min(z*star(M,t,1),base+num*cut)
def fast_anchor(B,G,t):
    return anchor(B.M,B.N,B.lower(),t,G.hi,B.M-G.lo,G.hz,G.ha)
prev.total_anchors=fast_anchor

@cache
def prices(L,t):
    points=[]
    for f in range(1,(L-2)//3+1):
        g=min(t,max(f,min((L-f)//2,L-2*f-1)))
        b=min(f,t)
        P=[]
        for e in range(f+1):
            for c in range(L-f+1):
                x=e+c
                h=max(0,(f-e)*(L-f-c-(f-e)-1))
                p=min(f-e,max(0,g-x))
                q=b*max(h,p*(L-x-1-p),max(0,b-x)*(L-1-b))+(g-b)*h
                P.append((e*g+c*b,q))
        points.append(P)
    f=(L-2)//3+1
    far=[]
    for b in range(f,t+1):
        far.append((b*b,0));far.append((0,b*b*(L-1-b)))
    if not far:far=[(t*t,0),(0,t*t*(L-1-t))]
    points.append(far)
    if t<f:points=points[:t-1]+[sum(points[t-1:],[])]
    # Tested multipliers only. No claim of optimality.
    terms=[]
    for y in range(2,L+4):
        for z in [1,2,3]:
            if z>=y or gcd(y,z)!=1:continue
            V=[min(y*a+z*b for a,b in row) for row in points]
            for i in range(len(V)-2,-1,-1):
                V[i]=min(V[i],V[i+1])
            if V[-1]>0:
                terms.append((y,z,tuple(V[i]-V[i-1]for i in range(1,len(V))),V[-1]))
    def dominates(a,b):
        return all(x*b[3]<=y*a[3]for x,y in zip((a[0],a[1],*a[2]),(b[0],b[1],*b[2])))
    chosen=[]
    for v in terms:
        if any(dominates(w,v) for w in chosen):continue
        chosen=[w for w in chosen if not dominates(v,w)]
        chosen.append(v)
    return chosen

def bridge(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    best=deep(B,G,limit,level,refined,dbg,early)
    if not level or (early is not None and best[0]<=early):return best
    M=B.M;k=B.K;L=B.lower();o=G.hi
    X=Geometry(B,G,2)
    near=[X.near(i)for i in range(1,(L-2)//3+1)]
    for t in range(2,min(L-2,6)+1):
        e=o*star(M,t,k)+(star(M,t,B.V)-star(M,t,k) if o else 0)
        u=fast_anchor(B,G,t)
        got=min((e*y+u*z+sum(c*w for c,w in zip(C,near)))//d for y,z,C,d in prices(L,t))
        best=min(best,(got,t,'bridge'))
        if early is not None and best[0]<=early:return best
    return best
verifier.estimate=bridge

if __name__=='__main__':
    args=[int(x)for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for line in open('sampledeep.log'):
            p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
            v,t,form=bridge(B,G)
            q=(B.budget4()+G.minimum(B.N))//4
            print(B.N,B.K,B.H,B.branch,c-q,v-q,form,t,ONE(B.N,B.M,B.lower(),G),flush=True)
