"""Charge intervals through the root and the avoider to the unspent fixed-pair slots."""
from functools import cache,lru_cache
from toll import groups
from dart3 import long
from tether9 import rates
from math import gcd
@cache
def cart(g):
 out=[]
 for grp,bd,sz in groups(g):
    den=[1]
    if grp:den.extend(u for u,d,ps in grp[0][1])
    q={h:sum(len(ps)==1 and u//h==ps[0]for u,d,ps in W)for h,W in grp}
    assert min(q.values(),default=1)>0
    out.append((tuple(den),q,sz-bd))
 return out
@cache
def cut(g,u,left,right):
 # c first, x second. left and right AVAILABLE extra length beyond the pair.
 out=[]
 for den,q,w in cart(g):
    if u not in den:continue
    w-=sum((qty-1)*(int(left>=g//h)+int(right>=g//h)) for h,qty in q.items())
    assert w>=0
    out.append((w,tuple(u//h for h in q if not u%h)))
 return out
@lru_cache(250000)
def floorcost(g,u,left,right,l,r):
 return min(w+l+r-sum((l>=x)+(r>=x)for x in hd)for w,hd in cut(g,u,left,right))
@cache
def payline(n,c,d,start,stop):
 # AP from c-start*d to c+stop*d
 out=[]
 for side,upl,vpr,back,front in [(-1,n-1-c,c,stop,start),(1,c,n-1-c,start,stop)]:
    for u in range(1,front+1):
        x=c+side*u*d
        penalty=floorcost(u*d,u,upl,vpr-u*d,back,front-u)
        assert penalty>=0
        out.append((x,penalty))
 return tuple(out)
@cache
def nominal(n,L,h,c,f):
 data=[];cap=0
 for d in range(2,(n-1)//(L-1)+1):
    l=c//d;r=(n-1-c)//d
    v=(n-1)//d+1;w=l+r+1
    cap+=long(v,L)-long(v,h)
    pen=long(v,h)-long(w,h)
    optic=[]
    for j in range(L-1,min(h-1,l+r+1)):
        for start in range(max(0,j-r),min(l,j)+1):
            if c+(j-start)*d<f:continue
            optic.append(payline(n,c,d,start,j-start))
    if len(optic)>pen:data.append((pen,optic))
 return cap,data
@lru_cache(30000)
def gain(n,L,h,c,f):
 if L>=h:return 0
 cap,data=nominal(n,L,h,c,f)
 # greedy filling. dual per pair, allocated by increasing scarcity.
 best=0
 for mode in range(3):
    items=sorted(((i,j,W)for i,(p,Q)in enumerate(data) for j,W in enumerate(Q)),key=lambda a:(len(a[2]),a[0]))
    if mode==1:items.reverse()
    if mode==2:items.sort(key=lambda a:sum(1/(x+1)for b,x in a[2]))
    base=[len(Q)-p for p,Q in data]
    current=[[] for _ in range(n)]
    for i,j,W in items:
        if base[i]<=0:continue
        ok=True
        for x,a in W:
            ss=sorted([*current[x],a])
            if any(b<t for t,b in enumerate(ss,1)):
                ok=False;break
        if ok:
            base[i]-=1
            for x,a in W:current[x].append(a)
    best=max(best,cap-sum(base))
 # constant fractional dual
 for step in [1,2,3,4,6,8,10,12,14,16]:
    v=0;cost=[[]for _ in range(n)]
    for p,Q in data:
        v+=max(0,(16-step)*len(Q)-16*p)
        for W in Q:
            for x,a in W:cost[x].append(a)
    pay=sorted((max([0]+[step*t-16*b for t,b in enumerate(sorted(s),1)]) for s in cost),reverse=True)
    best=max(best,cap-(v+sum(pay[:h]))//16)
 return best
@lru_cache(40000)
def joint(n,L,h,c,f,o,z,goal):
 cap,data=nominal(n,L,h,c,f)
 v=rates(n,c,o,z,h)
 # Use slack h*(n-2)-C(h). Truncate unknown partner positions by the h largest credits.
 left=cap-goal
 for mode in [0,1,2,3]:
    items=[(i,j,W)for i,(p,Q)in enumerate(data)for j,W in enumerate(Q)]
    if mode==0:items.sort(key=lambda a:(len(a[2]),a[0]))
    if mode==1:items.sort(key=lambda a:(-len(a[2]),-a[0]))
    if mode==2:items.sort(key=lambda a:sum(1/(max(x,v[b])+1)for b,x in a[2]))
    if mode==3:items.sort(key=lambda a:(sum(v[b]==0 for b,x in a[2]),len(a[2]),-a[0]))
    base=[len(Q)-p for p,Q in data]
    current=[[] for _ in range(n)]
    for i,j,W in items:
        if not base[i]:continue
        ok=True
        for x,a in W:
            if v[x]>=len(current[x])+1:continue
            ss=sorted([*current[x],max(v[x],a)])
            if any(b<t for t,b in enumerate(ss,1)):
                ok=False;break
        if ok:
            base[i]-=1
            for x,a in W:current[x].append(max(a,v[x]))
    if sum(base)<=left:return True
 return False

