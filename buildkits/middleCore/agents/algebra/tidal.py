"""Share the exterior length across both sides of the pivot."""
from salt7 import *
def side_load(a,t,o,z,e,d,L,W,w):
    repeat=(W==(2*L-6)*d+2)
    marks=[]
    for i in range(1,a):
        low=max(0,W-o)
        if a>=2*d:final=i+d//2 if d%2==0 and d<2*i<=3*d else d
        else:final=2*d
        canlast=i<final and o>=(L-3)*d+1 and (a-final)*t<=e
        common=e>=(a-i)*t and W<=o
        load=0
        if not canlast and not common:
            limit=min(w-a,z//i)
            offered=[]
            # p first, right neighbor row may start at terminal position.
            offered.append((0,((2*L-3)if repeat else (L-2))*d+1))
            if i<2*d and i>a-2*d and a<3*d:
                # At least two predecessors, or the last predecessor outside J.
                later=(L-1)*d+1 if repeat else 1
                if a<2*d:
                    offered.append((a+t-3*d,later))
                elif d%2==0 and d<2*i<=3*d:
                    offered.append((a+t-i-3*d//2,later))
            if i>a-2*d:
                pick=-1
                if d%2==0:
                    pick=i+3*d//2-a
                for h in range(i+d-1-a,0,-1):
                    if max(1,a+h-d)*max(1,t-h)<=z:
                        pick=max(pick,d+h)
                        break
                if pick>=1:
                    offered.append((t-pick,((2*L-4)if repeat else (L-3))*d+1))
            eligible=[(r,v)for r,v in offered if max(r,v-o)<=limit]
            if not eligible:continue
            low=max(low,min(max(r,v-o)for r,v in eligible))
            load=min(v for r,v in eligible)
        adj=0 if repeat else -d
        if not canlast and not common:low=max(low,t+adj-e//(a-i))
        if low<=w-a and i*low<=z:
            cols=0 if canlast else min(t,max(0,t+adj-min(z//i,w-a)))
            marks.append((len(marks)+1,i,low,a-i,cols,load))
    return marks
@lru_cache(120000)
def shared(n,a,t,o,z,e,d,L,W,w):
    old=secure(n,a,t,o,z,e,d,L,W,w)
    if min(a,t)<=0:return old
    left=side_load(a,t,o,z,e,d,L,W,w)
    right=side_load(t,a,o,z,e,d,L,W,w)
    if len(left)>len(right):left,right,a,t=right,left,t,a
    best=len(right)
    for p,i,r,x,y,F in reversed(left):
        if p+len(right)<=best:break
        for q,j,s,v,u,H in reversed(right):
            if p+q<=best:break
            if i*r+j*s-min(i,s)*min(j,r)>z:continue
            if x*y+v*u-min(x,u)*min(y,v)>e:continue
            b=min(i,j)
            if F+H>o+min(z//b+b,min(w-a,z//i)+min(w-t,z//j)):continue
            best=p+q;break
    return min(old,n+1-a-t+int(W<=o)+best)
crochet.single=shared
