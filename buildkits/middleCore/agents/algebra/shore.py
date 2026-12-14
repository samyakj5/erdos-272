"""Extra missing pivot cells for repeated and opposed interior labels."""
from sprucebud import *
def side_extra(a,t,o,z,e,d,L,W,w):
    repeat=(W==(2*L-6)*d+2)
    strength=max(0,(L-2)*d+1-o)
    marks=[]
    for i in range(1,a):
        low=max(0,W-o)
        alt=strength
        if i<2*d and i>a-2*d and a<3*d:
            if a<2*d:
                alt=min(alt,a+t-3*d)
            elif d%2==0 and d<2*i<=3*d:
                alt=min(alt,a+t-i-3*d//2)
        final=2*d
        if a>=2*d:
            final=i+d//2 if d%2==0 and d<2*i<=3*d else d
        canlast=i<final and o>=(L-3)*d+1 and (a-final)*t<=e
        # p may be second in its core with exactly one predecessor inside J.
        # If that pair is covered, the label must be its midpoint. Otherwise
        # p lies strictly past the pivot and the opposite rectangle is absent.
        if i>a-2*d:
            pick=-1
            if d%2==0:
                pick=i+3*d//2-a
            top=i+d-1-a
            for h in range(top,0,-1):
                if max(1,a+h-d)*max(1,t-h)<=z:
                    pick=max(pick,d+h)
                    break
            if pick>=1:
                alt=min(alt,max((L-3)*d+1-o,t-pick))
        adj=0 if repeat else -d
        if not canlast and (e<(a-i)*t or W>o):
            low=max(low,t+adj-e//(a-i),alt)
        if low<=w-a and i*low<=z:
            cols=0 if canlast else min(t,max(0,t+adj-min(z//i,w-a)))
            marks.append((len(marks)+1,i,low,a-i,cols))
    return marks
@lru_cache(120000)
def reinforced(n,a,t,o,z,e,d,L,W,w):
    old=secure(n,a,t,o,z,e,d,L,W,w)
    if min(a,t)<=0:return old
    left=side_extra(a,t,o,z,e,d,L,W,w)
    right=side_extra(t,a,o,z,e,d,L,W,w)
    if len(left)>len(right):left,right=right,left
    best=len(right)
    for p,i,r,x,y in reversed(left):
        if p+len(right)<=best:break
        for q,j,s,v,u in reversed(right):
            if p+q<=best:break
            if i*r+j*s-min(i,s)*min(j,r)>z:continue
            if x*y+v*u-min(x,u)*min(y,v)>e:continue
            best=p+q;break
    return min(old,n+1-a-t+int(W<=o)+best)
crochet.single=reinforced
