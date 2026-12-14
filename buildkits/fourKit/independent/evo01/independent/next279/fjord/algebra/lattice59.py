"""For each fixed step, jointly count long and short intervals through a grid pivot."""
from lattice58 import *
@lru_cache(6000)
def around(n,L,h,c,f):
    cap=0; data=[]
    for d in range(2,(n-1)//(L-1)+1):
        l=c//d; r=(n-1-c)//d
        v=(n-1)//d+1; w=l+r+1
        base=long(v,h)
        cap+=long(v,L)-base
        if w<L:continue
        pivot=[-base]*w
        items=[]
        for i in range(w-L+1):
            for j in range(i+L-1,w):
                if j-i+1<h and (i>l or j<l or c+(j-l)*d<f):continue
                for t in range(i,j+1):pivot[t]+=1
                if i<=l<=j:
                    items.append((i,j,payline(n,c,d,l-i,j-l)))
        assert max(pivot)+base<=long(v,L)
        if max(pivot)>0:
            data.append((pivot,[(i,j,p)for i,j,p in items if max(pivot[i:j+1])>0]))
    return cap,data
def affordable(current,W,v):
    for x,a in W:
        s=current[x];b=max(a,v[x])
        if b>len(s):continue
        if b==0:return False
        if any(z<t for t,z in enumerate(sorted([*s,b]),1)):return False
    return True
@lru_cache(12000)
def joint59(n,L,h,c,f,o,z,goal,dbg=False):
    cap,data=around(n,L,h,c,f)
    if cap<goal:return False
    v=rates(n,c,o,z,h)
    left=cap-goal
    items=[(i,a,b,W)for i,(pivot,Q)in enumerate(data)for a,b,W in Q]
    best=cap-sum(max(pivot)for pivot,Q in data)
    if best>=goal:return True
    for mode in (0,1,2,3,4,5):
        if mode==0:items.sort(key=lambda a:(len(a[3]),a[0]))
        if mode==1:items.sort(key=lambda a:(sum(1/(max(x,v[b])+1)for b,x in a[3]),a[0]))
        if mode==2:items.sort(key=lambda a:(-a[0],-len(a[3])))
        if mode==3:items.sort(key=lambda a:(a[0],-len(a[3])))
        if mode==4:items.sort(key=lambda a:(sum(v[b]==0 for b,x in a[3]),len(a[3]),-a[0]))
        if mode==5:items.sort(key=lambda a:(-len(a[3]),-a[0]))
        pv=[p[:]for p,Q in data]
        current=[[]for _ in range(n)]
        for i,a,b,W in items:
            if max(pv[i][a:b+1])<=0:continue
            if affordable(current,W,v):
                for t in range(a,b+1):pv[i][t]-=1
                for x,a0 in W:current[x].append(max(v[x],a0))
        best=max(best,cap-sum(max(0,max(p))for p in pv))
        if best>=goal:return True
    if dbg:print('high',n,h,c,'cap',cap,'best',best,'goal',goal)
    return False
