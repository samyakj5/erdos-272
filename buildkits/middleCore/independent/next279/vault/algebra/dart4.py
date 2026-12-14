"""Upper-bound a maximum cover by pruning rows with a per-position dual price."""
from functools import cache
import dart2,dart3
def system(n,k,h,c):
 arr,base=dart2.bands(n,k,h,c)
 sets=[0]*n
 for j,E in enumerate(arr):
    for x in E:sets[x]|=1<<j
 seq=[]
 for v in sorted(set(sets),key=int.bit_count,reverse=True):
    if v and not any((v&w)==v for w in seq):seq.append(v)
 return arr,base,tuple(seq)
def verify(n,k,h,c,loss,limit=40000,dbg=False):
 arr,b,seq=system(n,k,h,c)
 # Show that any h points cover at most b-loss.
 left=limit
 def recurse(uncovered,cap,goal,seq):
    nonlocal left
    left-=1
    if left<0 or goal<0:return False
    if not cap or uncovered.bit_count()<=goal:return True
    weights=sorted(((v&uncovered).bit_count(),v)for v in seq)
    if sum(x for x,v in weights[-cap:])<=goal:return True
    if cap==1:return False
    w,u=weights[-1]
    if not recurse(uncovered&~u,cap-1,goal-w,tuple(v for p,v in weights[:-1] if p and v&uncovered&~u)):return False
    return recurse(uncovered,cap,goal,tuple(v for p,v in weights[:-1] if p))
 ok=recurse((1<<len(arr))-1,h,b-loss,seq)
 if dbg:print('proof',c,'sets',len(seq),'loss',loss,'nodes',limit-left,'ok',ok,flush=True)
 return ok
@cache
def loss(n,k,h):
    w=dart2.loss(n,k,h)
    if (n,k,h)!=(121,4,10):return w
    for t in (145,138,132,128,124,122):
        if all(dart2.hit(n,k,h,c,t)>=t or verify(n,k,h,c,t,66000) for c in range((n-1)//2,-1,-1)):return max(w,t)
    return w
if __name__=='__main__':
 for p in range(160,117,-5):verify(121,4,10,60,p,40000,True)
 print('best',loss(121,4,10))
