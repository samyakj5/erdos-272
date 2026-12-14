"""Carry the actual reserve into the primitive shape account for dense classes."""
from plum import *
import bud,bud2,walnut,stitch
from evergreen import inside
from functools import cache
def permit(B,X,L,W,upper,given,goal,dbg=False):
    if given or L!=8 or upper<=goal:return bud.separate(B,X,L,W,upper,given,goal,dbg)
    rho=lantern.bounty(X)
    c1=min(upper,min((walnut.other_short(B,t)-(B.N-2)-rho+w)//t for t,w in enumerate(W,1)))
    first=walnut.ordinary_subtract(B,X,L,W,c1,0,goal,dbg)
    s=walnut.short_limit(B,X)
    c2=min(upper,min((bud2.dense2(B,X,t,rho,s)+w)//t for t,w in enumerate(W,1)))
    second=walnut.ordinary_subtract(B,X,L,W,c2,gain(B)-s,goal,dbg)
    if dbg:print('linden',first-goal,second-goal,'s',s)
    if second>goal:
        n=B.N;G=X.G
        U=nr.inner_near(X,1)
        held=[]
        region=tariff.projected(n,n,G)
        if not region:return -1
        T=walnut.dense(B,2)-rho-s+3
        charges=list(stitch.rates(B,L,U,T,s))
        for i in range(6):
            val=min((4*((region[0]+v-11*(s-3)-tariff.baseline(B,L,q,held))//q+2)+1+B.budget4())//4+1 for q,v in charges)
            if dbg:print('lrate',i,val-goal,sum(held))
            second=min(second,max(goal,val))
            if i==5 or second<=goal:break
            allow=[(goal+gain(B)-s+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=stepcosts(B,G,L,allow)
            if held:vals=[max(a,b)for a,b in zip(vals,held)]
            if vals==held:break
            held=vals
    val=max(first,second)
    if val>goal:return min(val,bud.oldsplit(B,X,L,W,upper,given,goal,dbg))
    return val
walnut.separated=permit
walnut.prior.short_split=permit
