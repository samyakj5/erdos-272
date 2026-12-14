"""Crossing slots after requiring a central hit on the opposite parity."""
from functools import lru_cache
from math import gcd

@lru_cache(300000)
def ratio(q,end,used,b,t,diff):
    # d in [q-w,q), odd, strictly after used. Opposite far y in [b,t].
    num=1;den=1
    for y in range(b,t+1):
        reach=set();atoms=0
        for d in range(q-1-diff,used,-1):
            if d%2==0:continue
            extra=0
            for k in range(1,min(7,end//d)+1):
                if k<=4 or not y%d and any(y//d%h==0 and k%h and k-k//h<=4 for h in range(2,6)):
                    reach.add(k*d);extra+=1
            atoms+=min(extra,4)
            v=min(len(reach),atoms)
            if v*den>num*(q-d):num=v;den=q-d
    return num-den,den

@lru_cache(300000)
def gain(a,b,z,Q,i,used,x,R):
    U=(a-Q)*(b-x-Q)
    money=z-(a-i)*x-U
    sides=((Q-i,a-i-1,0,Q+i,b+i-1-x),(Q+i,b+i-1-x,used,Q-i,a-i-1))
    extra=max(n*money//d for n,d in (ratio(*s,Q-R) for s in sides))
    return max(0,U-extra)
