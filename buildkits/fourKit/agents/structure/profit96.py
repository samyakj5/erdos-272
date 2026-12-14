from functools import lru_cache
from math import isqrt
@lru_cache(5000)
def benefit(o,m):
 if m<1:return 0
 # maximum sum of all positive P_i, given at most m groups.
 return max([o,m]+[a+(m-1)*min(a,(o-a)//2)for a in range(2,o+1)])
@lru_cache(50000)
def gain(o,e,Q,d,H):
 if not H or not o:return 0
 x=min(H,2*Q-3-d,Q-2+e//(Q-1)-d,Q-2+H//(Q-1))
 if H<=x:return H*o

 # Each diagonal attaining y groups forces y-1 groups on the previous one, etc.
 def eval(x):
    out=o*x
    for t in range(2,min(x,(isqrt(8*(H-x)+1)+1)//2)+1):
        y=(H-x)-t*(t-1)//2
        y=min(y,(x-t)*(t-1))
        h,r=divmod(y,t-1)
        val=sum(benefit(o,u)for u in range(1,t+1))+(x-t-h)*o+h*benefit(o,t)+benefit(o,r+1)-o
        out=max(out,val)
    return out
 return max(map(eval,range(1,x+1)))
