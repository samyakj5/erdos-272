"""For a global hull pivot and k=h=4. Subdivide missing central grids by full-J status."""
from pathlib import Path
from functools import lru_cache
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import beam245,pier262

@lru_cache(90000)
def price(n,A,T,Q,r,s,z,e,modes,k=4):
    return pier262.profile(n,4,k,A,T,Q,r,s,modes,z,e)[4]//4
def angular(n,A,T,Q,r,s,z,e,m,k,goal,high,refine,dbg=False):
    def finish(m,actual,bound,idx):
        if price(n,A,T,Q,r,s,z,e,actual,k)<=bound:return True
        while idx<len(m) and m[idx]>=0:idx+=1
        d=idx+2
        if idx==len(m) or d>refine:
            if dbg:print('miss262',n,A,T,Q,r,s,z,e,m,actual,price(n,A,T,Q,r,s,z,e,actual,k)-bound)
            return False
        return all(finish(m,actual[:idx]+(q,)+actual[idx+1:],bound,idx+1)for q in [-2,*range(d,2*d)])
    bound=goal-beam245.calc(n,4,4,A,T,Q,r,s,z,e,m,4)
    if price(n,A,T,Q,r,s,z,e,m,k)<=bound:return True
    d=len(m)+2
    if d>high:return finish(m,m,bound,0)
    return all(angular(n,A,T,Q,r,s,z,e,m+(v,),k,goal,high,refine,dbg)for v in range(-1,d))
def test(n,A,T,lz,z,e,goal,high=2,refine=3,k=4,dbg=False):
    assert __debug__ and 21<=n<=69 and A<=T and A+T<=n+1
    o=n+1-A-T
    if not A or z<0 or e<0 or A*T<=z+e or o>10 or 2*o>=n-o:return False
    for Q in range(A,0,-1):
        if (A-Q)*(T-Q)>z:break
        Z=min(z,(A-1)*(T-1)-(Q-1)**2)
        if Z<lz:continue
        if (Q-1)*Q<=e:return False
        for r in range(e//Q+1):
            for s in range((e-Q*r)//(Q-r)+1):
                if A==T and r>s:continue
                if max(r,s)>=Q-1:return False
                if not angular(n,A,T,Q,r,s,Z,e,(),k,goal,high,refine,dbg):return False
    return True
