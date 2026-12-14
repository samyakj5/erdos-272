"""Class cover after deleting a support block, and disjoint extensions of size two."""
from garland2 import *
import gum
@cache
def repcount(n,k=8):
    assert k==8 and 80<=n
    def light(m):
        if m<k:return 0
        d=(m-2)//(k-3)
        h=min(k,d)
        no=max(min(gram(m,k),k*k*h),49*h-4)
        if d<=k:return no
        return max(no,25*d,5*k*k+(10+len(outside_pairs()))*(d-k))
    def candidate(s):
        m=n-4*s
        d=max(0,(m-2)//5)
        ordinary=light(m)
        if s:ordinary=min(ordinary,16*d)
        return 8*s+max((n-6)//2+ordinary,(n-5+1)//2+min(ordinary,9*d))
    return max(candidate(s) for s in range(n//4+1))
gum.mass=repcount
