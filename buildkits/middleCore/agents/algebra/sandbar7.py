"""At k=h=7 split the many shorter members of minimum five according to a four-term common progression."""
from port import *
import windward
prior=windward.alternatives
@cache
def prices5(n):
    rate=trellis.direct(n,2,7,10)
    C=lambda q:q*(n-2)-comb(q,2)+rate[q]
    def hit(j):return j*C(7)-7*comb(j,2)
    def prod(j,a,b):
        return min(a*C(b)-b*(a*j+comb(a,2)), b*C(a)-a*(b*j+comb(b,2)))
    def partial(j,w,b):
        return hit(b)+(j-b)*C(w-b)-(w-b)*(comb(j,2)-comb(b,2))
    easy=max(hit(j)+prod(j,5-j,6-j)for j in (2,3))
    easy=max(easy,*(partial(4,6,b)+prod(4,1,2) for b in (2,3)))
    fixed1=hit(4)+prod(4,1,2)
    fixed2=hit(4)+prod(4,1,1)
    long=max(partial(5,7,b)for b in range(1,5))
    return easy,fixed1,fixed2,long
def split(B,X):
    for i,c,g,f in prior(B,X):
        if B.H!=7 or i!=3 or not f:
            yield i,c,g,f
            continue
        n=B.N;G=gain(B)
        easy,fixed1,fixed2,long=prices5(n)
        yield i,min(c,easy),g,f
        # at least one pair with four common terms P, all shorter members contain P.
        g4=max(g,G-(n-3))
        yield i,min(c,max(fixed2,fixed1-max(0,G-g4-4))),g4,f
        g5=max(g,G-(five_labels(B,X)+1))
        yield i,min(c,long-max(0,G-g5-3)),g5,f
windward.alternatives=split
