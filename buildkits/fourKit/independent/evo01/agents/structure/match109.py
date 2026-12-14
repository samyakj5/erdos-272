"""Maximum weighted packing of three- and four-term singleton petals."""
from functools import lru_cache

@lru_cache(40000)
def score(l,r,ban,y):
    # Relative to c=0, available interval [-l,r], ban other excluded roots.
    def good(*pts):
        if any(x< -l or x>r or x in ban for x in pts):return False
        if -y in pts:return False
        for j in range(2,len(pts)+2):
            if y%j==0 and all(y//j*k in pts for k in range(1,j)):return False
        return True
    def side(d):
        if good(d,2*d):return 2
        return int(good(d,2*d,3*d))
    def rung(d):
        if good(d,-d):return 2
        return int(good(d,-d,2*d) or good(d,-d,-2*d))
    total=0
    for odd in range(1,max(l,r)+1,2):
        d=odd;v=[0,-100,-100,-100]
        while d<=max(l,r):
            h=rung(d)
            a=side(d);b=side(-d)
            v=[max(max(v),v[0]+h),
               max(v[0],v[2])+a if a else -100,
               max(v[0],v[1])+b if b else -100,
               v[0]+a+b if a and b else -100]
            d*=2
        total+=v[0]
    return total
