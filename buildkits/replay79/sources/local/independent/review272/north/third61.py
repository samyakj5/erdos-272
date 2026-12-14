"""Three units per clipped weight. Import after the worker and run third61.install()."""
from functools import lru_cache
from math import comb, isqrt
import field6plus, field6

@lru_cache(90000)
def clipped(n,A,T,o,z,e):
    assert 60<=n<=62
    left=field6plus.cutoff(A,T,z,e)
    right=field6plus.cutoff(T,A,z,e)
    if left*right<=e or e//right>=left-1 or e//left>=right-1:return field6.INF
    def price(m):
        return min((m+(n-1)//6)//2,(m+66)//3)
    v=z+max(0,z-isqrt(4*z*(A-left)*(T-right)))
    root=min(o,n-1)
    pivot=price(root*(n-2)-comb(root,2)+z)
    answer=0
    for r in range(e//right+1):
        for s in range((e-r*right)//(left-r)+1):
            h=e-r*right-s*left+r*s
            b=min(left-1-r,right-1-s)
            def trial(u,l):
                best=0
                for x in range(z//u+1):
                    w=min(o+x,n-1-l)
                    count=w*(n-2-l)-comb(w,2)+z-u*x
                    best=max(best,b*price(count)-h*x)
                return best
            val=b*(pivot+h*o)+h*v
            for i in range(1,r+1):
                val+=trial(A-i,i+min(s,i-1))
            for j in range(1,s+1):
                val+=trial(T-j,j+min(r,j))
            answer=max(answer,val//b)
    return answer
def install():
    import field
    field6plus.install()
    previous=field.raysweep
    def upper(X,t):
        raw=previous(X,t)
        if t!=2 or X.B.lower()<6 or X.B.N!=X.B.M or not 60<=X.B.N<=62:return raw
        G=X.G
        return min(raw,clipped(X.B.N,X.A,X.T,G.hi,G.hz,G.he))
    field.raysweep=upper
if __name__=='__main__':
    for row in ((61,27,31,4,120,104),(61,25,32,5,135,64),(61,27,31,4,129,77),(61,26,31,5,96,78),(61,25,34,3,197,50)):
        print(row,field6.clipped(*row),field6plus.clipped(*row),clipped(*row))

