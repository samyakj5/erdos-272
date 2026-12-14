"""Optional stronger variant of field6, requiring the extra field6plus.tex paragraph."""
from functools import lru_cache
from math import isqrt,comb
import field6

def cutoff(A,T,z,e):
    for x in range(A-1,1,-1):
        if (A-x)*(T*x-e)>x*z:
            return x
    return 0

@lru_cache(90000)
def clipped(n,A,T,o,z,e):
    left,right=cutoff(A,T,z,e),cutoff(T,A,z,e)
    if left*right<=e or e//right>=left-1 or e//left>=right-1:
        return field6.INF
    v=z+max(0,z-isqrt(4*z*(A-left)*(T-right)))
    pivot=field6.root(n,o,z,0,0)
    answer=0
    for r in range(e//right+1):
        for s in range((e-r*right)//(left-r)+1):
            h=e-r*right-s*left+r*s
            b=min(left-1-r,right-1-s)
            def price(u,l):
                # x counts unseen partners of this root inside the ordinary union.
                best=0
                for x in range(z//u+1):
                    w=min(o+x,n-1-l)
                    count=w*(n-2-l)-comb(w,2)+z-u*x
                    best=max(best,b*((count+(n-1)//6)//2)-h*x)
                return best
            val=b*(pivot+h*o)+h*v
            for i in range(1,r+1):
                val+=price(A-i,i+min(s,i-1))
            for j in range(1,s+1):
                val+=price(T-j,j+min(r,j))
            answer=max(answer,val//b)
    return answer

def install():
    import field
    field6.install()
    previous=field.raysweep
    def both(X,t):
        raw=previous(X,t)
        if t!=2 or X.B.lower()<6 or X.B.N!=X.B.M:
            return raw
        G=X.G
        return min(raw,clipped(X.B.N,X.A,X.T,G.hi,G.hz,G.he))
    field.raysweep=both

if __name__=='__main__':
    for args in ((61,27,31,4,120,104),(61,25,32,5,135,64)):
        print(args,field6.clipped(*args),clipped(*args))

