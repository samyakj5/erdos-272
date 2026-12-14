"""Double-ended ray prices. Integer normalization is 1024."""
from expanse80 import *
@lru_cache(500000)
def items(n,K,t):
    return tuple((mask,mask.bit_length()-1,x)for mask,x in unpruned(n,t,K))
@lru_cache(500000)
def profit(n,K,t,gaps):
    d=n-1
    opts=[(m,(1024*d*w+d+g-1)//(d+g))for m,g,w in items(n,K,t) if gaps>>g&1]
    def maximum(i,s):
        v=0
        for j in range(i,len(opts)):
            m,b=opts[j]
            if not s&m:v=max(v,b+maximum(j+1,s|m))
        return v
    return maximum(0,0)
@cache
def gaps(n,K,t):return tuple(sorted(set(g for m,g,b in items(n,K,t))))
@lru_cache(20000)
def arms(n,K,t,m,o,z,a):
    # Listed by offset from the leftmost ordinary position, with exterior room o on BOTH sides.
    w=n-o
    l=[0]*(n+o);r=[0]*(n+o)
    for g in gaps(n,K,t):
        for x in range(-o,w+o-g):
            y=x+g
            if x>=0 and y<w:
                if y<a:q=mosaic.exact(o+min(w-a,z//(x+1)),g)
                elif x>=a-1:q=mosaic.exact(o+min(a-1,z//(w-y)),g)
                else:q=visible(n,o,z,x+1,w-y,g)
                if q<=m:continue
            l[o+y]|=1<<g
            r[o+x]|=1<<g
    return l,r
@lru_cache(200000)
def dual(n,K,t,k,o,z,a):
    d=n-1;m=n-K+t-(2*k-3)
    l,r=arms(n,K,t,m,o,z,a)
    out=[0]*(n+1)
    for b in range(o+1):
        start=o-b
        value=sorted((i*profit(n,K,t,l[start+i]&((2<<i)-1))+
                  (d-i)*profit(n,K,t,r[start+i]&((2<<(d-i))-1))
                    for i in range(n)),reverse=True)
        s=0
        for i,q in enumerate(value,1):
            s+=q
            if s>out[i]:out[i]=s
    return out
@cache
def bargain(n,h,k,t,o,z,a,m):
    size=(k-1)*m
    return 2*dual(n,h,t,k,o,z,a)[size]//(m*(n-1)*1024)
if __name__=='__main__':
 for a,o,z in [(24,11,80),(21,11,110),(24,11,114),(25,7,119),(24,9,110),(24,13,120)]:
    print(a,o,z,[bargain(61,7,6,2,o,z,a,m)for m in range(2,8)])
