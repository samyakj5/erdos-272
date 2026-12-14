"""Short witnesses in the clipped prices for size-seven representatives."""
from cassia import *
import ginkgo
@cache
def pairtotals(n,k,h):
    r=k-int(h>k)
    rates=trellis.direct(n,2,k,10)
    C=lambda x:x*(n-2)-comb(x,2)+rates[x]
    def term(j,u,v):
        a=u-j;b=v-j
        return C(h)+(j-1)*C(r)-r*comb(j,2)+min(a*C(b)-b*a*(a+2*j-1)//2,b*C(a)-a*b*(b+2*j-1)//2)
    return tuple(max(term(j,u,v)for j in range(a,k-1))for a,u,v in [(2,k,k),(1,k-1,k),(2,k-1,k-1)])
def distinct(B,L,U,T,reserve,m=INF):
    if L!=7 or B.branch!=1 or reserve!=L:
        yield from combined(B,L,U,T,reserve,m)
        return
    values={}
    for cap,r in zip(pairtotals(B.N,L,B.H),(0,1,L)):
        for q,v in combined(B,L,U,min(T,cap),r,m):
            values[q]=max(values.get(q,0),v)
    for q,v in combined(B,L,U,T,reserve,m):
        yield q,min(v,values[q])
lilac.shorter=distinct
