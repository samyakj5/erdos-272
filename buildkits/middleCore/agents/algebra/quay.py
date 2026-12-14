"""Reprice the mixed small-witness choices on the measured members alone."""
from jetty import *
import redbud
@cache
def repriced(B,t):
    old=redbud.reduced(B,t)
    if t!=2:return old
    n=B.N;G=gain(B)
    d=max(0,G-shortreserve(n,8))
    def choice(j,u,v,b=None,w=8,a=0,L=6):
        original=(t-1)*d if L==6 and not a else t*a
        def price(k):
            C=lambda q:inside(n,t,q)if k==6 else q*(n-2)-comb(q,2)+trellis.direct(n,2,k,10)[q]
            r=u-j;s=v-j
            rem=min(r*C(s)-s*(r*j+comb(r,2)),s*C(r)-r*(s*j+comb(s,2)))
            if b is None:return j*C(8)-8*comb(j,2)+rem
            return b*C(8)-8*comb(b,2)+(j-b)*C(w-b)-(w-b)*(comb(j,2)-comb(b,2))+rem
        new=price(8)-t*max(a,d)+n-2
        return min(new,price(L)-original) if L<8 else new
    terms=[choice(j,5,8)for j in range(1,5)]
    terms.extend(choice(j,6,7)for j in range(2,5))
    terms.extend(choice(5,6,7,b,8,G-(n-2)-5)for b in range(1,5))
    terms.extend(choice(5,6,7,b,7)for b in range(2,5))
    terms.extend(choice(j,7,7,b,7,shortgain(B),7)for j in range(3,7)for b in range(2,min(j,5)))
    terms.extend(choice(j,7,7,b,8,G-(n-j)//(7-j),8)for j in range(2,5)for b in range(1,j))
    return min(old,max(terms))
hazel.shortrows=repriced
