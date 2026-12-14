"""Bring the compulsory joint reserve into each step-loss and witness test."""
from breakers import *
import hazel, current, quay
ordinary=walnut.ordinary_subtract
def lag(B,X,L,W,upper,given,goal,dbg=False):
    if B.K==B.H==B.V==8 and B.branch==1 and L==8 and not B.through:
        given=max(given,gain(B)-shortreserve(B.N,8))
    return ordinary(B,X,L,W,upper,given,goal,dbg)
@cache
def capped(B,t):
    old=quay.repriced(B,t)
    if t!=2:return old
    n=B.N;G=gain(B)
    d=max(0,G-shortreserve(n,8))
    def choice(j,u,v,b=None,w=8,a=0,L=6):
        strict=max(d,G-current.bounded(n,8,min(7,u)))if u>=6 else d
        original=(t-1)*strict if L==6 and not a else t*a
        def price(k):
            C=lambda q:inside(n,t,q)if k==6 else q*(n-2)-comb(q,2)+trellis.direct(n,2,k,10)[q]
            r=u-j;s=v-j
            rem=min(r*C(s)-s*(r*j+comb(r,2)),s*C(r)-r*(s*j+comb(s,2)))
            if b is None:return j*C(8)-8*comb(j,2)+rem
            return b*C(8)-8*comb(b,2)+(j-b)*C(w-b)-(w-b)*(comb(j,2)-comb(b,2))+rem
        new=price(8)-t*max(a,strict)+n-2
        return min(new,price(L)-original) if L<8 else new
    terms=[choice(j,5,8)for j in range(1,5)]
    terms.extend(choice(j,6,7)for j in range(2,5))
    terms.extend(choice(5,6,7,b,8,G-(n-2)-5)for b in range(1,5))
    terms.extend(choice(5,6,7,b,7)for b in range(2,5))
    terms.extend(choice(j,7,7,b,7,shortgain(B),7)for j in range(3,7)for b in range(2,min(j,5)))
    terms.extend(choice(j,7,7,b,8,G-(n-j)//(7-j),8)for j in range(2,5)for b in range(1,j))
    return min(old,max(terms))
hazel.shortrows=capped
walnut.ordinary_subtract=lag
