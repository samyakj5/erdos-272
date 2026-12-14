"""Ordinary endpoint bound for the nonintegral surcharges."""
from price97 import *
from math import isqrt

def mand(n,step,o,z,a,m):
    q=a-m
    B=S.bnd(n,step)
    if q<=0:return B
    width=max(m,z//q)
    v=2*width
    if q*q>z:v=min(v,max(width+m,2*q-isqrt(4*(q*q-z)-1)-1))
    v+=o
    return min(B,v,2+max(0,v-2)//step)

def params(n,A,w):
    if A<=0:return n,0,0
    o=n-w
    u=(w+1-isqrt((w+1)*(w+1)-4*A)+1)//2
    z=(w+1)**2//4-A
    return o,z,u

@lru_cache(100000)
def refund(n,A,h,w):
    if h not in (11,12,13):return 0
    o,z,a=params(n,A,w)
    if a<=0:return 0
    ret=0
    L=h-2
    for d in range(1,(n-1)//(7 if h==11 else 8)+1):
        b=S.bnd(n,d)
        if d%2==0:
            B=S.bnd(n,d//2)
            H=mand(n,d//2,o,z,a,5*d//2)
            if b>=L:
                k=6 if h==13 else 5
                ret+=(k+(3 if h==12 else 2))*(B-H)
                if d>=4:
                    v=(b-2)//(L-2)
                    c=d*v*(4 if h==11 else 5)
                    ret+=max(k*min(2,d//2-1)*B,c)-max(k*min(2,d//2-1)*H,c)
            if h==11:
                positions=max(0,B-6)
                blocks=(positions//2+2)//3+((positions+1)//2+2)//3
                cap=mand(n,d//2,o,z,a,7*d//2)
                ret+=8*max(0,blocks-(cap+8)//3)
        if d%3==0 and b>=L:
            ret+=6*(S.bnd(n,d//3)-mand(n,d//3,o,z,a,3*d))
    return ret
