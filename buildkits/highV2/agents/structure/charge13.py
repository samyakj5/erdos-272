"""Shared private-triple charges at thresholds 11,12,13 with blocked starts."""
from price97 import *
QSTAR[13]=120
@lru_cache(30000)
def charge13(n,D,k):
    assert k in (11,12,13)
    H,T=united(13)
    for j in range(k,13):
        U,V=united(j)
        assert all(a<=b for a,b in zip(U,H))
        assert all(a<=b for a,b in zip(V,T))
    assert H[1]>=22+H[8] and T[1]>=14+T[9]
    Lmin=8 if k==11 else 9
    Lmix=k-2
    L2=k-2
    def charge(d,price,L):
        A=S.m(n)-D
        b=S.bnd(n,d)
        cap=max(0,b-L-1)
        if not cap:return 0
        O=n-width(A) if A else n
        ext=2*(O//d+2) if O else 0
        ret=last=0
        for a in range(1,10):
            now=min(2*cap,ext+4*(a+2),2*(a+1)*((cap+L-2)//(L-1)))
            ret+=(now-last)*price[a]
            last=now
        return ret
    total=0
    for d in range(1,(n-1)//(Lmin-1)+1):
        b=S.bnd(n,d)
        a=charge(d,H,Lmin)
        if d>=2:
            b1=charge(d,T,Lmix)
            many=0
            if b>=Lmix+2 and d>=3:
                j=(b-1)//(Lmix-1)
                v=b//(Lmix-1)
                many=min(d-1,13)*j+v-j
            a+=max(b1,many*T[1])
            if d>=3:a=max(a,3*b1)
        total+=a+2*max(0,b-2*L2)
        if d%2==0:
            B=S.bnd(n,d//2)
            if b>=L2:
                spent=6*B
                if d>=4:
                    v=(b-2)//(L2-2)
                    spent+=max(min(2,d//2-1)*6*B,d*v*5)
                total+=spent+2*B+16
            positions=max(0,B-6)
            blocks=(positions//2+2)//3+((positions+1)//2+2)//3
            if k==11:total+=blocks*8
            if b>=9:
                groups=(B//2+3)//4+((B+1)//2+3)//4
                total+=6*groups
        if d%3==0 and b>=L2:total+=6*S.bnd(n,d//3)
    return total
