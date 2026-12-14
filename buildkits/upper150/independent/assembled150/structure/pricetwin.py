from price97 import *
@lru_cache(30000)
def shared(M,D):
    k=11
    l=k-2
    (H0,T0),(H1,T1)=united(11),united(12)
    assert H1[l-1:]==[1,0] and T1[l-1:]==[0,0]
    H=list(map(max,H0,H1));T=list(map(max,T0,T1))
    total=0
    for d in range(1,(M-1)//(l-2)+1):
        b=S.bnd(M,d)
        v=(b-3)//(l-3)
        a=ordinary(M,D,d,l,H)
        if d>=2:
            b1=ordinary(M,D,d,l,T)
            a+=max(b1,(d-1)*v*T[1])
            if d>=3:a=max(a,3*b1)
        total+=a+2*max(0,b-2*l)
        if d%2==0:
            B=S.bnd(M,d//2)
            if (l-1)*d<M:
                per=5
                spent=per*B
                if d>=4:
                    spent+=max(min(2,d//2-1)*per*B,d*v*5)
                total+=spent+4*B+16
            positions=max(0,B-6)
            blocks=(positions//2+2)//3+((positions+1)//2+2)//3
            total+=blocks*(16 if k==10 else 8)
        if d%3==0 and (l-1)*d<M:
            total+=6*S.bnd(M,d//3)
    return total
