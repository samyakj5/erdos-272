from capacity import *
from mixedslots import excess
@cache
def stepfees(n,h,k):
    L=k-1
    fee=0
    for d in range(1,(n-1)//(L-1)+1):
        b=bnd(n,d)
        v=b//(L-1)
        j=(b-1)//(L-1)
        a=min(2,v)
        if d==1:
            fee+=excess(j)
            continue
        hub=excess(j)+v-a
        few=2*a+v-a
        many=min(2*h,min(h,d-1)*j+v-j) if d>2 else 0
        fee+=max(hub+max(few,many),3*v)
    return fee

@cache
def saving(n,h,k):
    return max(0,layout(n,k-1)[0]-stepfees(n,h,k))
