from slotgraph import *

def excess(j):return 0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
@cache
def fees(n,h,k):
 L=k-1
 old=layout(n,L)[0]
 fee=0
 for d in range(1,(n-1)//(L-1)+1):
    B=bnd(n,d)
    if B<h-1:continue
    v=(B-2)//(L-2)
    a=min(2,v)
    j=min((B-1)//(L-1),2+max(0,(B-1-2*(k-2))//(h-2)))
    vc=min(v,2+max(0,(B-2-2*(k-3))//(h-3)))
    vo=(B-2)//(h-3)
    ae=min(2,vo)
    x=excess(j)
    if d>=2:
        x+=max(2*a,a*(d-1))
        x=max(x,3*a)+max(0,vc-a)+(d-1)*max(0,vo-a)
    fee+=x
 assert old>=fee
 return old-fee
if __name__=='__main__':
 for n in [150,160,170]:
    for k in range(6,12):
        print(n,k,layout(n,k-1)[0],fees(n,12,k))
