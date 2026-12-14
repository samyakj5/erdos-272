from laurel import *
@cache
def meeting(n,k,h,t):
    r=k-int(h>k)
    rates=trellis.direct(n,2,k,10) if t==2 else [inside(n,t,q)-q*(n-2)+comb(q,2) for q in range(11)]
    assert all(b>=a-(k-4)for a,b in zip(rates,rates[1:]))
    C=lambda q:q*(n-2)-comb(q,2)+rates[q]
    fees=[]
    for j in range(3,k-1):
        a=k-j
        for b in range(1,j):
            fees.append(C(h)+(b-1)*C(r)-r*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))+a*C(a)-a*a*(a+2*j-1)//2)
    for j in range(1,k-2):
        a=k-1-j
        fees.append(C(h)+(j-1)*C(r)-r*comb(j,2)+a*C(a)-a*a*(a+2*j-1)//2+2*(C(1)-(k-1)))
    return max(fees)
stitch.partial=meeting
acacia.part3=meeting
