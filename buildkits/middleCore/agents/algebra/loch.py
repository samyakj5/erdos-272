from schooner import *
import channel,shoals,windward
older=windward.alternatives
def stages(B,X):
    n=B.N;k=7;G=X.G
    r=shoals.mandatory(k,X.A,X.T,G.hz,G.he)
    price=trellis.direct(n,2,k,10)
    C=lambda v:v*(n-2)-comb(v,2)+price[v]
    cost=(0,)+tuple(C(B.H)+(j-1)*C(k)-k*comb(j,2)for j in range(1,k+1))
    rho=lantern.bounty(X)
    if rho>0:rho+=3
    amax=max(0,nr.S.m(n)-G.D//4+3)
    for i,c,g,f in older(B,X):
        short=(0,1,7,9 if f else 14,5,3)[i]
        if r>short:continue
        if r:
            l=(2,2,2,5 if f else 2,6,6)[i]
            R=shoals.allowance(n,k,l,r)
            if R<0:continue
            g=max(g,gain(B)-R)
            if i in (1,2):g=max(g,gain(B)-(1 if i==1 else 7)+r)
            if i==5:g=max(g,gain(B)-(n-5)+r)
        if G.hi==G.lo and amax>short and G.hz+G.he<100:
            # Independent ordinary clipped bound, with the central discount restored.
            v=channel.total(n,k,n-G.lo,amax-short,G.hz,2,cost)
            # Restore any pre-applied charge for the six-member cases.
            if v<10**6:
                c=min(c,v+rho+savings(n,B.H,i,gain(B)-g)[0])
        yield i,c,g,f
windward.alternatives=stages
