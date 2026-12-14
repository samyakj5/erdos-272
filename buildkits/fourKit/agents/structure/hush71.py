"""A common right pair in a fixed gap or a lost slot."""
from functools import lru_cache

@lru_cache(5000)
def slices(A,T,H,b,B,D,o,r,s):
    hi=(A+o-2*r-s)//2
    lost=(o+1)//2
    extra=(o+2)//2 if o else 0
    out=[]
    for W in range((H+B-1)//B,min(H,b)+1):
        wx=min(hi-1,W)
        first=[0]*(b+1);second=[0]*(b+1);last=[0]*(b+1)
        for k in range(1,W+1):
            i=b+1-k
            if not o and k<wx:
                low=max(0,(2*(T-D//(b-wx+2))-(wx-1)-r-3*s-1)//3-1)
            else:low=0
            for v in range(1,min(B,(H-W+k)//k)+1):
                a=min(H-(k-1)*v,(W-k+1)*v)
                large=max(0,a-max(0,hi-k)*v,max(0,W-max(hi,k)+1))
                pen=max(0,large-max(0,W-max(hi,k)+1)*lost)
                raw=8*a
                factor=4
                first[i]=max(first[i],raw)
                if k<hi:
                    opportunity=max(0,a-v-(wx-k)*(1+extra)-max(0,W-hi+1)*lost)
                else:opportunity=pen
                # Combine the guaranteed high-column loss and any covered low successors.
                secondpay=factor*pen+(4*min(low,v-1)*max(0,opportunity-pen))//max(1,v-1)
                second[i]=max(second[i],raw-secondpay)
                if k<hi:
                    gap=max(0,a-v-large-(wx-k)*(1+extra))
                    # The minimum of lost charges over the possible large sums
                    # is bounded by the uncorrected total less both corrections.
                    hit=max(pen,a-v-(wx-k)*(1+extra)-max(0,W-hi+1)*lost)
                else:hit=pen
                last[i]=max(last[i],raw-factor*hit)
        val=[0]*(D+1)
        for i,x in enumerate(first):
            for j in range(min(b,D-i)+1):val[i+j]=max(val[i+j],x+second[j])
        for i in range(1,b+1):
            x=last[i]
            for j in range(i,D+1):val[j]=max(val[j],val[j-i]+x)
        for j in range(1,D+1):val[j]=max(val[j],val[j-1])
        out.append((W,tuple(val)))
    return tuple(out)
@lru_cache(4000)
def allowance(A,T,H,Q,D,o,r,s,low):
    a=Q-1-r;b=Q-1-s
    if H<=0 or H>a*b:return 0
    x=slices(A,T,H,a,b,D,o,r,s);y=slices(T,A,H,b,a,D,o,s,r)
    cut=min(a,b)*999999
    for W,U in x:
        for V,P in y:
            if W+V>H+1 or W*V<H:continue
            for d in range(max(0,D-low),D+1):
                cap=max(u+v for u,v in zip(U,reversed(P[:d+1])))//8
                cut=min(cut,H*d-min(a,b)*cap)
    return max(cut,0)
