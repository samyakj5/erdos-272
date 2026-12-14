"""Nearest rays with or without a prescribed grid, plus marked-root selection."""
from functools import lru_cache
from itertools import combinations
from nearest119 import cap as projected
from guard107 import improve
from guard100 import options,duplicate

@lru_cache(150000)
def cap(n,ell,c,p,prev,z,lo,hi,Q,obligations):
    known=projected(c,p,prev,z,lo,hi,Q,obligations)
    if known<10**6 or not Q:return known
    a=p-lo+1-Q
    b=hi-p-Q
    # Both nearest endpoints in forced corner and neither can be doubled.
    fixedL=max(0,min(a,c-lo-(c+ell)//2))
    fixedR=max(0,min(b,hi-c-1-(n-ell-1-c)//2))
    outside=(lo+ell)*fixedL+(n-ell-hi)*fixedR
    return z-max(0,fixedL*fixedR-outside)

@lru_cache(2000)
def slices(mask):
    keep=[1<<i for i in range(mask.bit_length())if mask>>i&1]
    return [0,*keep,*[a+b for a,b in combinations(keep,2)]]

@lru_cache(40000)
def rates(n,L,A,T,r,s,Q,X,Y,left,modes):
    o=n+1-A-T
    p=left+A-1
    x=left+Y;y=o-left+X
    a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
    first=p-r;last=p+s
    m=last-first+1
    masks=[]
    for d in (2,3):
        if modes[d-2]==-2:
            masks.append(((0,0,0,0),))
            continue
        G=options(n,L,first,last,x,y,a,b,left,o-left,d)
        I=improve(n,L,first,last,x,y,a,b,d)
        F={mask:q for mask,_,q in options(n,L,first,last,left,o-left,0,0,left,o-left,d)}
        h=modes[d-2]
        choices=[]
        for mask,u,u2 in G:
            if mask and h>=0 and not any((p-first-t)%d==h for t in range(m)if mask&(1<<t)):continue
            choices.append((mask,u2,max(I[mask],u2),F[mask]))
        assert choices
        masks.append(choices)
    ans=[]
    for mask,u2,d2,x2 in masks[0]:
        for alt,v2,d3,x3 in masks[1]:
            loss=0
            if mask&alt:
                index=((mask&alt)&-(mask&alt)).bit_length()-1
                cross,more=duplicate(n,first,last,x,y,a,b,left,o-left,index)
                loss=cross+more
            table={}
            for M in slices(mask):
                for N in slices(alt):
                    c=M.bit_count();e=N.bit_count()
                    ov=M&N
                    hit=ov.bit_count()
                    for bare1 in (0,1):
                        for bare2 in (0,1):
                            fee=c*(x2 if bare1 else d2)+e*(x3 if bare2 else d3)
                            fee-=hit*(loss+(0 if bare1 else d2-u2)+(0 if bare2 else d3-v2))
                            blocked=(0 if bare1 else M)|(0 if bare2 else N)
                            table[blocked]=max(table.get(blocked,-10**6),fee)
            ans.append(tuple((v,k)for k,v in table.items()if all((k&h)!=h or k==h or t<v for h,t in table.items())))
    return tuple(ans)

def saveat(n,L,A,T,r,s,Q,X,Y,left,gains,obligations,skip=0):
    modes=tuple(-2 if b==skip else next((t for d,R,t in obligations if d==b),-1)for b in (2,3))
    qs=rates(n,L,A,T,r,s,Q,X,Y,left,modes)
    total=sum(gains)
    return total+min(max(pay-sum(v for i,v in enumerate(gains)if (mask>>i)&1)for pay,mask in ls)for ls in qs)
