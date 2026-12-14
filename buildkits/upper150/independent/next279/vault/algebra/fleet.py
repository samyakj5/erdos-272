"""Charging many missing regular progressions forced by common central witnesses."""
from hunt import *
from press import rawI
from math import isqrt
from functools import cache
@cache
def trunc(x):return max(0,x)
def tri(x):return x*(x+1)//2 if x>=0 else 0
@cache
def long(v,k):return max(0,(v+1)**2//4-3) - bound_regular(v,k)
@cache
def spans(v,k,q,j):
    # Baked list of all choices for a left-of-center pivot.
    rows=[]
    for c in range((v+1)//2):
        boxes=[(max(0,c-i+1),min(c,v-i)+1) for i in range(k,v+1)]
        loss=long(v,k)-sum(b-a for a,b in boxes)
        parts=[]
        hi=min(j,v)
        if c>=q+j-1:
            # Even with all omitted points at the near end no clipping occurs.
            rows.append((0,tuple(min(i,v-i+1,c+1)for i in range(k,hi+1))))
            break
        for a in range(q//2 if c*2==v-1 else 0,q+1):
            if a>c or v-1-q+a<c:
                rows.append((loss,(0,)*(hi-k+1)))
                break
            tail=v-q+a
            parts=tuple(max(0,min(b,tail-i+1)-max(a,l))for i,(l,b) in enumerate(boxes[:hi-k+1],k))
            rows.append((loss,parts))
    return rows
@cache
def penalty(v,k,q,j,u):
    # Need interval through c. If short central then passes through grid-pair of span u.
    if v<k or q>=v or j<k:return 0
    best=long(v,k)
    for loss,L in spans(v,k,q,min(v,j)):
        if loss>=best:continue
        x=loss
        for i,h in enumerate(L,k):
            x+=max(0,h-max(0,i-u))
            if x>=best:break
        best=min(best,x)
    return best
@cache
def charge(N,M,k,width,j,a,ordinary):
    gain=[0]*(ordinary+1)
    lost=0
    for d in range(2,(M-1)//(k-1)+1):
        v=(N-1)//d+1;w=(M-1)//d+1
        if v<k:continue
        q=(width+d-2)//d+1
        # Could embed in max(actual) by padding one, included in explicit plus one below.
        q=min(w,q)
        def test(u):return min(penalty(h,k,q,j,u)for h in range(v,w+1))
        cap=test(j)
        if not cap:continue
        lost+=cap
        for u in range(a-1,min(j,(ordinary//d)+1)):
            gain[d*u]+=cap-test(u)
    return lost-max(gain)
def central(B,G,t,near,R,j,fee=True,extra=0):
    N=B.N;M=B.M;o=G.hi;z=G.hz;w=N-o
    if (R+1)**2<=z or w<=2*R:return 0,0
    cap=o+z//(R+1)
    f=rawI(M,cap) if fee else [0]*(M+1)
    U=star(M,t,B.V);V=star(M,t,B.K)
    target=t*((G.minimum(N)+B.budget4())//4+1+extra)-near
    a=0
    while a<=j:
        r=j-a
        pay=U+(a-1)*V if a else 0
        # If r terms outside the common points every such root faces another central witness.
        if pay+r*(r*cap+f[r])>=target:break
        a+=1
    if a<2:return 0,a
    X=Geometry(B,G,2)
    # all ordinary intervals over the central rectangle at lengths at most j
    lo=X.A-R;hi=X.T-R
    def mass(g):
        return sum(max(0,min(i,lo,hi,lo+hi-i)-max(0,i-g))for i in range(3,j+1))
    if mass(j)<=G.he:allow=M-1
    elif mass(a-1)>G.he:return INF,a
    else:allow=max(g for g in range(a-1,j) if mass(g)<=G.he)
    return charge(N,M,B.lower(),o+2*R,j,a,allow),a
def fleet(B,G,fee=True,extra=0):
    if B.K<4:return (0,)
    M=B.M;X=Geometry(B,G,2)
    best=(0,)
    P=[0]
    for t in range(1,(B.lower()-2)//3+1):P.append(P[-1]+X.near(t))
    for R in sorted(set([isqrt(G.hz)+i for i in (0,2,5,9,14,18)])):
        for j in range(B.lower(),min(M+1,31)):
            for t,c in enumerate(P,1):
                score,a=central(B,G,t,c,R,j,fee,extra)
                best=max(best,(score,t,j,a,R))
                if score>=M*4:return best
    return best
if __name__=='__main__':
 for B,G,v in read('../checks/hunt1.log'):
    if B.N>198 or B.K!=B.H or B.branch!=1 or v[0]<0:continue
    print(B.N,B.K,v[0],G.hi,G.hz,G.he,'fee',fleet(B,G),'raw',fleet(B,G,False),flush=True)
