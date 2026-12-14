"""Finite descent on k=4 boards 150 through 181, with exact integer arithmetic."""
from functools import cache
from math import comb,isqrt
if not __debug__:raise RuntimeError('Assertions required')

def b(n,d):return (n-1)//d+1
def A(g,i):return max(0,min(i,g-i+1))
def C(n,t,r):return r*(n-2+7*(t-1))-comb(r,2)
def ceilroot(r):return isqrt(r-1)+1
@cache
def cost(n,L):
    return comb(n,2)+(n+3)//4-((n+1)**2//4-3)-sum(A(b(n,d),i)for d in range(2,1+(n-1)//(L-1))for i in range(L,b(n,d)+1))
@cache
def loss(n,L,h,r):
    return sum(A(b(n,d),i)-max(0,min(i-(r+d-1)//d,b(n,d)-i+1))for d in range(2,1+(n-1)//(L-1)) for i in range(L,h))
@cache
def W(n,D,m,rooted=False):
    L=m-1
    count=(n+1)**2//4-3-D
    assert count>0 and L>=4
    o=n+1-ceilroot(4*(count+3))
    def eligible(r):
        if r>=n:return 0
        if r<=o:return n
        return min(n,o+2*D//(r-o), r+D//(r-o))
    total=0
    for d in range(1,(n-1)//(L-1)+1):
        q=n
        if 4*d<=n+1 and count>2*d*(n+1-2*d):q=n+2-2*d-ceilroot(4*(count-d*(n+1)+d*d))
        v=b(n,d)//(L-1)
        j=(b(n,d)-1)//(L-1)
        a=min(2,v)
        w=L-1 if d==1 else min((L-3)*d+1,max((L-4)*d+2,n+1-(L-1)*d))
        total+=min(q,eligible(w))
        if a==2:total+=min(q,eligible((2*L-6)*d+2))
        if rooted:continue
        t=0 if j<=2 else 10+max(j-2,8*int(j>=4))
        total+=t if d==1 else max(3*v,t+v-a+max(a+v,min(8,min(4,d-1)*j+v-j)))
    return total

INF=10**10
@cache
def roundbound(n,k,h,L,o,z,e,a,D):
    arm=(n-o+2-a)//2
    mid=isqrt(e)
    if arm<=mid or (arm-mid)**2<=z:mid=INF
    def visible(u,v):
        x,y=sorted([u,v]);
        if x<=0 or x*y<=z:return INF
        delta=z//x if z<=x*(y-x) else x+y-ceilroot(4*(x*y-z))
        return (4 if n<=180 else 5)*(o+delta)
    central=visible(arm-mid,arm-mid)
    bonus=max(0,n-h-k-central)
    R=C(n,1,h)
    if h>k:
        def root(r):
            c=arm-r
            values=[INF]*min(h,o)+[visible(c,(i+1)//2) for i in range(1,h-o+1)]
            values[-1]=min(values[-1],visible(c,arm-mid))
            cost=R;paid=0
            for i,m in enumerate(reversed(values),1):
                paid+=m
                cost=min(cost,C(n,1,h-i)-i*(h-i)+paid)
            return cost
        def enhanced(r):
            if L==4:return root(r)
            return min(root(r),(C(n,2,h)+W(n,D,L,True))//2)
        def location():
            start=0;bound=0
            for end in [0,2,5,10,20,30,40,50,n-1]:
                bound=max(bound,enhanced(end)-loss(n,L,h,start))
                start=end+1
            return bound
        R=location()
    # field, variant (ii)
    field=INF
    if arm>0:
        Q=arm-1
        while Q*Q>e and (arm-Q)*(arm*Q-e)<=Q*z:Q-=1
        if Q>0 and Q*Q>e:
            last=2*Q-ceilroot(4*(Q*Q-e))
            if arm>last+1:
                best=0
                save=max(0,n-h-1-visible(arm-last,arm-mid))
                for m in range(last+1):
                    remaining=e-m*Q+m*m//4
                    left=remaining*o+2*remaining*z//(arm-1-m)
                    raw=C(n,1,h)+m*C(n,1,k)-(m+1)*save+left
                    best=max(best,raw)
                field=best
    return R,bonus,field

def check(n,h):
    cases=visits=0
    short=n-1+max(sum(max(0,min(3-g//d,b(n,d)-2))for d in range(2,g+1) if g%d==0) for g in range(1,n))
    for u,v,js,L,reserve in [(2,4,[1],4,short),(3,4,[1,2],4,1),(3,3,[2],4,short),(4,4,[2],4,0),(4,4,[1],5,13 if h==4 else h),(4,4,[3],5,n)]:
        def tail(j,t):
            a=u-j;c=v-j;r=4-int(h>4)
            return (j-1)*C(n,t,r)-r*comb(j,2)+a*C(n,t,c)-c*(a*j+comb(a,2))
        q=cost(n,L)-reserve
        t1=max(tail(j,1)for j in js)
        t2=max(tail(j,2)for j in js)
        first=C(n,1,h)+t1; top=first-q-1
        def evaluate(D,o,z,e,asym):
            R,bonus,field=roundbound(n,4,h,L,o,z,e,asym,D)
            return min(first-bonus,field,R+(min(t1,(t2+W(n,D,h))//2) if h>4 else t1))
        k=4
        boxes=0
        def box(lo,hi):
            nonlocal boxes
            while lo<=hi:
                D=4*hi+13
                O=n+1-ceilroot((n+1)**2-D)
                z=e=D//4;asym=isqrt(D)
                boxes+=1
                x=evaluate(hi,O,z,e,asym)
                cap=x-q-1
                if cap<hi:hi=cap;continue
                if hi-lo>=12:
                    mid=(lo+hi)//2
                    return box(mid+1,hi) or box(lo,mid)
                for o in range(O+1):
                    rem=D-o*(2*n+2-o)
                    for z0 in range(0,rem//4+1,12):
                        z=min(rem//4,z0+11);e=rem//4-z0
                        boxes+=1;x=evaluate(hi,o,z,e,isqrt(rem-4*z0))
                        if x<=q+lo:continue
                        for e0 in range(0,e+1,12):
                            boxes+=1;x=evaluate(hi,o,z,min(e,e0+11),isqrt(rem-4*z0-4*e0))
                            if x<=q+lo:continue
                            return n,k,h,js,lo,hi,o,z0,e0,x,q+lo
                return None
        rem=box(0,top)
        assert rem is None,(n,h,u,v,L,rem)
        cases+=1
        visits+=boxes
    return cases,visits
if __name__=='__main__':
    from itertools import product
    def width(g):
        from collections import Counter
        def factors(i):
            if i==1:return 0
            return 1+factors(i//next(j for j in range(2,i+1)if not i%j))
        return max(Counter(factors(i)for i in range(1,g+1)if not g%i).values())
    assert max(map(width,range(1,180)))==4 and width(180)==5
    rows=[check(n,h)for n,h in product(range(150,182),range(4,12))]
    assert len(rows)==256 and all(c==6 for c,v in rows)
    print('PASS 256 triples, 1536 tests,',sum(v for c,v in rows),'geometry calls')
