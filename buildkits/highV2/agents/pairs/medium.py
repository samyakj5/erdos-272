"""One-root and two-root tests for medium.md. Python 3.9+."""
import sys
from pathlib import Path
from functools import cache
from itertools import combinations
from math import gcd, comb, isqrt
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here/"common"),str(here)]
from shortboard import m, M, goal, triple, small, MAX, ceiling_sqrt
from regular_certificate import f, families

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

u=120
tolls={}
for line in (here/"medium-steps.log").read_text().splitlines():
    width,scale,toll=map(int,line.split()[:3])
    assert scale==u
    tolls[width]=toll
mixed=[tolls[min(a for a in tolls if a>=w)] for w in range(MAX+1)]

def build_inactive():
    p=[[0]*(MAX+1) for _ in range(MAX+1)]
    for x in range(1,MAX+1):
        for y in range(1,MAX+1):
            p[x][y]=p[x-1][y]+p[x][y-1]-p[x-1][y-1]+int(gcd(x,y)==1)
    free=[0]
    forced=[0]
    for w in range(1,MAX+1):
        a,b=free[-1],forced[-1]
        for r in range(w+1):
            l=w-r
            K=(p[l][l]+p[r][r]-int(l>0)-int(r>0))//2+p[l][r]
            a=max(a,u*((l+1)*(r+1)-1-int(l>0)-int(r>0))-100*K)
            if r:
                b=max(b,u*((l+1)*r-1)-100*K)
        free.append(a)
        forced.append(b)
    return free,forced

free,forced=build_inactive()
@cache
def basecost(n):
    N=n-1
    return tuple(sum(v[N//d] for d in range(1,N//2+1)) for v in (free,forced))

@cache
def blocker(lo):
    # A single bound valid throughout [lo,lo+4].
    N=lo+3
    h=max(25,(lo-1)//23+2)
    t=N//(h-1)
    assert t<=31
    fees=[0]+[u*f(h,1+N//d) for d in range(1,t+1)]
    cap=0
    for B in families(t):
        D=sum(comb(max(0,lo//v-1),2) for v in B)
        D-=sum(comb(N//(v*w),2) for v,w in combinations(B,2))
        H=sum((N//(v*z))*(N//(w*z)) for v,w,z in combinations(B,3))
        fee=sum(fees[d] for d in range(1,t+1) if any(d%v==0 for v in B))
        cap=max(cap,100*(H-D)+fee)
    return h,cap

def lower(n,h):
    N=n-1
    h0,extra=blocker(n//5*5)
    assert h0<=h
    a,b=basecost(n)
    for d in range(1,N//h+1):
        w=N//d
        b+=max(0,min(u*f(h,w),mixed[w]-forced[w]))
    cost=extra+max(a,b)
    return n+N//4-1+((u-100)*comb(N-h,2)-cost)//u

def width(A):
    return isqrt(4*A+11) if A else 0

def uncovered(n,A):
    if A<=1:return comb(n,3)
    w=width(A)
    return comb(n,3)-comb(w,3)+(w-3)*(m(w)-A)+1

@cache
def costs(l,q):
    t=[0]*l
    for a in range(l-2,0,-1):
        private=sum(gcd(i,j)<=a for i in range(a+1,a+l+1) for j in range(i+1,a+l+1))
        t[a]=max(0,q-private,t[a+1])
    return t

def surcharge(n,h,A,q):
    l=h-1
    outside=n-width(A)
    price=costs(l,q)
    extra=0
    for d in range(1,(n-1)//h+1):
        b=(n-1)//d+1
        both=2*(b-l-1)
        if not A:
            extra+=both*price[1]
            continue
        exterior=outside//d+2 if outside else 0
        last=0
        for a in range(1,min(l-1,b-l)):
            inside=4*(a+2) if A<=n*(a+2)*d else 0
            now=min(both,exterior+inside)
            extra+=(now-last)*price[a]
            last=now
            if now==both or not price[a]:break
    return extra

T=triple(2)
def works(n,h,b=None):
    # h is the actual one-root parameter or its upper bound in the two-root test.
    N=n-1
    if b is None:
        J=goal(n)-M(n)-comb(N,2)+comb(N-h,2)
        L=lower(n,h)
    else:
        assert h<b
        J=goal(n)-M(n)-small(n,h)
        assert J>=0
        L=0
        h=b
    p=T[h][1]
    q=min(T[h][2],comb(h-1,2)-(h-1)//2)
    D=m(n)
    assert p>0 and q>=p
    while D>=0:
        A=m(n)-D
        v=min(comb(N,3),uncovered(n,A))
        best=v//p
        if best<=max(L,J):return True
        if h<=62:
            extra=surcharge(n,h,A,q)
        else:
            extra=2*(q-p)*sum(N//d+1-h for d in range(1,N//h+1))
        best=min(best,(v+extra)//q)
        if best<=max(L,J):return True
        if best>J+D:return False
        D=best-J-1
    return True

if __name__=='__main__':
    # Each tuple (n0,c,e) calls for h<=c*n/1000 and h_2>=e*sqrt(n)/100.
    tests=[(150,32,136),(150,41,148),(150,42,152),
           (200,37,136),(200,39,140),
           (250,26,128),(250,31,132),(250,40,140),(250,43,152)]
    data=[]
    for n in range(150,MAX+1):
        floor=max(25,(n-1)//23+2)
        failures=[h for h in range(floor,n//2+2) if not works(n,h)]
        start=1+max(failures,default=floor-1)
        data.append((start,n))
        if n>=313:assert start<=8*n//100+1,(n,start)
        for n0,c,e in tests:
            if n>=n0:
                h=c*n//1000
                b=ceiling_sqrt(e*e*n,10000)
                assert works(n,h,b),(n,h,b)
    print("One-root check h>0.08n passed for n=313 through 700.")
    print("Upper endpoint of the required minimum h in each band")
    for lo,hi in [(150,174),(175,199),(200,224),(225,249),
                  (250,274),(275,299),(300,324),(325,349),
                  (350,399),(400,474),(475,549),(550,599),
                  (600,649),(650,700)]:
        print(lo,hi,max(s for s,n in data if lo<=n<=hi))
    print("Two-root checks (n0,c,e) passed through n=700")
    for x in tests:print(*x)

