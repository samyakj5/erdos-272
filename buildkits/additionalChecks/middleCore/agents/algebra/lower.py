"""Exact count functions for a second avoider threshold and ordinary interval geometry.

The functions in this file are shared by the certificate and the exploratory
profile.  Everything here except the display/profile functions uses integers.
All end points of ranges are inclusive.
"""
from dataclasses import dataclass, replace
from functools import lru_cache
from itertools import accumulate
from math import isqrt, comb
from small_center import R, MAX, pr, div, phi, up, ceilroot, Metrics, ecap

INF = 10**40
SCALE = 2520

def bound_regular(v, k):
    """Number lost from regular step d at grid size v if lengths <k are forbidden."""
    if min(v,k-1)<3:
        return 0
    r=(v+1)**2//4-3
    long=0 if k>v else ((v+1)**2//4-comb(k,2) if 2*k<=v+2 else comb(v-k+2,2))
    return r-long

def bound_short(v,k,u):
    """Lengths 3..k-1 covering two grid positions u steps apart."""
    j=min(k-1,v)
    if j<=u or j<3:return 0
    c=min((v+1+u)//2,j)
    return comb(c-u+1,2)-int(u==1)+comb(v-c+1,2)-comb(v-j+1,2)

@lru_cache(5000)
def regloss(N,M,K):
    if K<4:return 0
    gains=[0]*M
    lost=0
    for d in range(2,(M-1)//2+1):
        v=(M-1)//d+1
        b=bound_regular((N-1)//d+1,K)
        lost+=b
        for u in range(1,min(K-1,v)):
            gains[d*u]+=min(b,bound_short(v,K,u))
    return lost-max(gains)

class Rays(Metrics):
    """Largest sums of pair exceptions and squared Euclidean norms of root errors."""
    def __init__(self,M):
        super().__init__(M)
        self.events={}
        self.money={}
        self.profiles=[]

    def charge(self,t,g):
        if t not in self.money:
            self.money[t]=[0,0]+[sum(max(0,t*c-v) for c,v in a) for a in self.covers.values()]
        return self.money[t][g]

    def refined(self,k,t):
        if (k,t) in self.events:return self.events[k,t]
        N=self.M-1
        cost=[0,0]
        for g in range(2,self.M):
            pure=non=0
            for m in div[g]:
                if len(pr[m])>=2:
                    non+=min(t*SCALE,up(t*(k-1)*SCALE,m-phi[m]))
                room=min(2,(N-g)//m)
                if room:
                    mx={p:0 for p in pr[m]}
                    h=g//m
                    for r in div[m]:
                        u=h*r
                        if 2*t<=k-1-N//(g//u):continue
                        q=up(min(t*SCALE,up(t*(k-1)*SCALE,u+1),
                             t*SCALE-(k-1-N//(g//u))*(SCALE//2)),len(pr[r]))
                        for p in pr[r]:mx[p]=max(mx[p],q)
                    pure+=room*sum(mx.values())
            cost.append(max(pure,min(pure+non,self.charge(2*t,g)*(SCALE//120))))
        pref=list(accumulate(cost))
        val=up(ceilroot(sum((x+y)**2 for x,y in zip(pref,reversed(pref)))),SCALE)
        self.events[k,t]=val
        return val

@lru_cache(3)
def raytable(M):
    return Rays(M)

@dataclass(frozen=True)
class Band:
    N: int
    M: int
    K: int   # second-highest minimum avoider size
    U: int
    H: int   # highest minimum avoider size
    V: int
    through: bool = False  # if true count rows through the first point separately

    @lru_cache(4000)
    def budget4(self):
        x=min(R[self.N:self.M+1])+4*regloss(self.N,self.M,self.K)
        x-=4*(1 if self.K>=3 else max(3,self.V))
        if self.through:
            def rooted(n):
                v=min(self.V,2*n//25)
                return 2*v*(2*n-v-3)
            x+=min(R[n]-rooted(n) for n in range(self.N,self.M+1))-min(R[self.N:self.M+1])
        elif self.U>=4:
            x-=4*(self.M-2)
        return x

    def cost(self,t):
        C=raytable(self.M)
        k,h=self.U,self.V
        if self.through:
            m=k-1 if self.H>k else k
            return m*C.costs(t,m)
        z=k*C.costs(t,k) if self.H<=k else 0
        if self.V>self.K:
            z=max(z,(k-1)*C.costs(t,k-1)+C.costs(t,h))
        return z

    def lower(self):
        return self.H if self.through else self.K

@dataclass(frozen=True)
class Geo:
    D: int
    lo: int=0    # board positions outside J
    hi: int=INF
    lz: int=0    # uncovered Ferrers edges
    hz: int=INF
    le: int=0    # missing but covered cells
    he: int=INF
    la: int=0    # absolute difference of the pivot sides
    ha: int=INF

    def minimum(self,N):
        return self.lo*(2*N+2-self.lo)+4*(self.lz+self.le)+self.la**2

    def tighten(self,N,M):
        D=min(self.D,(M+1)**2)
        if self.minimum(N)>D or self.lo>M:return None
        # Outside width term is increasing to n+1. For o>N the minimum n is o.
        b=D-4*(self.lz+self.le)-self.la**2
        if b<(N+1)**2:
            hi=min(self.hi,N+1-ceilroot((N+1)**2-b))
        else:
            hi=min(self.hi,M)
        room=D-self.lo*(2*N+2-self.lo)
        if room<self.la**2+4*(self.lz+self.le):return None
        q=(room-self.la**2)//4
        hz=min(self.hz,q-self.le)
        he=min(self.he,q-self.lz)
        ha=min(self.ha,isqrt(room-4*(self.lz+self.le)),M+1-self.lo)
        if hi<self.lo or hz<self.lz or he<self.le or ha<self.la:return None
        D=min(D,hi*(2*M+2-hi)+4*(hz+he)+ha**2)
        return Geo(D,self.lo,hi,self.lz,hz,self.le,he,self.la,ha)

def main_moment(M,D):
    return min(M**5//4,(M**3*D+3*M*D*D)//8)

def joint_inside(B,G):
    """Upper bound for the sum of squared uncovered pair counts on J."""
    M=B.M; r=M-G.lo; z=G.hz
    A2=G.hi*(2*M-G.hi)
    a2=G.lo*(2*B.N-G.lo)
    # 4*max_t t*((r-t/2)^2-(z+3A)) using the smaller coefficients.
    q=4*G.lz+6*a2
    t=max(0,(4*r-isqrt(4*r*r+3*q))//3)
    value=max(0,max(v*((2*r-v)**2-q) for v in range(max(0,t-1),min(t+1,r)+1)))
    return (r*A2*A2+12*A2*r*z+16*r*z*z+z*value)//4

def active(j,o,z,M):
    """Number of possible labels from actual uncovered edges."""
    t=j-o
    if t<=0:return M
    if t*t<=z:return min(M,o+t+z//t)
    return min(M,o+2*t-ceilroot(4*(t*t-z)))

@lru_cache(90000)
def outer_rows(M,k,s,d,e,mid=INF):
    """Small-fringe rows with all their labels among two end masks of total size e.

    mid, when finite, is the length of a common interval hit by all cores.
    """
    if not e:return 0
    a=k-2*s-1; L=k-s
    b=(M-1)//d+1
    g=M//a;v=b//a
    w=min(b,e//d+2)
    occ=d
    if mid<INF:
        v=min(v,2+((mid-1)//d+s)//a)
        occ=min(d,mid)
        g=min(g,occ*v)
    D=min(e*v,e*b//(k-3),2*e+(w+s)*v)
    if b<=2*L-s-2:D=min(D,e)
    m=(w+s)*v
    tail=max((2*s+1)*m,D+(2*s-1)*w*v)+s*(g-1)
    direct=min(4*e,e*b//(k-3))+2*(w+s)*g
    best=min(occ*D,e*g,tail,direct)
    B=4*e+1+s*(g-1)
    C=B+4*e
    best=min(best,(C+isqrt(C*C+(s-1)*B*B))//2)
    B=2*e+3*s*g+1-s
    C=B+(3 if k>=4*s+2 else 4)*e+2*s*g
    best=min(best,(C+isqrt(C*C+(s-1)*B*B))//2)
    if s==1 and L>=9:
        best=min(best,2*e+9*(2+2*(b-1)//(L-3))+13+max(0,g-4))
    return best

def central_rows(M,k,s,d,e,a,o,dl,dr):
    """Rows with a designated central label absent from every core."""
    if not e:return 0
    one=o+max(dl,dr)
    both=o+dl+dr
    g=both//a
    v=(both//d+2)//a
    gs=one//a
    vs=(one//d+2)//a
    if not gs or not vs:return 0
    if s==1:
        return max(gs,min(e*vs,max(2*e,e+vs-1))) if k>=6 else e*gs
    c=3 if k>=4*s+2 else 4
    w=min((M-1)//d+1,both//d+2+2*(s+2))
    m=(w+s)*v
    D=min(e*vs,2*e+m)
    T=max((2*s-1)*m,D+(2*s-3)*w*v)+s*(g-1)
    return min(e*gs,d*D,T,(c+4*s-4)*e+s*(g-1),
               (c+2*s-2)*e+(3*s+2)*g,min(c*e,D)+2*w*g+s*(g-1))

def endsides(A,B,Z,E):
    """Outer and central widths for a side of length A with opposing radius B."""
    v=A*B-Z-E
    disc=v*v-4*Z*E
    if v<=0 or disc<=0:return None
    h=isqrt(disc)
    x=(A*B+Z-E-h)//(2*B)
    c=(A*B+E-Z-h)//(2*B)
    return x,c

class Geometry:
    def __init__(self,B,G,level=2):
        self.B=B;self.G=G;self.level=level
        n=B.N; o=G.hi
        self.A=(n-o+2-G.ha)//2
        self.T=(n-o+2+G.la)//2
        self.inside=joint_inside(B,G)
        self.main=main_moment(B.M,G.D)
        a,b=self.A,self.T
        q=isqrt(G.he)
        if min(a,b)<=q or (a-q)*(b-q)<=G.hz:
            q=isqrt((G.D-G.lo*(2*n+2-G.lo)-G.la**2)//4)
        self.mid=q if min(a,b)>q else INF
        # Triangular cover on J, when both sides have room.
        u=isqrt(2*G.hz)
        self.outside=min(B.M,o+u) if u<min(a,b) else B.M
        self.near_cache={0:0}

    def near(self,s):
        if s not in self.near_cache:
            M=self.B.M;k=self.B.lower()
            self.near_cache[s]=sum(self.step(s,d) for d in range(1,(M-1)//(k-s-1)+1))
        return self.near_cache[s]

    def step(self,s,d,dbg=False):
        B=self.B;G=self.G; M=B.M;k=B.lower()
        A=self.A;T=self.T;mp=self.mid
        a=k-2*s-1;a0=a-1
        m=(s+1)*d;C=m+d
        o=G.hi;z=G.hz;e=G.he
        e0=ecap(B.N,M,s,k,d,G.D)
        if self.level>0:
            e0=min(e0,active((a-2)*d+2,o,z,M))
        full=outer_rows(M,k,s,d,e0)
        if not full or self.level<2 or min(A,T)<=m:return full
        mask=0
        if o>=(a0-1)*d+1:
            if min(A,T)<=C+mp or B.N-o<=(s+3)*d:return full
            mask=2*mp+1
        left=endsides(A,T-m,z,e)
        right=endsides(T,A-m,z,e)
        if left is None or right is None:return full
        x,c=left;y,t=right
        H=x+y
        if x and y:
            deg=min(T-m-e//(A-x),A-m-e//(T-y))
            if deg>0 and z<deg**2 and H<=2*deg:
                H=min(H,2*deg-ceilroot(4*(deg**2-z)))
        outer=min(e0,o+H)
        hit=2*mp+1 if A>x+mp and T>y+mp else INF
        outer0=outer_rows(M,k,s,d,outer,hit)
        if outer0>=full:return full
        ptr=mask*(o//a0)
        radii=[]
        for side,cc in ((A,c),(T,t)):
            tau=z//(side-cc)
            if not cc or o+tau<(a-1)*d+1:
                radii.append((0,0))
                continue
            radii.append((tau,cc))
            if not mask:
                ptr+=cc*((o+tau)//a)
            else:
                ptr+=max(0,cc-mp)*((o+tau)//a)
                ptr+=min(cc,mp)*max(0,(o+max(0,tau-d))//a0-o//a0)
        (da,ca),(db,cb)=radii
        if mask:
            cap=central_rows(M,k,s,d,mask,a0,o,0,0)
            ptr=min(ptr,cap+ca*((o+da)//a)+cb*((o+db)//a))
        if A>max(mp if mask else 0,ca)+C+db and T>max(mp if mask else 0,cb)+C+da:
            count=(max(mp,ca)+max(mp,cb)+1) if mask else ca+cb
            ptr=min(ptr,central_rows(M,k,s,d,count,a0 if mask else a,o,da,db))
        if dbg:print('step',d,'all',e0,full,'outer',outer,outer0,'central',mask,ca,cb,ptr)
        return min(full,outer0+ptr)

def estimate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    """Return an upper count, and a witness of which bound is best."""
    C=raytable(B.M)
    X=Geometry(B,G,level)
    k=B.lower();M=B.M
    best=(B.cost(1),1,'fixed')
    if k<4:return best
    w=u=u2=0
    for t in range(1,min((k-2)//3+1,limit)+1):
        m=X.near(t-1)
        w+=m;u+=(k-2*t)*m;u2+=(2*t-1)*m
        cap=C.costs(t,B.U)
        high=cap if B.through else C.costs(t,B.V)
        pair=(B.cost(t)+w)//t
        pair2=(X.outside*cap+high-cap+u2)//(t*t)
        best=min(best,(pair,t,'pair'),(pair2,t,'double'))
        if early is not None and best[0]<=early:return best
        if not dbg and m>=best[0] and t>=max(5,best[1]+2):break
        err=C.refined(k,t) if refined and level>=1 else t*C.event(k)
        for j in (0,1):
            L=k-1-t+j*(t-1)
            out=min(G.hi*M**4//4, (max(0,G.hi-1)*cap**2+high**2)*L*L)
            root=ceilroot(min(X.main,X.inside+out))+err
            cauchy=(root+(u if j else (k-1-t)*w))//(t*(k-1-t))
            best=min(best,(cauchy,t,'far'+str(j)))
            if early is not None and best[0]<=early:return best
        if dbg:print('t',t,'near',m,'costs',pair,pair2,cauchy,'best',best)
    return best
