from oriented2 import *

def central_length(A,T,r,z,e,mp):
    R=min(A,T)-r-1
    if R<0:return INF
    q=isqrt(e)
    def length(u,val):
        if u<0 or (u+1)**2<=val:return INF
        j=isqrt(2*val)
        while (j+1)*(j+2)//2<=val:j+=1
        if j<=u:return j+1
        v=isqrt(2*((u+1)**2-val-1))
        while v*(v+1)>2*((u+1)**2-val-1):v-=1
        return 2*u+1-v
    best=length(R,z+e)
    if q<=R and (A-q)*(T-q)>z:
        h=(A+T-ceilroot((A-T)**2+4*z+4))//2
        best=min(best,length(min(R,h),e))
    return min(best,2*mp+1) if mp<=R else best

def cover_mask(N,M,G,m):
    V=N-G.hi+1-2*m
    U=M-G.lo+1
    b=min(G.ha**2+4*(G.hz+G.he),G.D-G.lo*(2*N+2-G.lo))+4*U
    return V-ceilroot(V*V-b) if V>0 and V*V>b+4*m*m else M

@lru_cache(80000)
def designated(M,k,s,d,e,w):
    if not e:return 0
    a=k-2*s-1
    L=k-s
    b=(M-1)//d+1
    T=sum(phi[r] for r in range(2,s+2) if d%r==0)
    q=1 if s==1 else 2*s
    g=min(M//a,(M+q*T)//(L-1))
    v=min(b//a,(b+(q if T else 0))//(L-1))
    w=min(b,w)
    c=3 if k>=4*s+2 else 4
    D=min(e*v,2*e+(w+s)*v)
    if b<=2*L-s-2:D=min(D,e)
    m=(w+s)*v
    big=min((2*s-1)*w*v+s*(g-1), w*g, (d-1)*w*v)
    if s==1:big=min(big,max(g,w*v))
    tail=max((2*s+1)*m+s*(g-1),D+big)
    direct=min(c*e,D)+2*w*g+s*(g-1)
    best=min(d*D,e*g,tail,direct)
    if s==1:
        if L>=5:
            conflict=2 if d%2 else 3
            hi=min(e,w+2*conflict+1)
            if L>=9:hi=min(hi,(2*conflict+1)*(2+2*(b-1)//(L-3)))
            best=min(best,2*e+hi+min(e,2*conflict+3)+max(0,g-4))
        return min(best,(c+2)*e+5*g)
    return min(best,min(D,c*e)+2*min(w*g,2*e*s,e*s+(s+1)*g)+s*(g-1))

def combined(self,s,d,dbg=False):
    B=self.B;G=self.G; M=B.M;k=B.lower()
    A=self.A;T=self.T;mp=self.mid
    a=k-2*s-1;a0=a-1
    m=(s+1)*d;C=m+d
    o=G.hi;z=G.hz;e=G.he
    e0=ecap(B.N,M,s,k,d,G.D)
    if self.level>0:
        e0=min(e0,active((a-2)*d+2,o,z,M))
    full=slim(M,k,s,d,e0)
    if not full or self.level<2 or min(A,T)<=m:return full
    if z<(A-2*d+2)*(T-2*d+2):m=d
    mask=0
    if o>=(a0-1)*d+1:
        if min(A,T)<=C+mp or B.N-o<=(s+3)*d:return full
        mask=2*mp+1
    left=endsides(A,T-m,z,e)
    right=endsides(T,A-m,z,e)
    H=INF
    if left is not None and right is not None:
        x,c=left;y,t=right
        H=x+y
    width=B.N-o+1
    upper=M-G.lo+1
    P=(width**2-G.ha**2-2*m*(width+G.ha))//4
    v=P-z-e
    w=v*v-4*z*e
    if P>0 and v>0 and w>0:
        den=2*P
        j=P+z-e-isqrt(w)
        h=P+e-z-isqrt(w)
        xx=(upper-G.la)*j//(2*den)
        yy=(upper+G.ha)*j//(2*den)
        cc=(upper-G.la)*h//(2*den)
        tt=(upper+G.ha)*h//(2*den)
        if H==INF:x,y,c,t=xx,yy,cc,tt
        else:x,y,c,t=min(x,xx),min(y,yy),min(c,cc),min(t,tt)
        H=min(x+y,upper*j//den)
    if H==INF or x>=A or y>=T or c>=A or t>=T:return full
    if x and y:
        deg=min(T-m-e//(A-x),A-m-e//(T-y))
        if deg>0 and z<deg**2 and H<=2*deg:
            H=min(H,2*deg-ceilroot(4*(deg**2-z)))
    outer=min(e0,o+H)
    hit=2*mp+1 if A>x+mp and T>y+mp else INF
    outer0=slim(M,k,s,d,outer,hit)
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
        cap=central_rows(M,k,s,d,min(mask,central_length(A,T,C,z,e,mp)),a0,o,0,0)
        ptr=min(ptr,cap+ca*((o+da)//a)+cb*((o+db)//a))
    if A>max(mp if mask else 0,ca)+C+db and T>max(mp if mask else 0,cb)+C+da:
        count=(max(mp,ca)+max(mp,cb)+1) if mask else ca+cb
        ptr=min(ptr,central_rows(M,k,s,d,count,a0 if mask else a,o,da,db))
    if dbg:print('step',d,'all',e0,full,'outer',outer,outer0,'central',mask,ca,cb,ptr)
    return min(full,outer0+ptr)

def more(self,s,d,dbg=False):
    original=combined(self,s,d,dbg)
    B=self.B;G=self.G;k=B.lower();M=B.M
    n=B.N;A=self.A;T=self.T;mp=self.mid
    a=k-2*s-1; a0=a-1
    m=(s+1)*d;C=(s+2)*d
    o=G.hi;z=G.hz
    if min(A,T)<=m or self.level<2:return original
    if d%2==0 and z>=min((A-2*d+2)*(T-d+1),(T-2*d+2)*(A-d+1)):return original
    sharp=z<(A-2*d+2)*(T-2*d+2)
    if sharp:m=d
    tail=0
    if o>=(a0-1)*d+1:
        j=central_length(A,T,C,z,G.he,mp)
        if j==INF or n-o<=(s+3)*d:return original
        tail=central_rows(M,k,s,d,j,a0,o,0,0)
    outside=slim(M,k,s,d,o,central_length(A,T,0,z,G.he,mp))
    e0=min(ecap(B.N,M,s,k,d,G.D),active((a-2)*d+2,o,z,M))
    if sharp:e0=min(e0,active((k-s-2)*d+1,o,z,M))
    agg=cover_mask(n,M,G,m)
    if o+agg<e0:
        original=min(original,tail+designated(M,k,s,d,o+agg,e0//d+2))
    if original<=tail+outside:return original
    def side(A0,T0,oSide,wider,sign):
        R=min(M-A0,(M-G.lo-1+(G.ha if sign==1 else -G.la))//2+oSide)
        emax=(M-G.lo-1+(G.ha if sign==-1 else -G.la))//2
        req=(k-s-2 if sharp else a-1)*d+1
        if R<req:return 0,0
        e=min(e0,M-T0)
        E=min(e,M-G.lo-T0,emax)
        if req>oSide:
            E=min(E,z//(req-oSide))
            e=min(e,o+E)
        w=(1 if sharp else s)+up(oSide,d)
        v=chosen(M,k,s,d,min(E,agg,(z+G.he+M)//(T0-m)),R,w,False)
        safe=min(E,max(0,emax-(d-1 if sharp else s*d)))
        v2=chosen(M,k,s,d,safe,R,w,True)
        u=min(v,sidecap(M,k,s,d,e,R,w)) if wider else v
        return u,v2
    val=0;safe=0
    for os in ([o] if o==0 else [o//2,o]):
        (x,y),(xx,yy)=side(A,T,os,True,1),side(T,A,(o if os==o//2 else o//2),True,-1)
        val=max(val,x+xx);safe=max(safe,y+yy)
    v=tail+outside+val
    # shifted mask [p-sd,p+sd] contributes at most 2s+1 grid hits
    if tail+safe<min(v,original):
        risk=min(e0,o+2*(d-1 if sharp else s*d))
        u=sidecap(M,k,s,d,risk,M,up(o,d)+2+2*(1 if sharp else s))
        v=min(v,tail+safe+u)
    if dbg:print('orient',s,d,original,v,'tail',tail,'out',outside)
    return min(original,v)
Geometry.step=more
