from plus import *
base_step=Geometry.step
@lru_cache(300000)
def sidecap(M,k,s,d,e,R,w):
    if not e:return 0
    a=k-2*s-1;L=k-s
    b=(M-1)//d+1
    T=sum(phi[r] for r in range(2,s+2) if d%r==0)
    # At most two thick overlaps per residue.
    q=1 if s==1 else 2*s
    g=min(M//a,(M+q*T)//(L-1))
    v=min(b//a,(b+(q if T else 0))//(L-1))
    w=min(b,w)
    g=min(g,R//a)
    v=min(v,up(R,d)//a)
    if min(g,v)<=0:return 0
    occ=d
    c=3 if k>=4*s+2 else 4
    D=min(e*v,e*b//(k-3),2*e+(w+s)*v)
    if b<=2*L-s-2:D=min(D,e)
    m=(w+s)*v
    big=min((2*s-1)*w*v+s*(g-1), w*g, (occ-1)*w*v)
    if s==1:big=min(big,max(g,w*v))
    tail=max((2*s+1)*m+s*(g-1),D+big)
    direct=min(c*e,D)+2*w*g+s*(g-1)
    best=min(occ*D,e*g,tail,direct)
    if s==1 and L>=5:
        conflict=2 if d%2 else 3
        hi=min(e,w+2*conflict+1)
        if L>=9:hi=min(hi,(2*conflict+1)*(2+2*(b-1)//(L-3)))
        best=min(best,2*e+hi+min(e,2*conflict+3)+max(0,g-4))
    if s==1:
        return min(best,(c+2)*e+5*g)
    caps=[0]+[sidecap(M,k,i,d,e,R,w) if b>=k-i else 0 for i in range(1,s)]
    sw=sum(caps)
    best=min(best,(e*g+sw)//s)
    # weighted class occupancy
    Dw=min(e*v,2*e+s*m)
    best=min(best,max((2*s+1)*m+s*(g-1), min(D,(Dw+sw)//s)+big))
    core=min(c*e,Dw)
    # sums that bound the fringe-to-core incidences
    A1=2*s*g; B1=2*e+3*s*g+1-s
    A2=0; B2=2*min(2*e,w*g)+s*(g-1)
    # surplus incidence g*(Z+q*T*e) over e*Z
    A3=2*max(0,q*T-1)*g*e;B3=2*e+2*g+s*(g-1)
    # if m label lists in all, let E<=e; E*Z+(qT-1)gE <= e*Z+(qT-1)+g*e
    cases=[(core+A1,B1,0),(core,B2,0),(core,B3,A3)]
    for A,B,a0 in cases:
        C=A+B
        ans=(C+isqrt(C*C+(s-1)*B*B+4*a0))//2
        best=min(best,ans)
        # use cumulative constraints for actual W_{i}
        if 2*best<2*caps[1]+B:continue
        # for a fixed initial segment apply completed squares
        term=0
        cnt=0
        for i in range(1,s):
            dist=2*(best-caps[i])-B
            if dist<=0:continue
            # tangent lower bound to 4*(Mi-B/2)^2 at Mi=best-caps[i]
            term+=dist*(4*best-dist)
            cnt+=dist
        c2=C-cnt
        best=min(best,(c2+isqrt(c2*c2+(s-1)*B*B+4*a0+term))//2)
    return best

def orientation(self,s,d,dbg=False):
    original=base_step(self,s,d,dbg)
    B=self.B;G=self.G;k=B.lower();M=B.M
    n=B.N;A=self.A;T=self.T;mp=self.mid
    a=k-2*s-1; a0=a-1
    m=(s+1)*d;C=(s+2)*d
    o=G.hi;z=G.hz
    if min(A,T)<=m or self.level<2:return original
    if d%2==0 and z>=min((A-2*d+2)*(T-d+1),(T-2*d+2)*(A-d+1)):return original
    tail=0
    if o>=(a0-1)*d+1:
        if min(A,T)<=C+mp or n-o<=(s+3)*d:return original
        tail=central_rows(M,k,s,d,2*mp+1,a0,o,0,0)
    outside=slim(M,k,s,d,o,2*mp+1 if mp<INF else INF)
    rem=original-tail-outside
    if rem<=0:return original
    e0=min(ecap(B.N,M,s,k,d,G.D),active((a-2)*d+2,o,z,M))
    w=s+up(o,d)
    val=tail+outside
    for A0,T0 in [(A,T),(T,A)]:
        R=M-A0
        req=(a-1)*d+1
        if R<req:continue
        e=min(e0,M-T0)
        if req>o:e=min(e,o+z//(req-o))
        val+=sidecap(M,k,s,d,e,R,w)
    if dbg:print('orient',s,d,original,val,'tail',tail,'out',outside)
    return min(original,val)
Geometry.step=orientation

if __name__=='__main__':
 for n,k in [(200,11),(350,15),(500,17),(550,18),(600,18),(650,19)]:
    print(test(n,k,k,.16,.5,.7),flush=True)
    print(test(n,k,k,.14,0,.85),flush=True)
