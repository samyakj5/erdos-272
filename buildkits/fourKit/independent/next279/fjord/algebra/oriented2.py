from oriented import *
def chosen(M,k,s,d,E,R,w,safe):
    if E<=0 or R<=0:return 0
    a=k-2*s-1
    v=up(R,d)//a;g=R//a
    if not g or not v:return 0
    if s==1 and safe and k>=6:
        return max(g,min(E*v,max(2*E,E+v-1)))
    b=s-safe; c=3 if k>=4*s+2 else 4
    m=(w+s)*v
    D=min(E*v,2*E+m)
    w0=0 if not b else w
    big=min(w0*g,(d-1)*w0*v,(2*b-1)*w0*v+s*(g-1))
    if s==1:big=min(big,max(g,w0*v))
    if not b:big=s*(g-1)
    T=max(m*(2*b+1)+s*(g-1),D+big)
    return min(d*D,E*g,T,min(D,c*E)+2*min(w0*g,2*E*b,E*b+(s+1)*g)+s*(g-1))

def more(self,s,d,dbg=False):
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
    def side(A0,T0,oSide,wider,sign):
        R=min(M-A0,(M-G.lo-1+(G.ha if sign==1 else -G.la))//2+oSide)
        emax=(M-G.lo-1+(G.ha if sign==-1 else -G.la))//2
        req=(a-1)*d+1
        if R<req:return 0,0
        e=min(e0,M-T0)
        E=min(e,M-G.lo-T0,emax)
        if req>oSide:
            E=min(E,z//(req-oSide))
            e=min(e,o+E)
        w=s+up(oSide,d)
        v=chosen(M,k,s,d,E,R,w,False)
        safe=min(E,max(0,emax-s*d))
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
        risk=min(e0,o+2*s*d)
        u=sidecap(M,k,s,d,risk,M,up(o,d)+2+2*s)
        v=min(v,tail+safe+u)
    if dbg:print('orient',s,d,original,v,'tail',tail,'out',outside)
    return min(original,v)
Geometry.step=more
if __name__=='__main__':
 for n,k in [(200,11),(350,15),(500,17),(550,18),(600,18),(650,19)]:
    print(test(n,k,k,.16,.5,.7),flush=True)
    print(test(n,k,k,.14,0,.85),flush=True)
