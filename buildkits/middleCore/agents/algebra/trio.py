"""A one-label bound using the steps that support only k-members."""
"""A third small member that meets an intersection partially."""
from rungs import *

@lru_cache(40000)
def third(B,t):
    k=B.K;h=B.V;M=B.M
    r=k-int(B.H>k)
    best=0
    for j in range(2,k):
        u=k-j
        side=u*star(M,t,u)-u*u*(u+2*j-1)//2
        for b in range(1,j):
            c=star(M,t,h)+(b-1)*star(M,t,r)-r*comb(b,2)
            c+=(j-b)*star(M,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
            best=max(best,c+side)
    return best-t*(gain(B)-k)


@lru_cache(90000)
def tail_slots(M,N,L,H,A,o,z,w,mid,side,one=False):
    steps={}
    E={};cap={};sep={}
    fees=0
    for d,v,j,a,W,W2 in slot_parameters(M,N,L):
        pre=fees
        b=S.bnd(M,d)
        s=sep[d]=M-w+separator(w,A,d)
        q=E[d,1]=min(active(W,o,z,M),S.eligible(M,S.m(M)-A,W))
        e=min(s,q)
        r=E[d,2]=min(active(W2,o,z,M),S.eligible(M,S.m(M)-A,W2))
        e2=min(s,r) if a==2 else 0
        x,y=middle(M,N,L,d,b,o,z,A,W,W2,s,e,e2,False,side)
        if b<2*L-1:y=min(y,3 if d%2==0 else 0)
        cap[d,1]=x;cap[d,2]=y
        if mid<side:
            hidden=(o+z//(side-mid)-2)//d
            j=min(j,max(2+(2*mid//d)//(L-1),(hidden+2)//(L-2)))
            v=min(v,max(2+(2*mid//d+1)//(L-2),(hidden+2)//(L-2)))
        C=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
        if d==1:
            fees+=C
            continue
        hub=C+max(0,v-a)
        few=2*a+max(0,v-a)
        leaves=min(H,d-1)
        many=min(v+(leaves-1)*j,2*H) if leaves>=2 else 0
        fees+=max(hub+max(few,many),3*v)
        steps[d]=fees-pre+cap[d,1]+cap[d,2]
    tail=[d for d in steps if d*L>=M]
    notail=set(tail)
    given=[]
    for a,b,c in edges(M,L):
        if a[0] in notail or b[0] in notail:continue
        val=cap[a]+cap[b]-min(sep[b[0]],max(E[a],E[b]))-c
        if val>0:given.append((val,a,b))
    total=fees+sum(cap.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    extra=sorted((max(0,steps[d]-min(M-(L-1)*d,H+1))for d in tail),reverse=True)
    if not extra:return total
    k=L+1
    keep=extra[0] if one else max(min(3*k,sum(extra[:3])),min(extra[0]+k,sum(extra[:2])))
    return total-sum(extra)+keep

def taillimit(X):
    B=X.B;G=X.G;M=B.M
    A=max(0,S.m(B.N)-G.D//4+3)
    return tail_slots(M,B.N,B.K-1,B.V,A,G.hi,G.hz,M-G.lo,X.mid,min(X.A,X.T),B.H>B.K)
def priced(B,G,level=2,limit=8,dbg=False):
    if B.branch==2:return rung2(B,G,level,limit,dbg)
    k=B.K
    if B.branch!=1 or k<7 or B.through or not level:return (INF,0,'trio')
    assert k==B.U
    X=Geometry(B,G,level)
    Y=Geometry(replace(B,branch=2),G,level)
    rho=bounty(X)
    unit,reg=regularunits(B.N,B.M,k)
    stop=min((k-2)//3+1,limit)
    near=[X.near(i)for i in range(1,stop)]
    few=[Y.near(i)for i in range(1,stop)]
    W=[0]+list(accumulate(near))
    base=min((min(adjcost(B,t),B.cost(t)-rho)+w)//t for t,w in enumerate(W,1))
    heavy=min((min(original_power(B,t)-t*(gain(B)-k),B.cost(t)-rho)+w)//t for t,w in enumerate(W,1))
    heavy=limit_size(B,k,W,heavy,True)
    vals=[(base,-1,'trio'),(heavy,0,'trio')]
    m0=B.V if B.H>k else max(B.V,1+k*(k-1))
    q=taillimit(X)
    for mode in (2,k-2):
        m,extra=actual(B.M,k,B.H,mode)
        if mode==2 and B.H>k:m=min(m,B.M-k+B.V*((B.M-2)//(k-2)))
        r0=reg+extra
        for kind in (0,1):
            a=m if kind else min(m,m0)
            r=min(r0,a,reg if not kind else INF)
            used=[min(v,z+min(a-r,exception(B.M,k,i))) for i,(v,z) in enumerate(zip(near,few),1)]
            if mode==2 and used:used[0]=min(used[0],q)
            def bill(t):
                val=B.cost(t)
                if mode==k-2:val=min(val,rawcover(B.M,k,B.H,B.V,t,mode,k,k)-t*(gain(B)-k))
                if kind:val=min(val,third(B,t))
                return val-rho
            val,t=min(((bill(t)+sum(used[:t-1]))//t-unit+r,t)for t in range(1,stop+1))
            vals.append((val,2*mode+kind,'trio'))
            if dbg:print('mode',mode,kind,'cost',val,'t',t,'regular',unit,r,'near',near,used)
    if dbg:print('base',base,'heavy',heavy,'rho',rho,'tail',q)
    return max(vals)
