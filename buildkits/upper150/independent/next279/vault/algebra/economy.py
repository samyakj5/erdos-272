"""Refined one-label caps."""
from seated import *
@lru_cache(90000)
def seat_slots(M,N,L,H,A,o,z,w,mid,side,hmin=0,k=0):
    E={};cap={};sep={}
    fees=0
    for d,v,j,a,W,W2 in slot_parameters(M,N,L):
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
        if d==1 or b<hmin-1:
            fees+=C if b>=hmin-1 else 0
            continue
        hub=C+max(0,v-a)
        few=2*a+max(0,v-a)
        leaves=min(k or H,d-1)
        many=min(v+(leaves-1)*j,2*(k or H)) if leaves>=2 else 0
        fees+=max(hub+max(few,many),3*v)
    given=[]
    for a,b,c in edges(M,L):
        val=cap[a]+cap[b]-min(sep[b[0]],max(E[a],E[b]))-c
        if val>0:given.append((val,a,b))
    total=fees+sum(cap.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    return total

preSeat=Geometry.near
def economical(X,s):
    val=preSeat(X,s)
    if s!=1 or X.B.lower()<5 or not X.level:return val
    B=X.B;G=X.G;M=B.M
    H=B.V if isinstance(B,Joint) or B.through else M
    A=max(0,S.m(B.N)-G.D//4+3)
    return min(val,seat_slots(M,B.N,B.lower()-1,H,A,G.hi,G.hz,M-G.lo,X.mid,min(X.A,X.T)))
Geometry.near=economical

def economy(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=seat(B,G,limit,level,refined,dbg,early)
    if B.H<=B.K or B.lower()<5 or (early is not None and old[0]<=early):return old
    A=max(0,S.m(B.N)-G.D//4+3)
    Y=Geometry(Improved(B.N,B.M,B.K,B.U,B.H,B.V,True),G,level)
    uc=seat_slots(B.M,B.N,B.lower()-1,B.V,A,G.hi,G.hz,B.M-G.lo,Y.mid,min(Y.A,Y.T),B.H,B.K)
    R=star(B.M,2,B.V)+uc
    w=0
    for s in range(2,min((B.H-2)//3+1,limit)+1):
        if s>2:w+=Y.near(s-1)
        old=min(old,((s*R+2*(avoided(B,s)+w))//(2*s),s,'economy'))
    return old
verifier.estimate=economy
if __name__=='__main__':
    args=[int(x)for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for line in open('tinysample.log'):
            p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
            if B.N>150 or delta<=0:continue
            v,t,form=economy(B,G)
            q=(B.budget4()+G.minimum(B.N))//4
            print(B.N,B.K,B.H,B.branch,c-q,v-q,form,t,flush=True)
