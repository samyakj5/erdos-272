"""Short witness charge for common one-label cores."""
from sharper import *
preTiny=Geometry.near

@cache
def slot_parameters(M,N,L):
    ret=[]
    for d in range(1,(M-1)//(L-1)+1):
        b=S.bnd(M,d)
        v=b//(L-1)
        j=(b-1)//(L-1)
        a=min(2,v)
        W=L-1 if d==1 else min((L-3)*d+1,max((L-4)*d+2,N+1-(L-1)*d))
        W2=d*(2*L-6)+2
        ret.append((d,v,j,a,W,W2))
    return ret
@lru_cache(50000)
def tinyslots(M,N,L,H,A,o,z,w,mid,side):
    E={}
    fee=0
    cap={}
    sep={}
    for d,v,j,a,W,W2 in slot_parameters(M,N,L):
        s=sep[d]=M-w+separator(w,A,d)
        q=E[d,1]=min(active(W,o,z,M),S.eligible(M,S.m(M)-A,W))
        cap[d,1]=min(s,q)
        if (S.bnd(M,d)-2)//(L-2)>=2:
            q=E[d,2]=min(active(W2,o,z,M),S.eligible(M,S.m(M)-A,W2))
            cap[d,2]=min(s,q) if a==2 else 0
        # Any eligible label misses central interval if cut holds
        if mid<side and W>o+z//(side-mid):
            j=min(j,2+(2*mid//d)//(L-1))
            v=min(v,2+(2*mid//d+1)//(L-2))
        C=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
        if d==1:fee+=C
        else:
            hub=C+max(0,v-a)
            few=2*a+max(0,v-a)
            leaves=min(H,d-1)
            many=v+(leaves-1)*j if leaves>=2 else 0
            fee+=max(hub+max(few,many),3*v)
    given=[]
    for a,b,c in edges(M,L):
        val=cap[a]+cap[b]-min(sep[b[0]],max(E[a],E[b]))-c
        if val>0:given.append((val,a,b))
    total=fee+sum(cap.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    return total

def tinylimit(X,s):
    val=preTiny(X,s)
    if s!=1 or X.B.lower()<5 or not X.level:return val
    B=X.B;G=X.G;M=B.M
    H=B.V if isinstance(B,Joint) or B.through else M
    A=max(0,S.m(B.N)-G.D//4+3)
    return min(val,tinyslots(M,B.N,B.lower()-1,H,A,G.hi,G.hz,M-G.lo,X.mid,min(X.A,X.T)))
Geometry.near=tinylimit
if __name__=='__main__':
    args=[int(x)for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for line in open('samplow.log'):
            p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
            if B.N>150 or delta<=0:continue
            v,t,form=steep(B,G)
            q=(B.budget4()+G.minimum(B.N))//4
            X=Geometry(B,G,2)
            print(B.N,B.K,B.H,B.branch,c-q,v-q,form,t,(preTiny(X,1),X.near(1)) if B.lower()>=5 else (),flush=True)
