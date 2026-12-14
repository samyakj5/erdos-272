"""Competition between nearest-pair classes at fixed spacing."""
from launch import *
from field import inner_data
from math import isqrt,comb
@lru_cache(120)
def tables(M,L,t,num,den):
    # unit price num/den on allowance d, charge min(d,t*r)-num/den*d.
    assert 0<=num and den>=1
    ar=[]; br=[]
    for g in range(2,M):
        ell=max(1,L-1-(M-1)//g)
        best=alt=-10**9
        A=[0]*(M+1);B=[0]*(M+1)
        for d in range(M,-1,-1):
            size=min(d,t*(d//ell))
            # A complement of total length d has at most ceil((d+g-1)/g) points on a g-grid.
            cap=(d+2*g-2)//g
            best=max(best,size*den-num*d)
            alt=max(alt,min(size,t*(cap+isqrt(d)))*den-num*d)
            A[d]=best;B[d]=alt
        ar.append(A);br.append(B)
    return ar,br
@lru_cache(180000)
def tops(M,L,t,num,den,o,m,h):
    A,B=tables(M,L,t,num,den)
    res=0
    i=m;j=m+1
    while h:
        if i>=M-2 and j>=M-2:
            # There are fewer than h potential cells. Pad empty cells with price -o*num.
            res-=num*o*h
            break
        if i<M-2 and (j>=M-2 or A[i][o]>=B[j][o]):
            res+=A[i][o];i+=1;h-=1
        else:
            use=min(h,j-m)
            res+=B[j][o]*use;j+=1;h-=use
    return res
@lru_cache(170000)
def holes(a,z,e):
    Q=a-1
    while Q>0 and Q*Q>e and (a-Q)*(a*Q-e)<=Q*z:Q-=1
    if Q*Q<=e or Q<=0:return ()
    mmax=2*Q-ceilroot(4*(Q*Q-e))
    return tuple(e-m*Q+m*m//4 for m in range(mmax+1))
def clash(X,t,early=0,dbg=False):
    B=X.B;G=X.G
    a=min(X.A,X.T);o=G.hi;M=B.M;k=B.K
    E=inner_data(a,o,G.hz,G.he,X.mid)
    if not E:return INF
    P=holes(a,G.hz,G.he)
    U=star(M,t,k);V=star(M,t,B.V)
    assert len(E)==len(P)
    best=0
    for m,v,cap in E:
        h=P[m]
        assert 0<=h and v>=o*h
        base=V+m*U-(m+1)*max(0,M-B.V-1-cap)-(k-1)*comb(min(m,2*M//25)+1,2)
        if base+v<=max(early,best):continue
        old=v
        if not early or base<=max(early,best) or dbg:
            for num,den in [(1,1),(1,2),(1,4),(0,1)]:
                w=(tops(M,B.lower(),t,num,den,o,m,h)+num*v)//den
                assert w>=0
                old=min(old,w)
                if base+old<=max(early,best):break
        else:return INF
        if dbg:print('  clash',m,h,base,v,old,base+old)
        best=max(best,base+old)
        if early and best>early and not dbg:return INF
    return max(early,best)
def clash_try(B,G,early=None,dbg=False):
    X=Geometry(B,G,2)
    old=(INF,0,'')
    pre=X.near(1)
    for t in [2,1,3]:
        if t==1 and old[0]<INF and not dbg:continue
        if t==3 and B.lower()<8:continue
        r=pre if t==2 else 0 if t==1 else pre+X.near(2)
        goal=t*early-r if early is not None else 0
        if goal<0:continue
        v=clash(X,t,goal,dbg)
        old=min(old,((v+r)//t,t,'clash'))
        if early is not None and old[0]<=early:return old
    return old
def match(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=launch(B,G,limit,level,refined,dbg,early)
    if not level or (early is not None and old[0]<=early):return old
    return min(old,clash_try(B,G,early,dbg))
verifier.estimate=match
def logs(fn):
    for line in open(fn):
        if 'Geo(' not in line:continue
        p=line.index(') ')+1;B=eval(line[:p]);q=line.index('Geo(');r=line.index(')',q)+1
        G=eval(line[q:r]);yield B,G
if __name__=='__main__':
 if '--test' in sys.argv:
    for B,G in logs('../tests/f160.log'):
        v,t,l=clash_try(B,G,dbg='--debug' in sys.argv)
        print(B.K,B.H,B.branch,B.pair,G.hi,G.hz,G.he,(G.minimum(B.N)+B.budget4())//4, v-(G.minimum(B.N)+B.budget4())//4,t,flush=True)
 else:run()
