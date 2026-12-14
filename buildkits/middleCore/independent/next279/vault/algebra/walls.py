from visit import *
from slim import slim as outer
from strong import bnd,eligible
def one(M,k,d,e,e2):
    L=k-1;B=bnd(M,d)
    if B<L:return 0
    v=(B-2)//(L-2)
    a=min(2,v)
    j=(B-1)//(L-1)
    excess=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
    stars=excess
    if d>=2:
        stars+=max(2*a,a*(d-1))
        stars=max(stars,3*a)+d*(v-a)
    return e+(e2 if a==2 else 0)+stars
def bands(b,g,s,dbg=False):
    X=Geometry(b,g,2)
    k=b.lower();n=b.M
    v=X.outside;z=g.hz
    M=k-s
    ans=0;c=0;d0=0
    for d in range(1,(n-1)//(M-1)+1):
        curr=X.step(s,d)
        e=outer(n,k,s,d,v)
        if s==1:
            D=S.m(n)-max(0,S.m(b.N)-g.D//4+3)
            f=one(n,k,d,eligible(n,D,M-1 if d==1 else d*(M-4)+2),eligible(n,D,d*(2*M-6)+2))
            curr=min(curr,f)
            e=min(e,one(n,k,d,v,v))
        hit=min(curr,e)
        a=k-2*s-1
        tail=(v>=(a-1)*d+1 if b.N-v>=(s+2)*d else v>=(a-2)*d+2)
        new=curr if tail else hit
        c+=curr
        d0+=new;ans+=hit
        if dbg:print('d',d,'b',bnd(n,d),'old',curr,'new',new,'ifnoB',hit,'ifJ',outer(n,k,s,d,g.hi))
    return X.near(s),c,d0,ans
if __name__=='__main__':
 for b,g,v in survey():
    if b.K>=12:continue
    print('k h r',b.K,b.H,b.branch,Geometry(b,g,2).outside,*(bands(b,g,s,dbg=(b.K==11 and b.H==11 and b.branch==1)) for s in range(1,(b.lower()-2)//3+1)))
