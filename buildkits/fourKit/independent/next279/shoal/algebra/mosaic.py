"""Residue-sensitive central charges in the witness and common-grid tests."""
from spectrum import *
import witnesshub as wh,flank as fk,field as fld
import center as cent
@lru_cache(128000)
def exact(D,rad):
    # Two exterior end segments in total length at most D.
    if rad<1:return D
    assert rad<=299
    return min(D*cent.capray(rad),D+wh.interest(300,D,rad)[1])
@lru_cache(240000)
def strip(a,o,z,e,mid):
    raw=fld.inner_data(a,o,z,e,mid)
    answer=[]
    for m,v,cap in raw:
        x,y=sorted((a-m,a-mid))
        if x>0 and x*y>z:
            c=z//x if z<=x*(y-x) else x+y-ceilroot(4*(x*y-z))
            cap=min(cap,exact(o+c,m+mid))
        answer.append((m,v,cap))
    return tuple(answer)
def bonus(X):
    B=X.B;G=X.G;M=B.M;k=B.K
    a=min(X.A,X.T)-X.mid
    if a<=0 or a*a<=G.hz:return 0
    r=min(2*(G.hz//a),2*a-ceilroot(4*(a*a-G.hz)))
    return max(0,M-B.V-k-exact(G.hi+r,min(M-1,2*X.mid)))

@lru_cache(150000)
def charge(n,V,j,d,D,o,z,R):
    a=d*D+1-o
    if min(a,R)<=0 or a*R<=z:return 0
    x,y=sorted((a,R))
    t=z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z))
    cap=exact(o+t,n-d*D-R)
    return sum(max(0,n-1-V-i-cap) for i in range(j))

fk.core=charge
blade.inner_data=strip
lantern.bounty=bonus
verifier.estimate=check
if __name__=='__main__':
    if march.sweep_group(*[int(x) for x in sys.argv if x.isdigit()]):sys.exit(2)

