"""Restriction from almost coincident k-members."""
from hull import *
import joint290, hull as hull_module
from toll import charged as star
joint290.star=hull_module.star=star

@lru_cache(20000)
def power(B,t):
    M=B.M;k=B.K;h=B.V
    assert k>=7
    c=star(M,t,k)
    z=star(M,t,h)
    # Interior intersections.
    terms=[cover_two(M,k,h,t,j,k,k) for j in range(3,k-2)]
    # Common set of size k-2, and a witness meeting it partially.
    j=k-2
    for b in range(1,j):
        v=z+(b-1)*c-k*comb(b,2)+(j-b)*star(M,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
        terms.append(v+2*star(M,t,2)-2*(2*j+1))
    # Two cores supported by two members each.
    for u in (k-2,k-1):
        for v in range(u,k):
            extra=((k-u)**2+(k-v)**2)*star(M,t,1)
            if u==k-2 and B.H<=k:
                terms.append(extra+min(u*star(M,t,v)-v*comb(u,2),v*star(M,t,u)-u*comb(v,2)))
            for j in (1,2):
                terms.append(extra+cover_two(M,k,h,t,j,u,v))
    return max(terms)

@lru_cache(60000)
def chosen_singles(M,k,s):
    """Cores intersecting in at most two points."""
    L=k-s
    value=0
    for d in range(1,(M-1)//(L-1)+1):
        a,r=divmod(M,d)
        value+=r*((a-1)//(L-2))+(d-r)*((a-2)//(L-2))
    return value

@lru_cache(60000)
def exception(M,k,s):
    return max(M-2+k+1,(k+1)*(M//(k-1)))+chosen_singles(M,k,s)

def structured(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=hull(B,G,limit,level,refined,dbg,early)
    if early is not None and old[0]<=early:return old
    k=B.K;M=B.M
    if k<7 or B.branch!=1:return old
    X=Geometry(B,G,level)
    Y=Geometry(replace(B,branch=2),G,level)
    wp=ws=w2=0
    heavy=light=old
    stop=min((k-2)//3+1,limit)
    for t in range(1,stop+1):
        if t>1:
            v=X.near(t-1)
            z=min(v,Y.near(t-1)+exception(M,k,t-1))
            wp+=v;ws+=z;w2+=(2*t-1)*z
        heavy=min(heavy,((power(B,t)+wp)//t,t,'power'))
        light=min(light,((B.cost(t)+ws)//t,t,'light'))
        cap=star(M,t,k)
        ext=G.hi*cap+(star(M,t,B.V)-cap if G.hi else 0)
        edge=G.hz*star(M,t,1)//(k-1-t)
        light=min(light,((ext+edge+w2)//(t*t),t,'lightedge'))
        if dbg:print('strength',t,power(B,t),B.cost(t),wp,ws,heavy,light)
        if early is not None and max(heavy,light)[0]<=early:return max(heavy,light)
    return max(heavy,light)

verifier.estimate=structured

def failed14():
    for n,h,d,o,z,e,a in [
       (290,14,65096,86,3564,1445,49),(290,15,66416,92,3760,1301,33),(292,14,62072,73,3490,2304,38)]:
        yield Joint(n,n+1,14,14,h,h,False,1),Geo(d,o,o,z,z,e,e,a,a)
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for B,G in failed14():
            print(B,(B.budget4()+G.minimum(B.N))//4,structured(B,G,dbg=True),flush=True)
