"""Place the ordinary interval costs on the avoiders too."""
from rods import *

@lru_cache(10000)
def adjcost(B,t):
    # Low gain side of branch one, with >k short members.
    k=B.K;h=B.V;M=B.M
    def old(j,u,v):
        val=cover_two(M,k,h,t,j,u,v)
        if B.H>k:val=min(val,star(M,t,h)+off(M,k,j,u,v,t))
        return val
    terms=[old(j,k-2,k)for j in range(1,k-2)]
    terms.extend(old(j,k-1,k-1)-t*shortgain(B) for j in range(2,k-2))
    j=k-2
    for b in range(1,j):
        r=k-int(B.H>k)
        v=star(M,t,h)+(b-1)*star(M,t,r)-r*comb(b,2)+(j-b)*star(M,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
        terms.append(v+star(M,t,1)-j-t*shortgain(B))
    return max(terms)
def pocket(B,G,t,near,o,offc=False):
    M=B.M;k=B.K;L=B.lower()
    e=o*(star(M,t,k-1)-(k-1)) if offc else o*star(M,t,k)+(star(M,t,B.V)-star(M,t,k)if o else 0)
    u=shape(B,G,t)
    return min((e*y+u*z+sum(c*w for c,w in zip(C,near)))//d for y,z,C,d in prices(L,t))

def tilt(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=economy(B,G,limit,level,refined,dbg,early)
    if not level or (early is not None and old[0]<=early):return old
    N=B.N;M=B.M;k=B.K;L=B.lower()
    X=Geometry(B,G,2);o=G.hi
    if B.branch==1 and k>=5:
        near=[X.near(i) for i in range(1,(L-2)//3+1)]
        low=(adjcost(B,2)+near[0])//2
        rich=min(pocket(B,G,t,near,o)for t in range(2,min(3,L-2)+1))-gain(B)+k
        old=min(old,(max(low,rich),2,'raise'))
        if dbg:print('gain',low,rich)
        if early is not None and old[0]<=early:return old
    if B.H>k and B.H>=6:
        A=max(0,S.m(N)-G.D//4+3)
        U=Improved(N,M,k,k,B.H,B.V,True)
        Y=Geometry(U,G,level)
        uc=rootplus(M,N,L-1,B.V,A,o,G.hz,M-G.lo,min(X.A,X.T))
        R=min(star(M,1,B.V),(star(M,2,B.V)+uc)//2)
        nr=[Y.near(i)for i in range(1,(B.H-2)//3+1)]
        for t in range(2,min(3,B.H-2)+1):
            h=pocket(U,G,t,nr,o,True)
            old=min(old,(R+h,t,'away'))
            if dbg:print('away',t,nr,R,h)
            if early is not None and old[0]<=early:return old
    return old
verifier.estimate=tilt
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:survey(*args)
    else:
      for line in open('rods7.log'):
        if '(Geo(' not in line:continue
        p=line.index(') ')+1;B=eval(line[:p]);i=line.index('Geo(');j=line.index(')',i)+1;G=eval(line[i:j])
        if G.lo!=G.hi:continue
        v,t,form=tilt(B,G)
        print(B.K,B.H,B.branch,B.pair,v-(B.budget4()+G.minimum(B.N))//4,t,form)
