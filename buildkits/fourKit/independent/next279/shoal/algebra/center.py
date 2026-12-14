"""A forced payment at an interior pair."""
from tilt import *
from press import widthc

@cache
def capray(g):
    return max([1]+[widthc(x)+1 for x in range(1,g+1)])

def bounty(X):
    B=X.B;G=X.G;M=B.M;k=B.K
    a=min(X.A,X.T)-X.mid
    if a<=0 or a*a<=G.hz:return 0
    r=G.hz//a
    return max(0,M-B.V-k-capray(min(M-1,2*X.mid))*(G.hi+2*r))

@lru_cache(20000)
def rich(K,M,t):
    # Branch 2, h=k, k−1 overlap, >2k+1 k-members.
    j=K-1
    e=star(M,t,1)
    p=star(M,t,K)
    terms=[j*star(M,t,j)-j*comb(j,2)+2*e]
    for b in range(1,j):
        v=b*p-K*comb(b,2)+(j-b)*star(M,t,K-b)-(K-b)*(comb(j,2)-comb(b,2))
        terms.append(v+e-j)
    return max(terms)
def center(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    N=B.N;M=B.M;k=B.K;L=B.lower()
    X=Geometry(B,G,level);rho=bounty(X)
    old=(INF,0,'skip')
    if L>=5:
        shift=0
        if B.branch==1 and X.A>=k and X.T>=k and (X.A-k+2)*(X.T-k+2)>G.hz:
            if G.he<comb(k,2)-k:shift=1
        ww=0
        for t in range(1,min((L-2)//3+1,limit)+1):
            if t>1:ww+=X.near(t-1)
            term=B.cost(t)-rho
            if shift and k>=5:term=min(term,adjcost(B,t))
            if B.branch==2 and B.H==B.V==k and getattr(B,'pair',False):
                term=min(term,max(term-t*(M-2*k-1),rich(k,M,t)))
            old=min(old,((term+ww)//t,t,'center'))
            if dbg:print('center',t,term,ww,rho)
            if early is not None and old[0]<=early:return old
    if B.H>k and L>=5:
        U=Improved(N,M,k,k,B.H,B.V,True)
        Y=Geometry(U,G,level)
        A=max(0,S.m(N)-G.D//4+3)
        uc=seat_slots(M,N,L-1,B.V,A,G.hi,G.hz,M-G.lo,X.mid,min(X.A,X.T),B.H,k)
        R=star(M,2,B.V)+uc
        w=0
        for s in range(2,min((B.H-2)//3+1,limit)+1):
            if s>2:w+=Y.near(s-1)
            old=min(old,((s*R+2*(avoided(B,s)+w-rho))//(2*s),s,'discount'))
            if early is not None and old[0]<=early:return old
    return min(old,tilt(B,G,limit,level,refined,dbg,early))
verifier.estimate=center
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:survey(*args)
    else:
      for fn in ['pan.log','rods7.log']:
       for line in open(fn):
        if 'Geo(' not in line:continue
        p=line.index(') ')+1;B=eval(line[:p]);i=line.index('Geo(');j=line.index(')',i)+1;G=eval(line[i:j])
        v,t,form=center(B,G)
        print(B.K,B.H,B.branch,B.pair,v-(B.budget4()+G.minimum(B.N))//4,t,form)
