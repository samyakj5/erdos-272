"""Count a family of size-seven witnesses through a repeated five-term progression."""
from gum121 import *
import gum121 as prior
from math import comb

@cache
def dense(B,t):
    n=B.M;k=8;j=6
    terms=[rawcover(n,k,k,k,t,5,7,7)]
    for b in range(1,j):
        v=b*star(n,t,k)-k*comb(b,2)+(j-b)*star(n,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
        terms.append(v+star(n,t,1)-j)
    return max(terms)

def short_limit(B,X):
    n=B.M
    if X.G.hi==0:return min(n-5,max(16,n-min(X.A,X.T)+6))
    return n-5

def separated(B,X,L,W,upper,given,goal,dbg=False):
    if given or L!=8 or upper<=goal:return ordinary_subtract(B,X,L,W,upper,given,goal,dbg)
    assert B.K==B.U==B.H==B.V==8 and B.branch==1 and not B.through
    rho=lantern.bounty(X)
    b=min(upper,min((other_short(B,t)-(B.N-2)-rho+w)//t for t,w in enumerate(W,1)))
    one=ordinary_subtract(B,X,L,W,b,0,goal,dbg)
    s=short_limit(B,X)
    p=gain(B)-s
    val=min(upper,min((dense(B,t)-rho-t*gain(B)+(t-1)*s+3+w)//t for t,w in enumerate(W,1)))
    two=ordinary_subtract(B,X,L,W,val,p,goal,dbg)
    if dbg:print('split',b-goal,val-goal,p,one-goal,two-goal)
    if two>goal:
        n=B.N
        U=nr.inner_near(X,1)
        G=X.G
        fee=smaller(n,8,G.hi,G.hz,min(X.A,X.T))
        region=tariff.projected(n,n,G)
        pg=region[0]+fee if region else -INF
        ex=pg+extra(n)+20*U+48*s+(17*(dense(B,2)-rho-s+3)+1)//2
        held=[]
        for rep in range(7):
            base=tariff.baseline(B,L,48,held)
            u=(4*((ex-base)//48+2)+1+B.budget4())//4+1
            two=min(two,max(u,goal))
            if dbg:print('dense48',rep,u-goal,ex,base,sum(held))
            if two<=goal:break
            allow=[(goal+p+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=stepcosts(B,G,L,allow)
            if held:vals=[max(a,b)for a,b in zip(vals,held)]
            if vals==held:break
            held=vals
    return max(one,two)
prior.short_split=separated
