"""Unused regular allowances from forbidden intersections at a length."""
from ranker import *

@cache
def independent(words,mask):
    if not words:return 0
    bit=words&-words
    rest=words-bit
    return max(independent(rest,mask),1+independent(rest&~(mask*bit),mask))
@cache
def opportunities(N,M,L):
    q={}
    for d in range(2,(N-1)//(L-1)+1):
        a=min(L,2+(N-1)//d-L)
        b=min(L,2+(M-1)//d-L)
        q[a,b]=q.get((a,b),0)+1
    return tuple(q.items())
@cache
def lost(N,M,L,mask):
    return sum(v*max(0,a-independent((1<<b)-1,mask)) for (a,b),v in opportunities(N,M,L))
def restrict(N,M,L,old,prices):
    v=old;mask=0
    for val,j in sorted(prices):
        if val>=v:break
        mask |= 1<<(L-j)
        v=min(v,max(val,old-lost(N,M,L,mask)))
    return v

@lru_cache(10000)
def overlaps(B,L,stop,short):
    k=B.K
    assert L in (k,k+1)
    gain0=gain(B)-k if short else 0
    return [(j,[cover_two(B.M,k,B.V,t,j,L,L)-t*gain0 for t in range(1,stop+1)])for j in range(1,L)]

def limit_size(B,L,W,old,short=False):
    prices=[(min((a+b)//t for t,(a,b) in enumerate(zip(z,W),1)),j)
            for j,z in overlaps(B,L,len(W),short)]
    return restrict(B.N,B.M,L,old,prices)

def rung1(B,G,level=2,limit=8,dbg=False):
    k=B.K
    if B.branch!=1 or k<7 or B.through or not level:return (INF,0,'rung')
    assert k==B.U
    X=Geometry(B,G,level)
    Y=Geometry(replace(B,branch=2),G,level)
    unit,reg=regularunits(B.N,B.M,k)
    stop=min((k-2)//3+1,limit)
    hi=0;what=0
    near=[X.near(i)for i in range(1,stop)]
    few=[Y.near(i)for i in range(1,stop)]
    for mode in (-1,0,2,k-2):
        used=near;rebate=0
        if mode>0:
            m,extra=actual(B.M,k,B.H,mode)
            r=reg+extra
            rebate=unit-r
            used=[min(v,z+min(m-r,exception(B.M,k,i))) for i,(v,z) in enumerate(zip(near,few),1)]
        W=[0]+list(accumulate(used))
        val=min((costs(B,t,mode)+w)//t-rebate for t,w in enumerate(W,1))
        if mode==0:val=limit_size(B,k,W,val,True)
        if dbg:print('mode',mode,'cost',val,'rebate',rebate,'near',used)
        if val>hi:hi=val;what=mode
    return hi,what,'rung'

def rung2(B,G,level=2,limit=8,dbg=False):
    if B.branch!=2 or B.K<7 or B.through or not level:return (INF,0,'rung')
    N=B.N;M=B.M;k=B.K;L=B.lower()
    X=Geometry(B,G,level);rho=bounty(X)
    stop=min((L-2)//3+1,limit)
    W=[0]+list(accumulate(X.near(i)for i in range(1,stop)))
    cost=INF
    for t,w in enumerate(W,1):
        term=B.cost(t)-rho
        if B.H==B.V==k and getattr(B,'pair',False):
            term=min(term,max(term-t*(M-2*k-1),rich(k,M,t)))
        cost=min(cost,(term+w)//t)
    if B.H>k:
        U=Improved(N,M,k,k,B.H,B.V,True)
        Y=Geometry(U,G,level)
        A=max(0,S.m(N)-G.D//4+3)
        uc=seat_slots(M,N,L-1,B.V,A,G.hi,G.hz,M-G.lo,X.mid,min(X.A,X.T),B.H,k)
        R=star(M,2,B.V)+uc
        w=0
        for s in range(2,min((B.H-2)//3+1,limit)+1):
            if s>2:w+=Y.near(s-1)
            cost=min(cost,(s*R+2*(avoided(B,s)+w-rho))//(2*s))
    v=limit_size(B,L,W,cost)
    if dbg:print('rung2',cost,v)
    return v,L,'rung'

def rung(B,G,level=2,limit=8,dbg=False):
    return (rung1 if B.branch==1 else rung2)(B,G,level,limit,dbg)
if __name__=='__main__':
    from day import cases2
    for fn in ('c160','c184','f160','gt/151','gt/160','gt/184'):
        for B,G in cases2(fn):
            Q=(B.budget4()+G.minimum(B.N))//4
            v=rung(B,G)
            print(fn,B.K,B.H,B.branch,int(B.pair),'target',Q,'difference',v[0]-Q,v[1],flush=True)
