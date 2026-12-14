"""Centered incidence rank and witness cases at fixed short size."""
from sixty import *

@cache
def rawcover(M,k,H,V,t,j,u,v):
    c=cover_two(M,k,V,t,j,u,v)
    if H>k:c=min(c,star(M,t,V)+off(M,k,j,u,v,t))
    return c

@cache
def gram(M,k):
    c=(2*k-3)**2
    return M*(c-1)//(c-M) if c>M else INF

@cache
def actual(M,k,hm,case):
    # case k-2 is the unique possible large-overlap class
    if case==k-2:
        shells=4*((M-k)//(k-2))
        return shells+M+1,2
    assert case==2
    rank=gram(M,k)
    if hm>k:
        rank=min(rank,(M-1)*(M-2)//((k-1)*(k-2)))
        return rank+M-k,1
    assert M>=3*k+1
    return rank+M,3

@cache
def regularunits(N,M,k):
    def number(m,d):return max(0,2+(m-1)//d-k)
    return (sum(min(k,number(N,d))for d in range(2,(N-1)//(k-1)+1)),
            sum(min(2,number(M,d))for d in range(2,(M-1)//(k-1)+1)))

@lru_cache(40000)
def costs(B,t,mode):
    k=B.K
    base=B.cost(t)
    if mode<0:return min(base,adjcost(B,t))
    if mode==2:return base
    if mode:
        c=rawcover(B.M,k,B.H,B.V,t,mode,k,k)
    else:c=original_power(B,t)
    return min(base,c-t*(gain(B)-k))

def ranked(B,G,level=2,limit=8,dbg=False,early=None):
    k=B.K
    if B.branch!=1 or k<7 or B.through or not level:return (INF,0,'rank')
    assert k==B.U
    X=Geometry(B,G,level)
    Y=Geometry(replace(B,branch=2),G,level)
    unit,reg=regularunits(B.N,B.M,k)
    stop=min((k-2)//3+1,limit)
    hi=0;what=0
    near=[X.near(i)for i in range(1,stop)]
    few=[]
    for mode in (-1,0,2,k-2):
        used=near;rebate=0
        if mode>0:
            m,extra=actual(B.M,k,B.H,mode)
            r=reg+extra
            rebate=unit-r
            if not few:few=[Y.near(i)for i in range(1,stop)]
            used=[min(v,z+min(m-r,exception(B.M,k,i))) for i,(v,z) in enumerate(zip(near,few),1)]
        val,t=min(((costs(B,t,mode)+sum(used[:t-1]))//t-rebate,t) for t in range(1,stop+1))
        if dbg:print('mode',mode,'cost',val,t,'rebate',rebate,'near',used)
        if val>hi:hi=val;what=mode
        if early is not None and hi>early and not dbg:return (INF,0,'rank')
    return hi,what,'rank'

def rankpass(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=sixty(B,G,limit,level,refined,dbg,early)
    if early is not None and old[0]<=early:return old
    return min(old,ranked(B,G,level,limit,dbg))
if __name__=='__main__':
    from day import cases2
    for fn in ('c160','c184','f160'):
        for B,G in cases2(fn):
            if B.branch!=1:continue
            Q=(B.budget4()+G.minimum(B.N))//4
            print(B.K,B.H,'target',Q,'difference',ranked(B,G,dbg=True)[0]-Q,flush=True)
