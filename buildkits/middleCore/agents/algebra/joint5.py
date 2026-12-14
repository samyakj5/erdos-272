from joint2 import *
from paircost import compute
from event2 import profile
@lru_cache(None)
def ecost(n,t):
    return sorted(compute(n-1,t,7),reverse=True)
@lru_cache(None)
def exctot(n):
    return sum(compute(n-1,2,1))
def q(n,delta,o=0):
    r=1-o
    z=max(0,delta-.5*o+.25*o*o)
    a=(1-r*r)/2
    t=max(0,(4*r-2*sqrt(r*r+3*(z+3*a)))/3)
    q2=.25*o+r*a*a+6*a*r*z+4*r*z*z+z*t*((r-t/2)**2-(z+3*a))
    return min(1,2*sqrt(q2))
def options(n,k,delta,E,T,o=0):
    A=comb(n-1,2)*k
    B=(n-2)*k*k
    T=exctot(n)
    C=T*k
    total=0;U=0
    vals=[]
    for t in range(1,min(12,(k-2)//3+1)+1):
        cnt=near(n,k,t-1,delta,o)
        total+=cnt
        U+=cnt*(k-2*t)
        T=profile(n,k,t)[1]/t
        C=T*k
        err=ecost(n,t)
        cost=B+k*sum(err[i//2] for i in range(k))
        pc=cost*(k-2)/k/n**2
        Z= min(sqrt(n)*(n*n*.5*q(n,delta,o)+t*T),n*n*sqrt(pc*n*(3*delta+t*T/n**2)))
        if o>0:
            z=max(0,delta-o*(.5-.25*o))
            r=1-o
            base=1-r*r+2*z
            q2=sqrt(r*base**2+8*base*z*r+32/27*z*r**3+8*z*z*r)
            Z = min(Z,n*n*sqrt(n*(o*pc**2+(.5*q2+sqrt(r)*t*T/n**2)**2)))
        P=min(A+t*C,Z)
        clq=(P+U)/(t*(k-1-t));pair=(cost+total)/t
        hit=min(clq,pair)
        vals.append((hit,t))
        yield t,hit,cnt,clq,pair
        if t>=6 and vals[-1][0]>min(vals)[0]*1.05:break
def problem(n,k,delta,es,ofrac=0,dbg=False):
    o=ofrac*(1-sqrt(max(0,1-4*delta)))
    m=10**50
    for t,hit,cnt,clq,pair in options(n,k,delta,0,0,o):
        if dbg:print(t,*[round(y/n**2,5) for y in [hit,cnt,clq,pair]])
        if hit<m:m=hit;t0=t
    return ((m+k*n)/n**2-delta,k,t0,delta,round(ofrac,2))
def probe(es,n,deltas,ofs=(0,.5,1)):
    best=(-1,)
    for delta in deltas:
        ans=[]
        for k in range(int(.57*sqrt(n)),int(.9*sqrt(n)),max(2,int(.08*sqrt(n)))):
            for of in ofs:ans.append(problem(n,k,delta,es,of))
        best=max(best,max(ans))
    print(n,best,flush=True)
if __name__=='__main__':
 import sys
 ns=list(map(int,sys.argv[1:]));es=get_sample(max(ns))
 for n in ns: probe(es,n,[.02,.045,.06,.08,.10,.14])
