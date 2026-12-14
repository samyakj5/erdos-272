from math import sqrt,comb,ceil,isqrt
from central2 import cliquecap,get_sample
def ferrers(n,a,d,delta,o):
    target=(a-2)*d+2
    t=target-o
    if t<=0:return n
    M=max(0,delta*n*n-o*(n*.5-o*.25))
    W=2*t-2*sqrt(t*t-M) if M<t*t else M/t+t
    e=min(n,W+o)
    v=min((a-2)*d,(n+1)//2)
    if v*v>2*delta*n*n:
        e=min(e,v-sqrt(v*v-2*delta*n*n))
    return e
def fkg(n,k,s,d,delta):
    if delta>=.25:return n,n
    A=n*(1-sqrt(1-4*delta))
    H=n*(.5-sqrt(delta))
    l=(s+2)*d
    e=n
    if k>=3*s+3 and H>l:e=min(n,A*n/(H-l))
    if (k-2*s-2)*d+1<=A:e=n
    return e,A
def costs(n,k,s,d,e):
    a=k-2*s-1; L=k-s
    b=(n-1)//d+1
    v=b//a;g=n//a
    w=int(min(b,e/d+2))
    M=(w+s)*v
    D=min(v*e,e*b/(k-3),2*e+(w+2*s)*v)
    if b<=2*L-s-2:D=min(D,e)
    tail=max((2*s+1)*M,D+(2*s-1)*M)+s*(g-1)
    direct=min(4*e,e*b/(k-3))+2*(w+s)*g
    best=min(tail,direct,cliquecap(e,s,g),e*g)
    return best
def near(n,k,s,delta,oo=0):
    if s==0:return 0
    if k<3*s+2:return 10**40
    total=0
    for d in range(1,(n-1)//(k-s-1)+1):
        e=min(ferrers(n,k-2*s-1,d,delta,oo*n), fkg(n,k,s,d,delta)[0])
        total+=costs(n,k,s,d,e)
    return total
def q(n,delta,oo=0):
    z=max(0,delta-oo*(.5-.25*oo));r=1-oo
    base=1-r*r+2*z
    return min(1,sqrt(oo+r*base**2+8*base*z*r+32/27*z*r**3+8*z*z*r))
def options(n,k,delta,E,T,o=0):
    A=comb(n-1,2)*k
    B=(n-2)*k*k
    C=T*k
    total=0;U=0
    vals=[]
    for t in range(1,min(12,(k-2)//3+1)+1):
        cnt=near(n,k,t-1,delta,o)
        total+=cnt
        U+=cnt*(k-2*t)
        P=min(A+t*C,sqrt(n)*(n*n*.5*q(n,delta,o)+t*T))
        clq=(P+U)/(t*(k-1-t));pair=(B+(t-1)*k*k*E+total)/t
        hit=min(clq,pair)
        vals.append((hit,t))
        yield t,hit,cnt,clq,pair
        if t>=6 and vals[-1][0]>min(vals)[0]*1.045:break
def problem(n,k,delta,es,ofrac=0,dbg=False):
    T=sum(es[:n])
    E=sum((sorted(es[:n],reverse=True)[i//2]) for i in range(k))/k
    o=ofrac*(1-sqrt(max(0,1-4*delta)))
    m=10**50
    for t,hit,cnt,clq,pair in options(n,k,delta,E,T,o):
        if dbg:print(t,*[round(y/n**2,5) for y in [hit,cnt,clq,pair]])
        if hit<m:m=hit;t0=t
    return ((m+k*n)/n**2-delta,k,t0,delta,round(ofrac,2))
def probe(es,n,deltas,ofs=(0,.5,1)):
    best=(-1,)
    for delta in deltas:
        ans=[]
        for k in range(int(.32*sqrt(n)),int(1.2*sqrt(n)),max(1,int(.04*sqrt(n)))):
            for of in ofs:
                ans.append(problem(n,k,delta,es,of))
        best=max(best,max(ans))
    print(n,best,flush=True)
if __name__=='__main__':
 import sys
 ns=list(map(int,sys.argv[1:]));es=get_sample(max(ns))
 for n in ns: probe(es,n,[.01,.025,.045,.06,.08,.10,.14])
