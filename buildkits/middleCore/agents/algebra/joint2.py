from joint import *
from functools import lru_cache
def triplelabel(e,b,L,g):
    if L<9:return 1e40
    # conflicts, all counts do not have to be maximized together
    reps=9*min(2+2*b/(L-3),e)
    return 2*e+reps+g+12
def clique2(e,s,g):
    # sum m_i^2<=3em + 2eZ + 2sg(Z+m) +s(g-1)Z + Z
    B=2*e+3*s*g-s+1
    C=B+3*e+2*s*g
    return (C+sqrt(C*C+(s-1)*B*B))/2
def near(n,k,s,delta,oo=0):
    if not s:return 0
    a=k-2*s-1; L=k-s
    tot=0;g=n//a
    for d in range(1,(n-1)//(L-1)+1):
        e=ferrers(n,a,d,delta,oo*n)
        b=(n-1)//d+1
        v=b//a
        w=int(min(b,e/d+2))
        M=(w+s)*v
        D=min(v*e,e*b/(k-3),2*e+(w+2*s)*v)
        if b<=2*L-s-2:D=min(D,e)
        if s==1:tail=max(3*M,D+g-1,g-1+D,M+M+g-1)
        else:tail=max((2*s+1)*M,D+(2*s-1)*M)+s*(g-1)
        direct=min(4*e,e*b/(k-3))+2*(w+s)*g
        best=min(tail,direct,cliquecap(e,s,g),e*g,d*D,clique2(e,s,g))
        if s==1:best=min(best,triplelabel(e,b,L,g))
        tot+=best
    return tot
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
        for k in range(int(.5*sqrt(n)),int(1.1*sqrt(n)),max(2,int(.06*sqrt(n)))):
            for of in ofs:
                ans.append(problem(n,k,delta,es,of))
        best=max(best,max(ans))
    print(n,best,flush=True)
if __name__=='__main__':
 import sys
 ns=list(map(int,sys.argv[1:]));es=get_sample(max(ns))
 for n in ns: probe(es,n,[.02,.045,.06,.08,.10,.14])
