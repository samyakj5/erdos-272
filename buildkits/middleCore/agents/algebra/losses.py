from math import comb,log,sqrt,ceil
from functools import lru_cache
from smallthreshold import T
def near_d(n,k,s,b,d,delta):
    a=k-2*s-1; L=k-s
    if b<L:return 0
    h=b//a;g=n//a
    z=min(.5,(a-2)*d/n)
    e=n if z*z<=2*delta else n*(z-sqrt(z*z-2*delta))
    w=min(b,e/d+2)
    M=(w+s)*h
    D=min(e*b/(k-3),2*e+(w+2*s)*h, h*e)
    if b<=2*L-s-2:D=min(D,e)
    tail=max((2*s+1)*M,D+(2*s-1)*M)+s*(g-1)
    direct=min(4*e,e*b/(k-3))+2*(w+s)*g
    best=direct
    for r in [3]:
        t=k
        band=0
        while t<=b+s and band<best:
            band+=min(e*b/(t-3),4*e)+2*min(r*t-1,w+s)*(n//(t-2*s-1))
            t*=r
        best=min(best,band)
    return min(tail,best,e*g)
def near(n,k,s,delta):
    if s==0:return 0
    if k<3*s+2:return 10**40
    total=0;d=1
    while d<=(n-1)//(k-s-1):
        b=(n-1)//d+1
        lo=d;d=(n-1)//(b-1)+1
        total+=near_d(n,k,s,b,lo,delta)*(d-lo)
    return total
def weighted(n,k,delta,Es=7,ell=4,weighted=True):
    A=comb(n-1,2)*k
    B=(n-2)*k*k
    E=Es*sqrt(n)*k*k
    C=T(n)*k
    q=sqrt(min(1.,ell*delta+12*delta**2))
    total=0;U=0
    vals=[]
    for t in range(1,(k-2)//3+2):
        cnt=near(n,k,t-1,delta)
        total+=cnt
        U+=cnt*(k-2*t)
        P=min(A+t*C,sqrt(n)*(n*n*.5*q+t*T(n)))
        if weighted:
            hit=min((P+U)/(t*(k-1-t)),(B+(t-1)*E+total)/t)
        else:hit=min(P/(t*(k-1-t))+cnt,(B+(t-1)*(E+cnt))/t)
        vals.append((hit,t))
        if t>=7 and vals[-1][0]>min(vals)[0]*1.075:break
    return min(vals)
def probe(n,deltas):
    for delta in deltas:
        ans=[]
        for k in range(int(.25*sqrt(n)),int(.95*sqrt(n)),max(2,int(.055*sqrt(n)))):
            hit,t=weighted(n,k,delta)
            ans.append(((hit+n*k)/n**2-delta,k,t))
        print(n,delta,max(ans),flush=True)
if __name__=='__main__':
 import sys
 for n in map(int,sys.argv[1:]): probe(n,[.0025,.01,.02,.03,.05,.08,.12])
