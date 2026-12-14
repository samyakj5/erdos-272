from math import comb,log,sqrt,ceil
from smallthreshold import T
from losses import near_d
def cliquecap(e,s,g):
    B=4*e+1+s*g
    C=4*e+B
    return (C+sqrt(C*C+(s-1)*B*B))/2

def near_one(n,k,s,b,d,delta,e,j):
    a=k-2*s-1;L=k-s
    v=b//a;g=n//a
    z=min(.5,(a-2)*d/n)
    e=min(e,n if z*z<=2*delta else n*(z-sqrt(z*z-2*delta)))
    w=min(b,e/d+2)
    M=(w+s)*v
    D=min(e*b/(k-3),2*e+(w+2*s)*v, v*e)
    if b<=2*L-s-2:D=min(D,e)
    tail=max((2*s+1)*M,D+(2*s-1)*M)+s*(g-1)
    direct=min(4*e,e*b/(k-3))+2*(w+s)*g
    best=min(direct,tail,e*g,cliquecap(e,s,g))
    for r in [3]:
        t=k;band=0
        while t<=b+s and band<best:
            band+=min(e*b/(t-3),4*e)+2*min(r*t-1,w+s)*(n//(t-2*s-1))
            t*=r
        best=min(best,band)
    return best
def near_two(n,k,s,b,d,delta,e,j):
    a=k-2*s-1; L=k-s
    if (a-1)*d+1>e:return 0
    w=min(b,e/d+2)
    v=int(w//a);g=int(e//a)
    M=(w+3*s+2)*v
    D=min(j*v,2*j+(w+4*s+2)*v)
    if s==1:tail=max(M+s*(g-1),D)
    else: tail=max((2*s-1)*M,D+(2*s-3)*M)+s*(g-1)
    direct=min(4*j,j*v)+2*(w+2*s+1)*g
    best=min(direct,tail,j*g,(4*(1+s)*j+s*g))
    for r in [3]:
        t=k;band=0
        while t<=w+2*s+1 and band<best:
            band+=min(j*w/(t-3),4*j)+2*min(r*t-1,w+2*s+1)*(e//(t-2*s-1))
            t*=r
        best=min(best,band)
    return best
def near(n,k,s,delta):
    if s==0:return 0
    if k<3*s+2:return 10**40
    total=0;d=1
    e=sqrt(2*delta)*n+1;j=e+1
    a=k-2*s-1
    sep=n*(.5-sqrt(5*delta))
    good=a>=3 and (s+1)*e/(a-2)+1<=sep and (s+2)*e/(a-2)<=n-e
    while d<=(n-1)//(k-s-1):
        b=(n-1)//d+1
        lo=d;d=(n-1)//(b-1)+1
        u=near_d(n,k,s,b,lo,delta)
        r=min(.5,(a-2)*lo/n)
        label=n if r*r<=2*delta else n*(r-sqrt(r*r-2*delta))
        u=min(u,cliquecap(label,s,n//a))
        if good or sep>=(s+1)*(d-1)+1 and (s+2)*(d-1)<=n-e:
            u=min(u,near_one(n,k,s,b,lo,delta,e,j)+near_two(n,k,s,b,lo,delta,e,j),4*(1+s)*(2*sqrt(delta)*n+1)+s*n/a)
        total+=u*(d-lo)
    return total
def get_sample(N=50000):
    w=[0]*(N+1);e=w.copy()
    for i in range(2,N+1):
        if not w[i]:
            for z in range(i,N+1,i):w[z]+=1
        for z in range(i,N+1,i):e[z]+=2*w[i]+(w[i]>1)
    return e
def weighted(n,k,delta,E,T):
    A=comb(n-1,2)*k
    B=(n-2)*k*k
    C=T*k
    q=sqrt(min(1.,2*delta+24*delta**2))
    total=0;U=0
    vals=[]
    for t in range(1,(k-2)//3+2):
        cnt=near(n,k,t-1,delta)
        total+=cnt
        U+=cnt*(k-2*t)
        P=min(A+t*C,sqrt(n)*(n*n*.5*q+t*T))
        hit=min((P+U)/(t*(k-1-t)),(B+(t-1)*k*k*E+total)/t)
        vals.append((hit,t))
        if t>=7 and vals[-1][0]>min(vals)[0]*1.075:break
    return min(vals)
def probe(es,n,deltas):
    E=max(es[:n]);T=sum(es[:n])
    best=(-1,)
    for delta in deltas:
        ans=[]
        for k in range(int(.24*sqrt(n)),int(.95*sqrt(n)),max(2,int(.035*sqrt(n)))):
            hit,t=weighted(n,k,delta,E,T)
            ans.append(((hit+n*k)/n**2-delta,k,t,delta))
        best=max(best,max(ans))
    print(n,best,flush=True)
if __name__=='__main__':
 import sys
 ns=list(map(int,sys.argv[1:]));es=get_sample(max(ns))
 for n in ns: probe(es,n,[.0025,.01,.02,.03,.04,.05,.08,.12])
