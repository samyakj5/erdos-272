"""Fractional accounting for APs intersecting both witnesses. Every linear inequality is checked over the integers."""
from functools import cache
from lattice58 import cart
from dart3 import long
from math import gcd
PREC=10**5
@cache
def maxcount(m,u,L):
    return sum(min(s-u,m-s+1)for s in range(max(u+1,L),m+1))
@cache
def gridfee(n,g,d):
    u=g//d;R=n-g-1
    out=[10**6]*(R//d+1)
    for den,nu,w in cart(g):
        if u not in den:continue
        R0=w-sum((p-1)*min(2,R//(g//h))for h,p in nu.items())
        A=[i-sum((u%h==0 and i>=u//h) for h in nu)for i in range(R//d+1)]
        for k in range(len(A)):
            out[k]=min(out[k],R0+min(A[i]+A[k-i]for i in range(k//2+1)))
    return out
@cache
def grid(n,g,d,L):
    u=g//d;f=gridfee(n,g,d)
    charges=[0]*(n+1)
    for j,z in enumerate(f):
        num=maxcount(u+1+j,u,L)
        if num:charges[max(0,z)]=max(charges[max(0,z)],num)
    for i in range(n):charges[i+1]=max(charges[i+1],charges[i])
    return charges
@cache
def rows(n,L,maxd):
    table={}
    for g in range(1,n):
        cols={i-1:grid(n,g,i,L) for i in range(1,maxd+1)if g%i==0}
        for z in range(0,n-1):
            a=[0]*maxd
            for i,f in cols.items():a[i]=f[z]
            if any(a):table[tuple(a)]=min(z,table.get(tuple(a),z))
    return tuple(table.items())
def simplex(A,c):
    # propose LP variables. all slacks initially basic.
    H=[list(map(float,a))+[float(z)]for a,z in A]
    C=list(map(float,c))+[0.]
    n=len(c);base=list(range(n,n+len(H)));free=list(range(n))
    for step in range(180):
        j=max(range(n),key=lambda j:C[j])
        if C[j]<1.e-7:break
        i=min((i for i,r in enumerate(H)if r[j]>1.e-7),key=lambda i:(H[i][-1]/H[i][j],base[i]),default=None)
        if i is None:break
        R=H[i];v=R[j];R[j]=1.
        R[:]=[x/v for x in R]
        for row in H+[C]:
            if row is R:continue
            d=row[j]
            if not d:continue
            row[j]=0.
            row[:]=[x-d*y for x,y in zip(row,R)]
        base[i],free[j]=free[j],base[i]
    out=[0.]*n
    for i,v in enumerate(base):
        if v<n:out[v]=H[i][-1]
    return out
@cache
def fee(n,L,maxd,Q,P):
    allrows=rows(n,L,maxd)
    A=[(list(row)+[-1],z) for row,z in allrows]
    for i in range(1,maxd):
        a=[0]*(maxd+1);a[i]=1;A.append((a,1))
    weights=[Q]+[long((n-1)//d+1,L)for d in range(2,maxd+1)]
    proposed=simplex(A,weights+[-P])
    val=[max(0,round(x*PREC))for x in proposed[:-1]]
    for i in range(1,maxd):val[i]=min(val[i],PREC)
    leak=max([0]+[sum(a*b for a,b in zip(row,val))-z*PREC for row,z in allrows])
    return val,leak
@cache
def price(n,L,maxd,Q,P):
    val,b=fee(n,L,maxd,Q,P)
    return (sum(val[d-1]*long((n-1)//d+1,L)for d in range(2,maxd+1))-P*b,val[0])
def saving(n,L,Q,P):
    # Q is guaranteed number of ordinary intervals
    d=(n-1)//(L-1)
    return max(0,max((v+Q*x+PREC-1)//PREC for v,x in (price(n,L,d,min(n*n//4,p),P)for p in [0,n*n//5,n*n//4])))
if __name__=='__main__':
    for n,L,q,p in [(61,5,572,14),(62,5,594,15),(62,4,738,12),(61,4,713,13),(61,4,572,14),(61,5,636,19),(61,6,420,31)]:
        d=(n-1)//(L-1)
        print(n,L,q,p,fee(n,L,d,q,p),saving(n,L,q,p),flush=True)

