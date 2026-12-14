"""Oriented inactive grid widths, aligned and inactive alternatives optimized separately."""
from boost119 import *
from math import gcd
@cache
def both(i,j):
    return pure(i)+pure(j)+cross(i,j)
@cache
def pure(i):
    return 0 if i<2 else pure(i-1)+sum(gcd(i,b)==1 for b in range(1,i))
@cache
def cross(i,j):
    return 0 if not i or not j else cross(i-1,j)+sum(gcd(i,b)==1 for b in range(1,j+1))
@cache
def inactive(l,r,u):
    p=100*both(l,r)
    a=u*((l+1)*(r+1)-1-(l>0)-(r>0))-p
    b=u*((l+1)*r-1)-p
    if l:
        y,z=inactive(l-1,r,u)
        a=max(a,y);b=max(b,z)
    if r:
        y,z=inactive(l,r-1,u)
        a=max(a,y);b=max(b,z)
    return max(a,0),max(b,0)
@cache
def profile(n,u):
    N=n-1
    cells=[]
    for c in range(N+1):
        row=[inactive(c//d,(N-c)//d,u)for d in range(1,N//2+1)]
        cells.append((sum(a for a,b in row),sum(b for a,b in row),[(0,0)]+row))
    return cells
@cache
def oriented(n,h):
    N=n-1;t=N//(h-1)
    X=comb(N-h,2)
    result=[[ -10**6, -10**6]for _ in range(n)]
    for u in table:
        active=[0]+[table[u][N//d][h-9] if N//d>=h else 0 for d in range(1,t+1)]
        duty=[0]+[u*medium.f(h,1+N//d)for d in range(1,t+1)]
        for c,(sumA,sumB,row) in enumerate(profile(n,u)):
            a=sumA;b=sumB
            oriented=N-c>=h
            diffA=[0];diffB=[0]
            for d in range(1,t+1):
                aa,bb=row[d]
                act=bb
                if (N-c)//d>=h:act=max(bb,min(active[d],bb+u*medium.f(h,(N-c)//d)))
                b+=act-bb
                diffA.append(duty[d]-aa)
                diffB.append(duty[d]-act)
            A=a;B=b
            for z,J in lists(n,t):
                if not J:continue
                if z+sum(duty[d]for d in J)<=0:continue
                A=max(A,a+z+sum(diffA[d]for d in J))
                B=max(B,b+z+sum(diffB[d]for d in J))
            ans=lambda E:n+N//4-1+((u-100)*X-E+u-1)//u
            result[c][0]=max(result[c][0],ans(A))
            result[c][1]=max(result[c][1],ans(B) if oriented else 10**6)
    return [min(v)for v in result]
def lower(n,h):
    return min(oriented(n,h))
if __name__=='__main__':
    for n in (80,81,83,85,90,100):
        for h in (11,14,17,20,23,25,26,27,28,29,30):
            a=boost(n,h);arr=oriented(n,h)
            print(n,h,a,min(arr), 'gain',min(arr)-a,'center',arr.index(min(arr)),max(arr))
