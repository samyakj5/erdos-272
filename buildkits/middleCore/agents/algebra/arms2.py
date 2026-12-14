"""Enumerate two-arm shapes and their unspanned triple incidences."""
from itertools import combinations
from math import gcd
def price(X):
    n=len(X); M=X[-1];S=set(X)
    def consecutive(x,d):
        j=2
        while x+j*d in S:j+=1
        return j
    k=max(consecutive(x,y-x)for x,y in combinations(X,2))
    if k==n:return 0,0
    breaks={ (x,y) for i,x in enumerate(X) for j,y in enumerate(X) if j>i+1 and any(X[v+1]-X[v]!=X[v]-X[v-1]for v in range(i+1,j)) }
    cost=0
    for x,y,z in combinations(X,3):
        if (x,z)not in breaks:continue
        s=gcd(z-y,y-x)
        p=x+s
        while p in S and p<z:p+=s
        if p<z and ((x,y)in breaks or (y,z)in breaks):cost+=1
    return min(2,n-k),cost
def table(M):
    for n in (7,6,5,4,3):
        best=[None]*3
        count=0
        for l in range(n-1):
            r=n-2-l
            for a in range(1,1+(M//l if l else 1)):
                for b in range(1,1+((M-a*l)//r if r else 1)):
                    d=gcd(a*l and a,b*r and b)
                    for g in range(1,M-a*l-b*r+1):
                        if gcd(d,g)>1:continue
                        X=[a*i for i in range(l+1)]+[a*l+g+b*i for i in range(r+1)]
                        f,v=price(X);count+=1
                        if f and(best[f]is None or v<best[f][0]):best[f]=(v,X)
        print(n,best,count,flush=True)
if __name__=='__main__':table(118)
