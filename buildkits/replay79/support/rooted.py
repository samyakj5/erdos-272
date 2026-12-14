"""Through-c supply of unspanned pairs and the finite shortfall from four."""
from itertools import combinations
from math import gcd
from functools import cache

def gap(X,x,y):
    return any(i not in X for i in range(min(0,x,y),max(0,x,y)+1,gcd(x,y)))

def exceptions(N=60):
    out={}
    count=0
    for d in range(1,N//2+1):
      for u in range(1,N//d+1):
        for a in range(N//d-u+1):
          for f in range(1 if a else 3,0,-1):
            if 1+a+u+f<6:continue
            run=set(range(-a*d,(u+1)*d,d))
            def eligible(y):
                return abs(y)>=d and y not in run and y not in (-(a+1)*d,(u+1)*d)
            allY=[y for y in range(u*d-N,N-a*d+1)if eligible(y)]
            even=[y for y in range(-2*f*d,(u+2*f)*d+1,2*d)if eligible(y)]
            if f==1: choices=((y,)for y in allY)
            if f==2: choices=((y,z)for y in even for z in allY if y!=z)
            if f==3: choices=combinations(even,f)
            for rest in choices:
                Y=run|set(rest)
                if max(Y)-min(Y)>N or gcd(*Y)>1:continue
                count+=1
                r=0
                for y in rest:
                    for x in Y-{0,y}:
                        if x in rest and y>x:continue
                        r+=gap(Y,x,y)
                        if r>=4:break
                    if r>=4:break
                if r>=4:continue
                assert 1<=r<=3
                for s in (1,-1):
                    out[tuple(sorted(s*x for x in Y))]=4-r
    return out,count
if __name__=='__main__':
    data,count=exceptions()
    from collections import Counter
    print(count,len(data),Counter(map(len,data)))
    for X,w in sorted(data.items()):
        if max(X)>=-min(X):print(w,X)
