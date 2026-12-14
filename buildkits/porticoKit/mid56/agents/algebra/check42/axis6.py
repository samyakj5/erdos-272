"""All crooked rows with unusually few unspanned triples through zero."""
from math import gcd,lcm
from itertools import combinations
from functools import cache
def isap(X):
    return len(X)<=2 or max(X)-min(X)==(len(X)-1)*gcd(*(x-min(X)for x in X))
def missing(X):
    Y=X-{0}
    for x,y in combinations(Y,2):
        g=gcd(x,y)
        if any(a not in X for a in range(min(0,x,y),max(0,x,y)+1,g)):yield x,y
@cache
def shapes(k,b=3):
    assert k>=b+3
    D=lcm(*range(1,k))
    result={}
    for f in range(1,b+1):
        for r in range(1,k-f):
            a=k-f-r-1
            if a>=1 and 2*f>b:continue
            run=set(range(-a*D,(r+1)*D,D))
            cand=set()
            for x in run-{0,D,-D}:
                for i in range(1,abs(x)//D+1):
                    for j in range(-(k-1-i),k):
                        y=x*j//i
                        if y not in run and abs(y)>=D and y not in (-(a+1)*D,(r+1)*D):
                            cand.add(y)
            for add in combinations(cand,f):
                X=run|set(add)
                g=gcd(*X)
                Y={x//g for x in X}
                gaps=sum(1 for _ in missing(Y))
                if gaps>b:continue
                assert not isap(Y)
                single=any(isap(Y-{x})for x in Y)
                for sign in (1,-1):result[tuple(sorted(sign*x for x in Y))]=gaps,single
    return result
if __name__=='__main__':
    for k,b in [(6,3),(7,3),(8,2)]:
        tab=shapes(k,b)
        print('cases',k,len(tab))
        for X,(g,s)in sorted(tab.items()):
            if max(X)>=-min(X):print(k,X,g,int(s))
