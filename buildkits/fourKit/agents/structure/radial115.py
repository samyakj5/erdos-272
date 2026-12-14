"""Enumerate rooted AP traces with at most three missing pairs in radial order."""
from functools import lru_cache
from collections import Counter
from math import gcd
@lru_cache(20)
def profiles(n,upper=3):
    labels=[v for i in range(1,n)for v in (i,-i)]
    def bit(i):return 1<<(n+i)
    def need(i,j):
        d=gcd(i,j)
        return sum(bit(t)for t in range(min(0,i,j),max(0,i,j)+1,d)if t not in (0,i,j))
    table=[tuple(need(i,j)for i in labels[:t])for t,j in enumerate(labels)]
    out=[];stats=Counter()
    def scan(X,a,b,mask,missing):
        k=len(X)
        stats[k+1,len(missing)]+=1
        if k>=4 and missing:
            common=set.intersection(*[{x,y}for x,y in missing])
            one=next(iter(common)) if k==4 and len(missing)==3 and common else None
            out.append((tuple(labels[x]for x in X),tuple(missing),one))
        for j in range(X[-1]+1 if k else 0,len(labels)):
            y=labels[j]
            if max(y,b)-min(y,a)>=n:continue
            hits=[]
            for i in X:
                if table[j][i]&~mask:
                    hits.append((labels[i],y))
                    if len(hits)+len(missing)>upper:break
            else:
                scan((*X,j),min(y,a),max(y,b),mask|bit(y),(*missing,*hits))
    scan((),0,0,0,())
    return tuple(out),stats
if __name__=='__main__':
 import sys
 x,c=profiles(int(sys.argv[1]))
 print('states',sum(c.values()),'rows',len(x),'generic',sum(y is not None for _,_,y in x))
 print(sorted((k,len([1 for X,M,y in x if len(X)+1==k and y is None]))for k in set(len(X)+1 for X,_,y in x)))
