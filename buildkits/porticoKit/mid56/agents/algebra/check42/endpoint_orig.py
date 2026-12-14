"""Compute all endpoint pairs by the Penthouse source under the enlarged reserve."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import penthouse5 as P
from math import comb
from collections import Counter

def hist(n,h):
    q=comb(h-1,2)
    t=q-10
    reserve=(3*q+6)*(n+7)+20*(q-6)
    B=4*(q*(comb(n,2)+(n+3)//4+1)-P.net(n)-P.overlaps(n)-P.price(n,P.EXACT[h]))
    root=P.rfee(h,q,t)
    worst=10**7
    pairs=[]
    for c in range((n+1)//2):
        d=comb(n-1,2)-c//2-(n-1-c)//2-c
        val=B-t*d-sum(root(c//g,(n-1-c)//g) for g in range(1,n))
        for p in range(n):
            initial=val-reserve-P.bill6(n,h,q,t,c,p)
            final=max(initial,val-reserve-P.crt6(n,h,q,t,c,p)) if initial<=0 else initial
            pairs.append((n,h,c,p,initial,final))
    print('n,h,reserve,total,crt,weakmin,finalmin', n,h,reserve,len(pairs),sum(x[-2]<=0 for x in pairs),min(x[-2] for x in pairs),min(x[-1] for x in pairs))
    print('central',min((x[-1],x[2],x[3])for x in pairs if x[3]==(n-1)//2))
    print('failed',Counter(x[3] for x in pairs if x[-1]<=0), min(pairs,key=lambda x:x[-1]))
    print('reflected failures',sorted(set(min(p,n-1-p)for n,h,c,p,w,s in pairs if s<=0)))
    return pairs

if __name__=='__main__':
    assert __debug__
    for n in map(int,sys.argv[1:]):
        pairs=hist(n,{37:7,48:8,59:9}[n])
        with open('pairs%d.tsv'%n,'w') as f:
            for row in pairs:
                print(*row,sep='\t',file=f)
