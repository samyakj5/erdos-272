"""Compatible rooted exception weight at every position on a board of length 62."""
from pathlib import Path
from math import gcd
from functools import cache
from itertools import combinations
from collections import Counter

def ap(X):
    return len(X)<=2 or max(X)-min(X)==(len(X)-1)*gcd(*(x-min(X)for x in X))
def lost(X,x,y):
    return any(a not in X for a in range(min(0,x,y),max(0,x,y)+1,gcd(x,y)))
def check():
    if not __debug__:raise RuntimeError('Assertions required')
    patterns=[]
    hist=Counter()
    for line in Path(__file__).with_name('fieldshapes.txt').read_text().splitlines():
        X=frozenset(map(int,line.split()))
        assert 0 in X and gcd(*X)==1 and not ap(X) and len(X)>=6 and max(X)-min(X)<=61
        r=sum(lost(X,x,y)for x,y in combinations(X-{0},2))
        assert 1<=r<=5 and all(any(not lost(X,x,y)for y in X-{0,x})for x in X-{0})
        hist[r]+=1
        s=2-int(any(ap(X-{x})for x in X))
        w=3*s-r
        if w>0:patterns.append((w,X))
    assert [hist[i]for i in range(1,6)]==[2,12,44,100,154]
    assert len(set(patterns))==len(patterns)==104
    graph=[sum(1<<j for j,(_,Y) in enumerate(patterns)if i!=j and ap(X&Y))for i,(_,X) in enumerate(patterns)]
    @cache
    def score(mask):
        if mask==0:return 0
        bit=mask&-mask
        i=bit.bit_length()-1
        return max(score(mask-bit),patterns[i][0]+score(mask&graph[i]))
    @cache
    def value(l,r):
        return score(sum(1<<j for j,(_,X)in enumerate(patterns)if -l<=min(X)and max(X)<=r))
    result=[sum(value(c//d,(61-c)//d)for d in range(1,62))for c in range(62)]
    assert max(result)==66 and result==list(reversed(result))
    print('Root fees',result)
    print('PASS 312 primitive signed patterns, 104 positive, maximum total fee 66')
if __name__=='__main__':check()
