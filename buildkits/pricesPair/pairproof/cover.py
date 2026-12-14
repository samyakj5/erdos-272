"""Upper constants for simultaneous rooted payments, 6 or fewer partners."""
from itertools import combinations
from functools import cache
from sys import argv
def ranges(k):
    test=tuple(combinations(range(k),3))
    for n in range(3,k+1):
       for I in combinations(range(k),n):
          mask=sum(1<<test.index(I[j:j+3]) for j in range(n-2))
          yield mask,sum(1<<i for i in I)
@cache
def cover(F,b,m):
    if not F:return 0
    P=F[0]
    best=100
    for i in range(b):
        if not P>>i&1:continue
        paid=m[i]|P
        left=tuple(q for q in F if q&~paid or not q>>i&1)
        M=m[:i]+(paid,)+m[i+1:]
        best=min(best,(paid^m[i]).bit_count()+cover(left,b,M))
    return best
def constants(n,k):
    triples=tuple(combinations(range(k),3))
    masks={}
    for H in combinations(range(1,n),k-1):
       W=(0,)+H
       m=0
       for i,(x,y,z) in enumerate(triples):
          if W[x]+W[z]==2*W[y]:m|=1<<i
       masks[m]=W
    h=tuple(ranges(k))
    print(k,len(masks))
    ans=[]
    for anylength in (False,True):
       best=0;witness=()
       for m in masks:
          F=sorted((v for q,v in h if q&m==q and (anylength or v.bit_count()==3)),key=int.bit_count,reverse=True)
          f=cover(tuple(F),k,tuple(1<<i for i in range(k)))
          if f>best:best,witness=f,masks[m]
       print(k,anylength,best,witness)
       ans.append(best)
    return tuple(ans)
if __name__=='__main__':
    assert __debug__
    n=int(argv[1])
    a=tuple(constants(n,k)for k in range(2,7))
    print('costs',n,a,flush=True)
