"""Shorter members restricted to a prescribed minimum length."""
from shortfee import *
@cache
def bounded(n,k,L):
    if L<=2:return reserve(n,k)
    best=0
    for g in range(1,n):
        e=extras(g,k)
        for x in range(1,(n+1-g)//2+1):
            rows=[r for r in choices(n,k,x,g)if len(r)>=L-2]
            if len(rows)+e>best:best=max(best,free(rows)+e)
    return n-2+best
if __name__=='__main__':
    for n in [46,52,59,63,68,69,70,73,76,77]:
        print(n,[[bounded(n,k,L) for L in range(2,k)] for k in (7,8)])
