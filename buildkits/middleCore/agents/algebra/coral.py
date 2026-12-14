"""Use the disjoint supporting lattices of nearest pairs at a fixed gap."""
from seafloor import *
from math import isqrt
fk=ironwood.fk
@lru_cache(10000)
def paircuts(n,L,j,d,m,t):
    result=[]
    for D,rem,plain in bottom(n,L,j,d,m,t):
        reduced=plain[:]
        free={}
        for i in range(0,len(plain),5):
            q=plain[i+3]//d
            b=hull(n,d,q)
            # Apart from one exceptional class per q.
            h=b-1+isqrt(max(0,n-2*b-q+4))
            reduced[i]=min(plain[i],t*h)
            free[q]=max(free.get(q,0),plain[i]-reduced[i])
        result.append((D,rem,plain,reduced,sum(free.values())))
    return result
@lru_cache(150000)
def paired(n,o,z,L,j,d,m,t):
    vals=[]
    def run(cells,remaining):
        if '--boost' in fk.sys.argv:
            value=fk.kernel(n,o,z,len(cells)//5,remaining,cells.buffer_info()[0])
            if '--audit' in fk.sys.argv:
                assert value==fk.reference(n,o,z,cells,remaining)
            return value
        return fk.reference(n,o,z,cells,remaining)
    for D,rem,plain,reduced,free in paircuts(n,L,j,d,m,t):
        demand=run(plain,rem)
        if free:demand=min(demand,run(reduced,rem)+free)
        vals.append((D,demand))
    return tuple(vals)
ironwood.field=paired
