from math import gcd
from functools import cache
@cache
def impossible(L,m,Y):
    pairs=[(y,i) for y in Y for i in range(2,2*L+1,2)]
    # doubled core units. z coordinates not integer.
    cnt={}
    for y,i in pairs:
        zs=set()
        for h in range(1,L):
            for j in range(h-(L-1),L):
                raw=y*h+(i-y)*j
                a=gcd(raw,h); n=raw//a; d=h//a
                if d==1: continue
                # Coarsest step through y,i,z in units 1/d
                g=gcd(n-d*y,d*(i-y))
                s=min(n,d*y,d*i); e=max(n,d*y,d*i)
                if e-s>g*(L-1):continue
                if sum(w%d!=0 for w in range(s,e+1,g))>m:continue
                zs.add((n,d))
        for z in zs:cnt[z]=cnt.get(z,0)+1
    return len(pairs)-max(cnt.values(),default=0)

if __name__=='__main__':
 for L,f,r,Y in [(7,5,2,(-2,18)),(7,5,2,(-2,-6)),(7,5,3,(7,9,5)),(7,5,3,(-2,18,-6)),(9,3,2,(-2,22)),(6,5,1,(-2,))]:
    a=impossible(L,f-r,Y)
    print(L,f,r,Y,a,a*(f-r)/2)
