"""Independent finite verification of the two primitive-shape tables."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libtririse6.so'))
def get(f):return (f,lib)
I=ct.c_int

sys.path.insert(0,str(here))
from tricap6 import tares,supply,shortpay
from itertools import accumulate
run=ct.CFUNCTYPE(I,*(I,)*8,P)(get('rise6'))
def rates(n,p,a,t,z,e,q,Q=16):
    assert __debug__ and 31<=n<=53 and 0<=p<n and 0<=a<=p+1 and 0<=t<=n-p and (a==0)==(t==0)
    assert min(z,e,q)>=0 and 14<=Q<=16
    d=(I*9)()
    nn=run(n,p,a,t,z,e,q,Q,d)
    if nn<0:raise OverflowError('too many rows')
    return nn,{(P,u):d[(P-14)*3+u-8]for P in range(14,Q+1)for u in range(8,11)}
@lru_cache(maxsize=750)
def pool(n,p,a,t,w,m=12):
    assert 31<=n<=53 and 1<=a<=p+1 and 1<=t<=n-p and w>=0 and m>0
    seed=[i+j-1-int((i+j)%2==0)if i and j else 0 for i in range(a)for j in range(t)]
    outside=supply(n)-supply(a+t-1)
    values=[]
    for price,line in tares(n,p,w,m):
        v=seed[:];B=outside+price
        for i,j,c in line:
            if i>=a or j>=t:B-=c
            elif i and j:v[i*t+j]-=c
        values.append(tuple(accumulate(sorted(v,reverse=True),initial=B)))
    return tuple(map(max,zip(*values)))
def short(n,i,P):
    raw={20:n+7,30:n+6,41:1,42:n+3,43:n-3,51:1,52:n-2,53:6,54:n-4,62:0,63:0,64:0}
    if i in (20,30):return P*raw[i]
    return shortpay(n,i)+(P-14)*raw[i]
