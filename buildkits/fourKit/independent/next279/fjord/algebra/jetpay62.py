"""Missing intervals have only one pool across the two sides of the first root."""
from jetpay61 import *
@cache
def pairs(n,o,a,c):
    off,on=windows(n,o,a,c)
    # For a covered interval containing c we may take the longer actual one.
    # Only ordinary intervals avoiding c need to be present themselves.
    y=a if o<=c<=n-1-o else 0
    uniq=[(0,max(y,on[0] if on else 0))]
    for i,v in enumerate(on):
        if i+1==len(on) or on[i+1]<v:
            L=max(y,on[i+1] if i+1<len(on) else 0)
            if L<uniq[-1][1]:uniq.append((i+1,L))
    return tuple(uniq),off
@cache
def offsave(n,h,F1,F2):
    return tuple((middle(n,F1,1,i),middle(n,F2,2,i))for i in range(n+1))
@cache
def onsave(n,h,F):
    return tuple(column(n,h,F,1,i)for i in range(n+1))
def sides(n,h,c,o,a,z,e,F0,F1,F2,err,ct,roof,dbg=False):
    Q,U=pairs(n,o,a,c)
    s1,s2=err
    P=onsave(n,h,tuple(F0))
    J=offsave(n,h,tuple(F1),tuple(F2))
    for i,L in Q:
        if i>z:break
        b=z+e-i
        M=U[b] if b<len(U)else 0
        w,r=J[M]
        q=min(s1-w,(s2-r)//2,ct)
        if q+F0[h]-P[L]>roof:
            if dbg:print('sid',c,i,L,M,q,F0[h]-P[L],roof)
            return False
    return True
