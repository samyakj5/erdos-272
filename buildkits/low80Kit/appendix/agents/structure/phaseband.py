"""A common-residue capacity for arithmetic cores with one exceptional term."""
from functools import lru_cache
from collections import defaultdict

def frontier(A,B,z,u,v,m,d):
    # Number of left labels possibly allowed, ignoring actual gap midpoints.
    # u,v = first two terms of P inside the indicated guaranteed J.
    if m<2:return A
    if v<=0:return 0
    den=B-v
    if u>=0:return min(A,z//den)
    k=A+u
    if k*den>z:return z//den
    if m==2:return A
    return min(A,k+(z-k*den)//(den-d))

def half(A,B,z,E,u,m,d):
    # P meets J in u,u+d,... and y≤0 is the label.
    top=frontier(A,B,z,u,u+d,m,d)
    if not top:return 0
    if not m:
        l=A;r=B
    else:
        k=u+(m-1)*d
        if u>0:l=A;r=u
        elif k<0:l=-k;r=B
        else:l=(-u)%d;r=u%d
    start=A-1-E//r if l*r>E else 0
    return ((1<<top)-1)&(-1<<start) if start>=0 else (1<<top)-1

def candidate(A,B,z,E,x,d,L):
    # x is distance from first point of J, measured with its sign.
    j=max(0,(-x+d-1)//d)
    u=x+j*d
    m=max(0,min(L-j,1+(A+B-2-u)//d))
    v=u+(m-1)*d
    y=half(A,B,z,E,u+1-A,m,d)
    q=half(B,A,z,E,A-1-v,m,d)
    if q:
        j=(q&-q).bit_length()-1
        y|=((1<<(q.bit_length()-j))-1)<<(A+B-1-q.bit_length())
    if d%2==0:
        for i in range(m-1):
            y|=1<<(u+i*d+d//2)
    return y

@lru_cache(160000)
def reach(n,L,d,A,B,z,e):
    if min(A,B)<=0 or A+B>n+1:return n,n
    o=n+1-A-B
    E=A*B if z>=A*B else (A*B*e)//(A*B-z)
    b=1+(n-1)//d
    if 3*b>=n:return n,n
    first=[0]*d;second=[0]*d
    rows=defaultdict(list)
    span=(L-1)*d
    for x in range(-o,n-span):
        i=x%d
        mask=candidate(A,B,z,E,x,d,L)
        if not mask:continue
        first[i]|=mask
        for t,other in rows[i]:
            if (L-2)*d<=x-t<n-span:
                second[i]|=mask&other
        rows[i].append((x,mask))
    return tuple(min(n,max(3*b,o+b+max(m.bit_count() for m in masks))) for masks in (first,second))
