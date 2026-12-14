"""First-slot upper bounds on each possible common root and exterior split."""
from phaseband4 import candidate,limits,grid
from functools import lru_cache

@lru_cache(12000)
def scan(n,L,d,A,B,z,e):
    w=A+B-1
    o=n-w
    E=limits(A,B,z,e)
    G=limits(B,A,z,e)
    board=(1<<n)-1
    last=(1<<w)-1
    rows=[]
    for start in range(n-(L-1)*d):
        for m in range(L,2+(n-start-1)//d):
            end=start+(m-1)*d
            chosen=tuple(range(start,end+1,d))
            lost=grid((m+1)*d,d)<<start
            if start>=d:lost|=1<<(start-d)
            rows.append((chosen,start,m,board&~lost))
    out=[]
    for a in range(o+1):
        external=board^(last<<a)
        slot=[0]*n
        for chosen,start,m,ok in rows:
            mask=candidate(A,B,z,E,G,start-a,d,m)
            terms=(((mask&last)<<a)|(external if mask>>w else 0))&ok
            for c in chosen:slot[c]|=terms
        out.extend(x.bit_count()for x in slot)
    return tuple(out)

@lru_cache(16000)
def adjust(n,L,h,A,B,z,e,order):
    if not order:return 0
    loss=[0]*((n+2-A-B)*n)
    for d,v in order:
        if v<=0:continue
        for i,w in enumerate(scan(n,L,d,A,B,z,e)):
           if v>w:loss[i]+=v-w
    return min(loss)
