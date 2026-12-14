"""A weighted downset of available nearest pairs, excluding immediate extensions."""
from functools import lru_cache

def dp(A,T,l,r,H,b,x,y,limit):
    # i,j from 1 to b, x,y terminal widths. Goal is < limit.
    # Downset prefix of heights, encode arbitrary integers with base 2^k.
    # Standard recurrence stored as a table of maximum totals.
    end=min(b,H)
    val=[[0]+[-10**6]*H for j in range(end+1)]
    for i in range(1,b+1):
        new=[]
        best=[-10**6]*(H+1)
        for j in range(min(H//i,end),-1,-1):
            a=j*(i>b-x)+max(0,j+y-b)
            left=max(0,min(j,A+l-1-2*i)-max(0,A-1-2*i))
            right=max(0,min(j,(T+r-1-i)//2)-max(0,(T-1-i)//2))
            a-=left+right
            cost=val[j]
            for u in range(j*i,min(H,j+b*(i-1))+1):
                c=cost[u-j]+a
                if c>best[u]:best[u]=c
            new.append(best.copy())
        val=new[::-1]
    return val[0][H]

@lru_cache(5000)
def endpoint(A,T,o,H,b,D,ask,dbg=False):
    if H>b*b:return False
    for f in range(min(b-1,D)+1):
        q,y=divmod(D-f,b)
        limit=ask-H*(q+o)
        if H*(f+y)//b<=limit:continue
        for l in range(o+1):
            v=dp(A,T,l,o-l,H,b,f,y,limit)
            if v>limit:
                if dbg:print('miss',A,T,o,H,b,D,l,f,y,q,v,limit)
                return False
    return True
if __name__=='__main__':
    for A,T in [(31,33),(33,31)]:print(A,T,endpoint(A,T,2,120,30,67,507,True))
