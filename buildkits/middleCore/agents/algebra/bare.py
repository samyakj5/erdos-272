"""Regular seven-members in a linear family."""
from functools import cache
from math import comb
@cache
def degrees(n,k,x,common=1):
    spans=[]
    for d in range(1,(n-1)//(k-1)+1):
        val=sum(1<<(j*d)for j in range(k))
        spans.extend(val<<(x-i*d) for i in range(k) if i*d<=x<n-(k-1-i)*d)
    m=len(spans)
    adj=[sum(1<<j for j,y in enumerate(spans)if (x&y).bit_count()<=common)for x in spans]
    def upper(i,taken,best):
        classes=[]
        while i:
            color=0;possible=i
            while possible:
                v=possible&-possible;possible-=v;i-=v
                color|=v
                possible&=~adj[v.bit_length()-1]
            classes.append(color)
        i=sum(classes)
        while classes:
            if taken+len(classes)<=best:return best
            current=classes.pop()
            while current:
                v=current&-current;current-=v;i-=v
                best=max(best,upper(i&adj[v.bit_length()-1],taken+1,best))
        return max(best,taken)
    result=upper((1<<m)-1,0,0)
    return result
@cache
def capped(n,h):
    marks=[degrees(n,6,min(x,n-1-x)) for x in range(n)]
    roots=[degrees(n,6,min(x,n-1-x),2) for x in range(n)]
    return sum(sorted(marks,reverse=True)[:h])+max(roots)
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:]):
        print(n,capped(n,8),[degrees(n,6,x) for x in range((n+1)//2)],max(degrees(n,6,x,2)for x in range((n+1)//2)),flush=True)
