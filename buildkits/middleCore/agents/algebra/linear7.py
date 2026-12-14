"""Regular seven-members in a linear family."""
from functools import cache
from math import comb
@cache
def clique(n,k):
    spans=[]
    for d in range(2,(n-1)//(k-1)+1):
        val=sum(1<<(j*d)for j in range(k))
        spans.extend(val<<x for x in range(n-(k-1)*d))
    m=len(spans)
    adj=[sum(1<<j for j,y in enumerate(spans)if (x&y).bit_count()==1)for x in spans]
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
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:]):print(n,clique(n,7),flush=True)
