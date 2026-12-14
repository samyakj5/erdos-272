"""Conditional upper bounds for a high exceptional clique, in quarter units."""
from functools import lru_cache

def refine(B,U,room,weights,color,phases,cap,mx):
    # An ordered terminal segment consists of all rows meeting a score threshold.
    # For each actual nonempty clique, a last (least conditional score) row exists.
    # Test intervals of such last rows, splitting and forcing the last row if needed.
    score=mx
    if score>=room:return 0
    calls=0
    margin=room-score
    def attempt(scores,upper,limit):
        nonlocal calls,margin
        if upper>=room:return False
        margin=min(margin,room-upper)
        V=U
        while V:
            low=room-color(V)
            if low>upper:
                margin=min(margin,low-upper)
                return True
            if low<=0:break
            old=V
            V&=sum(1<<i for i,x in enumerate(scores)if x>=low)
            if V==old:break
        if not V:return True
        order=sorted((i for i in range(len(weights)) if (V>>i)&1),
                     key=lambda i:(-scores[i],-weights[i],i))
        # Descending order of score. Prefix k contains the first k rows.
        prefix=[0]
        for i in order:prefix.append(prefix[-1]|(1<<i))
        @lru_cache(512)
        def weight(A):
            nonlocal calls
            calls+=1
            return color(A)
        def bound(A,target,depth):
            nonlocal margin
            if target<=0 or calls>limit:return False
            w=weight(A)
            if w<target:
                margin=min(margin,target-w)
                return True
            if depth<=0 or not A:return False
            bit=A&-A
            i=bit.bit_length()-1
            return (bound(A&~(B.G[i]|bit),target-weights[i],depth-1)
                    and bound(A^bit,target,depth-1))
        def block(lo,hi):
            # Test all cliques ending at one of the positions in [lo,hi).
            nonlocal margin
            if calls>limit:return False
            target=room-scores[order[lo]]
            V=prefix[hi]
            if target<=0:return False
            if hi-lo<=16:
                common=prefix[lo]
                for i in order[lo:hi]:
                    common&=B.G[i]
                V^=common
            if hi-lo==1:
                i=order[lo]
                return bound(V&~(1<<i),target-weights[i],6)
            upperweight=weight(V)
            if upperweight<target:
                margin=min(margin,target-upperweight)
                return True
            mid=(lo+hi)//2
            return block(lo,mid) and block(mid,hi)
        result=block(0,len(order))
        weight.cache_clear()
        return result
    if attempt(cap,mx,200):
        print('closed by last row',calls,'margin',margin,flush=True)
        return margin
    for j,levels in sorted(enumerate(phases),key=lambda x:-x[1][0]):
        if not attempt(levels[1:],levels[0],calls+3000):
            print('phase stalled',j,'calls',calls,flush=True)
            return 0
    print('closed by phases',calls,'margin',margin,flush=True)
    return margin
