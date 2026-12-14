"""The union of all ordinary intervals assigned to one ordered pair is a single charge."""
from jetpay62 import *
from bisect import bisect_left
@cache
def delta(n,t,F):
    return min(F[i]-F[i-1]+i-1 for i in range(1,len(F)))
@cache
def tariffs(n,t,T):
    return tuple(max(0,T-x)for x in schedule(n,t))
@cache
def paylen(n,t,T):
    # H(b,s) bounds the sum of (m_i-s+1)+, over union lengths of total cost <=b.
    # Requests only below the cost of a single full-board union.
    mu=tariffs(n,t,T)
    mx=mu[n]
    out=[[0]*mx for _ in range(n+1)]
    for s in range(3,n+1):
        if not mu[s]:out[s]=[n]*mx;continue
        opts=[]
        for m in range(s,n+1):
            if opts and opts[-1][0]==mu[m]:opts.pop()
            opts.append((mu[m],m-s+1))
        H=out[s]
        for b in range(1,mx):
            val=H[b-1]
            for price,items in opts:
                if price>b:break
                val=max(val,H[b-price]+items)
            H[b]=val
    return out
@cache
def counts(n,t,T,w):
    # Any one side of the c partition. The cost is min(T - max permitted class size).
    H=paylen(n,t,T)
    return tuple(sum(min(s,w+1-s,H[s][b])for s in range(3,w+1))
                for b in range(len(H[3])))
@cache
def merge(n,w,H0,H1,H2):
    # Given an upper bound x on the number of through-c members, the minimum cost
    # across through and away, multiplied by t.
    through=counts(n,1,H0,w)
    result=[]
    for t,T in enumerate((H1,H2),1):
        away=counts(n,t,T,w)
        mx=len(through)*t
        result.append(tuple(max(through[b]+away[i-t*b] for b in range(i//t+1))
                     for i in range(min(mx,len(away)))))
    return result
def needed(n,o,a,z,e):
    return max(0,a*(n+1-o-a)-z-e)
def bound(n,o,a,z,e,F,F1,F2,C1,C2,c,dbg=False):
    w=n-o
    total=needed(n,o,a,z,e)
    if total<=0:return 10**6
    H0=delta(n,1,F);H1=delta(n,1,F1[:4]);H2=delta(n,2,F2[:4])
    rv=10**6
    # A critical feature in this test: a through-c interval of a given length
    # has at most c+1 starting positions.
    for t,T,cap in [(1,H1,C1),(2,H2,C2)]:
        through=counts(n,1,H0,w);away=counts(n,t,T,w)
        # Conservative length-by-length bound on the number containing c.
        rt=min(sum(min(c+1,s,w-s+1)for s in range(3,w+1)),total)
        fee=len(away)
        for b in range((fee-1)//t+1):
            count=min(rt,through[b])
            x=bisect_left(away,total-count)
            fee=min(fee,b*t+x)
        if dbg:print('lengths',n,t,c,F[-1],cap,fee,total,rt)
        rv=min(rv,F[-1]+(cap-fee)//t)
    return rv
