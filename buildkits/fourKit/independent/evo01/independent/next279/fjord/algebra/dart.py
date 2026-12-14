"""Regular losses from an explicit minimum avoider at a popular point."""
from functools import cache
from lower import bound_short,bound_regular,regloss
@cache
def dart(n,k,h):
    # Refund additional *short* intervals with lengths k..h-1
    # through c by payment to some hit in H.
    if h<=max(k,3):return 0
    costs=[0]*n
    best=total=0
    for d in range((n-1)//2,1,-1):
        v=(n-1)//d+1
        total+=bound_regular(v,h)-bound_regular(v,k)
        for j in range(1,min(v,h-1)):
            costs[j*d]+=bound_short(v,h,j)-bound_short(v,k,j)
        a=sorted(costs,reverse=True)
        best=max(best,total-2*sum(a[:h//2])-(h%2)*a[h//2])
    return best
if __name__=='__main__':
    import low_short as lo
    for n in (120,121,128,130,140):
        print(n, [dart(n,3,h) for h in range(3,11)])
    for k in range(2,7):
        lo.regloss=regloss
        old=[(n,h)for n in range(120,150)for h in range(k,11)if not lo.small(n,k,h)]
        left=[]
        for n,h in old:
            lo.regloss=lambda a,b,i:regloss(a,b,i)+dart(n,i,h)
            if not lo.small(n,k,h):left.append((n,h))
        print(k,len(old),len(left),left[:15],flush=True)
