"""A dual of the covering problem for nonordinary regular rows containing c."""
import dart2
from functools import cache
@cache
def value(n,k,h,c):
    if h<=max(k,3):return 0
    rows,b=dart2.bands(n,k,h,c)
    # each x has identical charge whenever used. Penalty above z greatest h
    # expected coverage <= sum(1-w_i) + h*z + sum_j excess(j)
    best=dart2.hit(n,k,h,c)
    for z in range(2,46):
        if z*h>=b-best:break
        used=[0]*n;cnt=0
        u=[0]*n
        for row in rows:
            for v in row:u[v]+=1
        for row in sorted(rows,key=lambda a:(max(u[v] for v in a),sum(u[v]for v in a))):
            if all(used[v]<z for v in row):
                cnt+=1
                for v in row:used[v]+=1
        best=max(best,b-len(rows)+cnt-sum(sorted(used,reverse=True)[:h]))
    return best
@cache
def loss(n,k,h):
    best=n*n
    for c in range((n-1)//2,-1,-1):
        early=dart2.hit(n,k,h,c,best)
        if early<best:best=min(best,value(n,k,h,c))
    return best
if __name__=='__main__':
 for k in range(4,7):
    print(k,[(h,dart2.loss(121,k,h),loss(121,k,h))for h in range(k+1,11)],flush=True)
