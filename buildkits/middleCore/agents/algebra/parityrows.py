"""Maximum possible number of long intervals through a fixed pivot after projecting a row."""
from functools import lru_cache,cache
from math import comb
from collections import Counter
@cache
def maxlong(g,L):
    return sum(min(i,g+1-i)for i in range(L,g+1))
@cache
def grids(g,L):
    # Use a bit for each long interval. A given position of G has its containment mask.
    lines=[(i,j)for i in range(g)for j in range(i+L-1,g)]
    return tuple(sum(1<<s for s,(i,j)in enumerate(lines)if i<=p<=j)for p in range(g))
@lru_cache(80000)
def loss(g,L,Y):
    if not Y:return maxlong(g,L)
    bits=grids(g,L)
    u=0
    for y in Y:u|=bits[y]
    for i in range(len(Y)-2):
        x,y,z=Y[i:i+3]
        if x+z!=2*y:u&=~(bits[x]&bits[z])
    return maxlong(g,L)-max((u&v).bit_count()for v in bits)
@cache
def projection(n,L,core,d):
    g=(n+1)//2
    # Pad one extra position when n is odd and use the full virtual grid either way.
    slots=[]
    for par in range(2):
        G=tuple(x for x in range(n)if x%2==par)
        first=[{}for _ in range(d)];second=[{}for _ in range(d)]
        for l in range(core,(n-1)//d+2):
            for s in range(n-(l-1)*d):
                f=s+(l-1)*d
                r=s%d
                line=[x//2 for x in range(s,f+1,d)if x%2==par]
                for z in range(n):
                    if z%d==r and s-d<=z<=f+d:continue
                    Y=tuple(line)if z%2!=par else tuple(sorted(line+[z//2]))
                    bill=loss(g,L,Y)
                    first[r].setdefault(z,[]).append((s,f,bill))
        for r in range(d):
            for z,rows in first[r].items():
                first[r][z]=min(v for _,_,v in rows)
                best=10**6;ends=[10**6]*n
                for x,y,m in rows:ends[y]=min(ends[y],m)
                for i in range(1,n):ends[i]=min(ends[i],ends[i-1])
                for x,y,m in rows:
                    t=x+d if d%2==0 and 2*z==2*x+d else x
                    best=min(best,max(ends[t],m))
                if best<10**6:second[r][z]=best
        slots.append((first,second))
    return slots
@cache
def col(n,d,r):return sum(1<<x for x in range(r,n,d))
def maxlabels(n,d,sets,m):
    valid=[sum(1<<z for z,v in row.items()if v<=m) for row in sets]
    if d==1:return valid[0].bit_count()
    b=(n+d-1)//d
    best=0;triangle=[]
    for r,A in enumerate(valid):
        mask=col(n,d,r)
        u=0;ls=[]
        for j,B in enumerate(valid):
            if j==r:continue
            y=B&mask
            ls.append(y.bit_count())
            best=max(best,(A|y).bit_count())
        if len(ls)>1:
            best=max(best,1+A.bit_count())
        triangle.append(max(1,max(ls)))
    if d>=3:best=max(best,sum(sorted(triangle,reverse=True)[:3]))
    return min(best,sum(1 for i in range(n) if any((u>>i)&1 for u in valid)))
@cache
def caps(n,L,core,d,m):
    # Support triangle has either one incoming residue or a common label.
    rows=projection(n,L,core,d)
    return tuple(max(maxlabels(n,d,s[i],m) for s in rows)for i in [0,1])
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:]):
        for m in range(0,100,5):
            vals=[caps(n,7,6,d,m)for d in range(1,(n-1)//5+1)]
            print(n,m,sum(sum(v)for v in vals),vals,flush=True)
@cache
def masksets(n,L,core,d,m):
    sets=projection(n,L,core,d)
    def compress(rows):
        labels=0
        for row in rows:
            for z,v in row.items():
                if v<=m:labels|=1<<z
        return labels
    return tuple(tuple(compress(s[i])for s in sets)for i in (0,1))
