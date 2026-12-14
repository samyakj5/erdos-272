"""Project a retained occurrence simultaneously to the long step-two and step-three grids."""
from functools import cache,lru_cache
from parityrows import *
@cache
def extra(n,L,core,d,p):
    g=(n+p-1)//p
    # Pad one extra position when n is odd and use the full virtual grid either way.
    slots=[]
    for par in range(p):
        G=tuple(x for x in range(n)if x%p==par)
        first=[{}for _ in range(d)];second=[{}for _ in range(d)]
        for l in range(core,(n-1)//d+2):
            for s in range(n-(l-1)*d):
                f=s+(l-1)*d
                r=s%d
                line=[x//p for x in range(s,f+1,d)if x%p==par]
                for z in range(n):
                    if z%d==r and s-d<=z<=f+d:continue
                    Y=tuple(line)if z%p!=par else tuple(sorted(line+[z//p]))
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
def measure(n,d,valid):
    masks=0;best=0;triangle=[]
    for r,x in enumerate(valid):
        masks|=x
        if d==1:return x.bit_count(),x
        available=0
        s=x.bit_count();mask=col(n,d,r)
        for j,y in enumerate(valid):
            if j!=r:
                z=y&mask
                available=max(available,z.bit_count())
                best=max(best,(x|z).bit_count())
        if d>=3:best=max(best,s+1)
        triangle.append(max(1,available))
    if d>=3:best=max(best,sum(sorted(triangle,reverse=True)[:3]))
    return min(best,masks.bit_count()),masks
@lru_cache(30000)
def compact(n,d,core,p,m):
    L=7
    rows=projection(n,L,core,d)if p==2 else extra(n,L,core,d,p)
    return tuple(tuple(tuple(sum(1<<z for z,v in a.items()if v<=m)for a in s[i])for s in rows)for i in (0,1))
@lru_cache(90000)
def savings3(n,d,core,m2,m3):
    ret=[]
    for i in range(2):
        values=[]
        for U in compact(n,d,core,2,m2)[i]:
            for V in compact(n,d,core,3,m3)[i]:
                values.append(measure(n,d,[u&v for u,v in zip(U,V)]))
        ret.append((max(v for v,_ in values),tuple(w for _,w in values)))
    return ret
