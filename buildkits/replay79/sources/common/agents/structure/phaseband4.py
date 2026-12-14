"""One-label exposure masks by common residue and guaranteed interval coverage."""
from functools import lru_cache
from phaseband import frontier
@lru_cache(30000)
def limits(A,B,z,e):
    # For y on the A arm choose u left and r right empty cells.
    E=A*B if z>=A*B else (A*B*e)//(A*B-z)
    caps=[A]
    u=A
    cost=0
    for r in range(1,B+1):
        cost+=min(u,max(0,A-z//(B-r+1)))
        while cost>e:
            cost-=min(r,max(0,B-z//(A-u+1)))
            u-=1
        caps.append(min(u,E//r))
    return caps
@lru_cache(100000)
def grid(w,d):
    return ((1<<(d*((w+d-1)//d)))-1)//((1<<d)-1)

def candidate(A,B,z,E,G,x,d,L):
    j=max(0,(-x+d-1)//d)
    u=x+j*d
    m=max(0,min(L-j,1+(A+B-2-u)//d))
    u+=1-A
    v=u+(m-1)*d
    if not m:l=A;r=B
    elif u>0:l=A;r=u
    elif v<0:l=-v;r=B
    else:l=(-u)%d;r=u%d
    w=A+B-1
    left=frontier(A,B,z,u,u+d,m,d)
    right=frontier(B,A,z,-v,-v+d,m,d)
    if l<=E[r]:
        mask=(1<<w)|((1<<left)-1)|(((1<<right)-1)<<(w-right))
    else:
        top=A-1-E[r];end=B-1-G[l]
        # The nearest opposite arm must be hit by the label itself.
        mask=(((1<<left)-1)&(-1<<top)) if top<left else 0
        if end<right:mask|=((1<<(right-end))-1)<<(w-right)
    if d%2==0 and m>=2:
        for k in range(m-1):
            y=u+k*d+d//2
            if y<0 and min(l,-y)>E[r]:continue
            if y>0 and min(r,y)>G[l]:continue
            for j in range(m-1):
                if j==k:continue
                t=min(y,u+j*d)
                h=max(y,u+(j+1)*d)
                if t>=0 or h<=0 or (A+t)*(B-h)>z:break
            else:mask|=1<<(y+A-1)
    return mask

@lru_cache(160000)
def reach(n,L,d,A,B,z,e):
    if min(A,B)<=0 or A+B>n+1:return n,n
    w=A+B-1
    o=n-w
    b=1+(n-1)//d
    if d==1 and o>4:return n,n
    E=limits(A,B,z,e)
    G=limits(B,A,z,e)
    first=[0]*d;second=[0]*d
    rows=[[]for _ in range(d)]
    span=(L-1)*d
    for x in range(-o,n-span):
        i=x%d
        mask=candidate(A,B,z,E,G,x,d,L)
        if not mask:continue
        first[i]|=mask
        if b>=2*L-2:
            for t,other in rows[i]:
                if (L-1)*d<=x-t<n-span:
                    second[i]|=mask&other
                elif (L-2)*d==x-t<n-span and d%2==0:
                    u=x+d//2
                    second[i]|=mask&other&(1<<(u if 0<=u<w else w))
            rows[i].append((x,mask))
    def count(masks):
        base=grid(w,d)
        top=(1<<w)-1
        allms=0
        for ms in masks:allms|=ms
        ext=o if allms>>w else 0
        if not allms:return 0
        allms&=top
        uniq=allms.bit_count()+ext
        best=min(3*b,uniq) if d>=3 else 0
        if best==uniq:return best
        for r,ms in enumerate(masks):
            R=(base<<r)&top
            inner=((ms&top)|(allms&R)).bit_count()
            extra=ext if ms>>w else min(ext,b-R.bit_count())
            best=max(best,inner+extra)
        return best
    return count(first),count(second)
