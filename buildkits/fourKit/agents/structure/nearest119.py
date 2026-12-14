"""Nearest pairs in the presence of required central grid hits."""
from functools import lru_cache
from guard107 import improve
from guard100 import options,duplicate

@lru_cache(100000)
def fraction(B,C,signed,needed,excluded,delta):
    # On one side a nonzero distance v from the root is allowed only
    # if some available signed edge on its filled ray can meet every hit.
    num=0;den=1
    cnt=0
    for v in range(B-C,0,-1):
        if v<=excluded or v<=delta:break
        if all(any(x*signed>0 and x%v==0 for x in row)for row in needed):
            cnt+=1
            t=B+1-v-C
            if cnt*den>num*t:num,den=cnt,t
    return num,den
@lru_cache(150000)
def cap(c,p,prev,z,lo,hi,Q,obligations):
    needed=tuple(tuple(x-c for x in range(p-R+1,p+R)
            if (p-x)%d==t and x not in prev)
            for d,R,t in obligations if (p-c)%d!=t)
    if not needed:return 10**6
    width=Q or max([abs(p-c)+1]+[R for _,R,_ in obligations])
    a=p-lo+1-width
    b=hi-p-width
    money=max(0,z-a*b) if Q else z
    best=0
    for sign,B,C in [(-1,c-lo,a),(1,hi-c-1,b)]:
        ban=sum(sign*(i-c)>0 for i in prev)
        u,v=fraction(B,C,sign,needed,ban,sign*(p-c))
        best=max(best,u*money//v)
    return best

@lru_cache(80000)
def rates(n,L,A,T,r,s,Q,X,Y,left,modes):
    o=n+1-A-T
    p=left+A-1
    x=left+Y;y=o-left+X
    a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
    first=p-r;last=p+s
    m=last-first+1
    masks=[]
    for d in (2,3):
        G=options(n,L,first,last,x,y,a,b,left,o-left,d)
        I=improve(n,L,first,last,x,y,a,b,d)
        h=modes[d-2]
        choices=[]
        for mask,u,u2 in G:
            if mask and h>=0 and not any((p-first-t)%d==h for t in range(m)if mask&(1<<t)):continue
            choices.append((mask,u2,max(I[mask],u2)))
        assert choices
        masks.append(choices)
    ans=[]
    for mask,u2,d2 in masks[0]:
        for alt,v2,d3 in masks[1]:
            c=min(2,mask.bit_count());e=min(2,alt.bit_count())
            overlap=max(0,c+e-(mask|alt).bit_count())
            loss=0
            if overlap:
                index=((mask&alt)&-(mask&alt)).bit_length()-1
                assert index>=0
                cross,more=duplicate(n,first,last,x,y,a,b,left,o-left,index)
                loss=overlap*(cross+more)
            ans.append(((0,0),(c*d2,mask),(e*d3,alt),
                        (c*d2+e*d3-loss-overlap*((d2-u2)+(d3-v2)),mask|alt)))
    return tuple(ans)

def saveat(n,L,A,T,r,s,Q,X,Y,left,gains,obligations):
    modes=tuple(next((t for d,R,t in obligations if d==b),-1)for b in (2,3))
    qs=rates(n,L,A,T,r,s,Q,X,Y,left,modes)
    return min(max(pay+sum(v for i,v in enumerate(gains)if not (mask>>i)&1)for pay,mask in ls)for ls in qs)
