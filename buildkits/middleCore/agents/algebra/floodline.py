"""Possible interior labels and exterior core positions on each short residue line."""
from undertow import *
import undertow
@lru_cache(50000)
def allowed(a,t,d,start,last):
    w=a+t-1
    terms=list(range(start,last+1,d))
    seen=set(terms)
    pairs=tuple(zip(terms,terms[1:]))
    low=max([0]+[u for u in terms if u<=a])
    high=min([w+1]+[u for u in terms if u>=a])
    out={}
    for y in range(w+1):
        if y in seen:continue
        eps=0
        if y:
            prev=0
            for u,v in pairs:
                if 2*y==u+v:continue
                i=min(u,y);j=max(v,y)
                if i>=a or j<=a:break
                eps+=(i-prev)*(w+1-j)
                prev=i
            else:
                eps=-1-eps
            if eps>=0:continue
            eps=-1-eps
        r=low if y==0 or y>a else max(y,low)
        s=w+1-(high if y<a else min(y,high))
        area=(a-r)*(t-s)
        key=area,r*s,eps
        out[key]=out.get(key,0)|(1<<y)
    return tuple((u,v,w0,bits) for (u,v,w0),bits in out.items())
@lru_cache(45000)
def price_mask(a,t,d,start,last,z,e):
    supp=0
    for area,u,eps,bits in allowed(a,t,d,start,last):
        m=area-e
        if eps>z or m+eps>z:continue
        if m>0 and (m+u>z or (z-m-u)**2<4*m*u):continue
        supp|=bits
    return supp
@lru_cache(3000)
def choices(n,d,L,o,a,t):
    w=a+t-1
    ext=((1<<o)-1)*(1+(1<<(o+w)))
    grid=tuple(sum(1<<j for j in range(i,n+o,d))for i in range(d))
    choices=[]
    for s in range(1-o,w+o+1-(L-1)*d):
        for end in range(s+(L-1)*d,min(w+o+1,s+n),d):
            r=(s+o-1)%d
            start=s+max(0,(-s+d)//d)*d
            finish=end-max(0,(end-w+d-1)//d)*d
            lo=max(0,1-s);hi=min(o,n-end)
            if lo>hi:continue
            block=grid[r]&(((1<<min(n+o,end+o+d))-1)^((1<<max(0,s+o-1-d))-1))
            choices.append((r,start,finish,lo,hi,ext&~block,block>>o))
    return grid,choices
@lru_cache(40000)
def volumes(n,d,L,o,a,t,z,e):
    # Among all placements, bound one core residue and a pair of residues.
    grid,opts=choices(n,d,L,o,a,t)
    acc=[[0]*d for i in range(o+1)]
    for r,start,finish,lo,hi,ext,inside in opts:
        mask=price_mask(a,t,d,start,finish,z,e)
        labs=((mask>>1)&~inside)<<o
        if mask&1:labs|=ext
        if labs:
            for i in range(lo,hi+1):acc[i][r]|=labs
    wh=0;pair=0
    for i,lines in enumerate(acc):
        board=((1<<n)-1)<<(o-i)
        lines=[u&board for u in lines]
        total=0;extra=0
        for r,u in enumerate(lines):
            if not u:continue
            ct=u.bit_count()
            if ct>wh:wh=ct
            if ct+(n+d-1)//d>pair:
                pair=max(pair,ct+max((v&grid[r]).bit_count()for q,v in enumerate(lines)if q!=r))
    return wh,pair
former=undertow.fullcap
def fullcap(n,d,L,H,o,z,w,e,a,t,m,q):
    old=former(n,d,L,H,o,z,w,e,a,t,m,q)
    b=(n+d-1)//d
    if min(a,t)<=0 or n-o!=w or a+t-1!=w or d<2 or b>2*L-3:return old
    wh,pair=volumes(n,d,L,o,a,t,z,e)
    leaves=max(0,min(H-1,d-1,n-(L-1)*d-1))
    full=max(3,leaves)
    many=max(2*H,wh+leaves)
    return min(old,max(0,max(min(m+1,pair),min(m+3,3*b+3),many)-full))
undertow.fullcap=fullcap
