"""Require a succession of short central regular witnesses when their absence would suffice."""
from functools import lru_cache
import weight144
from active101 import best
from proj104 import credit
from proj105 import combine
from active99 import none

@lru_cache(30000)
def residues(i,j,d,R):
    g=i+j
    return sum({1<<(x%d)for x in range(1-R+(i+R-1)%g,R,g)})

@lru_cache(2000)
def grid(Q,r,s,mask):
    return tuple(tuple(int(all(residues(i,j,d,R)&(1<<t)for d,R,t in mask))for j in range(s+1,Q))for i in range(r+1,Q))

@lru_cache(12000)
def witness(n,L,A,T,Q,d,fee):
    if fee<=0:return None
    if none(n,L,A,T,Q,d)<fee:return None
    a=0;b=Q
    while b>a+1:
        u=(a+b)//2
        if none(n,L,A,T,u,d)>=fee:b=u
        else:a=u
    return b

@lru_cache(3000)
def layers(Q,r,s,H,mask,x,flip):
    f=grid(Q,r,s,mask)
    if flip:f=tuple(zip(*f))
    a=len(f);b=len(f[0])
    P=[[0]*(b+1)]
    for row in f:
        cur=0;z=[0]
        for j,y in enumerate(row,1):
            cur+=y
            z.append(P[-1][j]+cur)
        P.append(z)
    res=[0]
    for t in range(1,a+1):
        i=a-t
        u=min(b,H//(i+1))
        raw=max(min(H-i*v,min(x,P[-1][v])-P[i][v])for v in range(u+1))
        res.append(min(raw,t*H//a))
    return tuple(res)

@lru_cache(20000)
def fit(H,Q,r,s,mask):
    return best(H,grid(Q,r,s,mask))

def allowed(mask,L,d,R):
    for t in range(d):
        points=range(1-R+(t+R-1)%d,R,d)
        if len(points)>=L and all(any(abs(x)<v and x%m==h for x in points)for m,v,h in mask):
            yield t

def trial(n,L,A,T,Q,r,s,e,H,ext,surplus,wet,dry,D,cut,b,limit,dbg,z,force):
    o=n+1-A-T
    low=max(0,D-r*min(T-Q,D//(Q-r))-s*min(A-Q,D//(Q-s)))
    calls=0
    def check(mask):
        nonlocal calls
        calls+=1
        if calls>110:return False
        x=fit(H,Q,r,s,mask) if mask else H
        tail=min(ext,(o*x+min(o*x,surplus,credit(Q,r,s,H,e,o,x))+1)//2)
        carry=H*D-cut
        if (wet+2*carry)//(2*b)+tail<=limit:return True
        if mask:
            right=layers(Q,r,s,H,mask,x,False)
            left=layers(Q,r,s,H,mask,x,True)
            pay=combine(((right,T-Q),(left,A-Q)),D)
            pen=min(H*u-b*v for u,v in enumerate(pay)if u>=low)
            carry=min(carry,H*D-pen)
        current=(wet+2*carry)//(2*b)+tail
        if dbg:print('step',Q,r,s,mask,x,current,limit)
        if current<=limit:return True
        if (mask or force) and r+s<=8 and o<=9:
            paid,bag=weight144.bill(n,L,A,T,z,r,s,Q if force else 0,H,b,Q,mask)
            current=min(current,(paid+2*carry)//(2*b)+tail)
            if current<=limit:return True
        else:bag=dry
        if len(mask)>=5:return False
        raw=(min(dry,bag)+2*carry)//(2*b)+tail
        for d in (2,3,5,4,7,6):
            if any(d==p for p,_,_ in mask):continue
            use=raw if d in (2,3)or (d<=5 and d<=r+s+1) else current
            R=witness(n,L,A,T,Q,d,use-limit)
            if d in (2,3) and R is None and r+s<=8 and o<=9 and use-current>=1:
                part,_=weight144.bill(n,L,A,T,z,r,s,Q if force else 0,H,b,Q,mask,d)
                face=(part+2*carry)//(2*b)+tail
                R=witness(n,L,A,T,Q,d,face-limit)
            if R is None:continue
            todo=[(*mask,(d,R,t))for t in allowed(mask,L,d,R)]
            todo.sort(key=lambda m:-fit(H,Q,r,s,m))
            return all(check(m)for m in todo)
        return False
    return check(())
