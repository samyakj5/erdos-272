import cloud45
from circle9 import *
from verify_lower import split_box
from dataclasses import replace
from collections import Counter
from functools import cache,lru_cache
from time import monotonic
import wind30,dart2,reach24,peel28,tilt
import dart3
from dart3 import loss
star=l.star
@lru_cache(200000)
def shortfield(n,c,o,z,lo,hi,e):
 if lo>hi or lo<=c or (lo+1-o)*(n-hi-o)<=0:return 10**9
 # pick a B intersecting each crooked through c via guaranteed ordinary interval
 q=isqrt(e)
 if lo+q>hi-q:return 10**9
 charges=[(n-2)-x for x in tether9.rates(n,c,o,z,1)]
 front=[0]
 for x in charges:front.append(front[-1]+x)
 return max(front[b+q+1]-front[b-q] for b in range(lo+q,hi-q+1))

@lru_cache(120000)
def crooked(n,t,w,rest):
 v=min(t-1,n-t)//2
 best=0
 for x in range(max(0,w-(n-t)),min(w,t-1)+1):
    left=t-x;right=n+1-t-(w-x)
    count=0
    for d in range(1,v+1):
        count+=left<=2*d or right<=d or (left-2*d)*(right-d)<=rest
        count+=left<=d or right<=2*d or (left-d)*(right-2*d)<=rest
    for s,r in ((t-1,left-1),(n-t,right-1)):
        count+=min(s//4,s//4-r//4+s//6-r//6)
    best=max(best,count)
 return best

@cache
def tab(N,h,w):
 # w = bound on number of common neighbors
 return min((2*w*(h*(h-1)//2)+(N-h)*j*(j+1)+h*((j+1)**2//4))//(2*j) for j in range(1,h+1))
@cache
def inverse(N,h,q):
 return max([0]+[(2*j*q-(N-h)*j*(j+1)-h*((j+1)**2//4)+h*(h-1)-1)//(h*(h-1)) for j in range(1,h+1)])
@cache
def trip(n,h,t,off,low):
 N=n-1
 T=N-1+(h-1)*max(n-t,(n+1)//2)
 return max((min(T,tab(N,h,max(1,2*N-2-u)))+2*u for u in range(max(n,low),off+1)),default=0)

@lru_cache(100000)
def central(n,t,a,z,o,e):
 if a*a<=e or min(t,n+1-t)<=o:return 0
 s=tether9.rates(n,t-1,o,z,1)
 s[t-1]=n
 best=0
 for l in range(1,a+1):
    r=e//l+1
    if r>a or (a+1-l)*(a+1-r)<=z:continue
    # an actual interval with endpoints in this rectangle must be hit by B
    best=max(best,min(s[a-l:n-a+r]))
 return best

def candle(n,h,G,X,off,full,chat):
 k=3;o=G.hi;z=G.hz
 ask=star(n,1,h)+off-full
 a=min(X.A,X.T)
 mid=a>=h-1 and (a-h+2)**2>z and G.he<h*(h-1)//2
 for t in range(max(1,a-h+2 if mid else 1),(n+1)//2+1):
    loss=max(dart3.price(n,k,h,t-1),reach24.cost(n,k,h,t-1,a-1,max(0,a-isqrt(z)),G.he,ask))
    if loss>=ask:continue
    R0=star(n,1,h)-central(n,t,a,z,o,G.he)
    if R0+off<=full+loss:continue
    hi=off
    N=n-1
    if o==G.lo and o<=25 and hi>n:
        val=cloud45.cross(n,4,o,z,G.he,a)
        if val<=full+loss:
            # Need more than this many triples.
            q=max(0,2*(full+loss+1-val)-13)
            den=N*h*(h-1)
            co=inverse(N,h,q)
            if co>=2:hi=min(hi,2*N-2-co)
            if hi<n or R0+hi<=full+loss:continue
    q=isqrt(G.he)
    if t<=a-q-1 and (a-q)**2>z:
        alt=shortfield(n,t-1,o,z,a-1-q,n-a+q,G.he)
        if alt+hi<=full+loss:continue
    if t<=o:return False
    d=t-o
    j=(isqrt(1+8*z)-1)//2
    if mid:d=max(d,a-h+2)
    R=0
    for u in range(min(n-1-o,z//d)+1):
        w=min(o+u,h)
        rv=star(n,1,w)
        rest=z-u*d
        if j<a and j<d:
            rv=min(rv,star(n,1,min(h,o+j))-rest)
        rv=min(rv,R0-rest)
        free=star(n,1,o+u)+rest
        cap=(free+trip(n,h,t,hi,full+loss-rv-rest+1)+crooked(n,t,o+u,rest))//2
        R=max(R,min(rv+rest+hi,cap)-full-loss)
    if R>0:
        if chat:print('fail',G,full,off,t,loss,R,flush=True)
        return False
 return True
def evaluate(n,h,G,B,L,goal,chat):
    z=G.hz;o=G.hi
    a=k=3;a-=1
    U=a*a*(n-2-a)
    R=star(n,1,h)
    if G.hi==G.lo and G.la==G.ha and G.hi<n and (n-G.hi+1-G.la)%2:return goal,'parity'
    X=l.Geometry(B,G,2)
    rho=mosaic.bonus(X)
    cost=loss(n,3,h)
    val=R+U-rho-cost
    if val<=goal:return val,'base'
    joint=tether9.check(n,3,h,o,z)
    w=0
    for t in range(1,(h-2)//3+2):
        if t>1:
            z1=X.near(t-1)
            if t==2 and h>=6:z1=min(z1,l.one_label(n,h,min(l.m(n),G.D//4)))
            w+=z1
        off=a*star(n,t,a)-a*a*(a+1)//2
        U=min(U,(off+w)//t)
        val=min(val,R+(off+w-rho)//t-cost,R+U-joint)
    if U<=L:return goal,'low'
    if val<=goal:return val,'adjust'
    if h>=6:
        nr=[X.near(i)for i in range(1,(h-2)//3+1)]
        U=min(U,min(tilt.pocket(B,G,t,nr,o,True)for t in range(2,min(3,h-2)+1)))
    a=min(X.A,X.T)
    val=min(val,peel28.peel(n,3,h,3,o,z,G.he,a,U)-cost,peel28.sail(n,3,o,z,G.he,a)-cost)
    if val<=goal:return val,'peel'
    if o==G.lo and o<=25 and cloud45.cross(n,3,o,z,G.he,a)-cost<=goal:return goal,'cloud'
    N=n-1
    E=tab(N,h,1)
    if o==G.lo and o<=25 and cloud45.cross(n,4,o,z,G.he,a)+(E+13)//2-cost<=goal:
        low=min(2*(n-3),U)
        if R+low-cost<=goal or candle(n,h,G,X,low,goal,False):return goal,'squarefree'
    if candle(n,h,G,X,U,goal,chat):return goal,'candle'
    return val,'open'
def check(n,h):
 assert 3<h<=10
 k=3;B=l.Improved(n,n,k,k,h,h,True)
 L=minU(n,h)
 spare=4*(l.goal(n)-l.M(n)+l.m(n)+l.regloss(n,n,k))-(n+1)**2
 s=Counter()
 pending=[l.Geo((n+1)**2)]
 start=monotonic()
 while pending:
    G=pending.pop().tighten(n,n)
    if G is None:continue
    s['boxes']+=1
    need=G.minimum(n);goal=(need+spare)//4
    val,what=evaluate(n,h,G,B,L,goal,False)
    req=4*val-spare
    if req<=need:s[what]+=1;continue
    if req<=G.D-max(1,(G.D-need)//30):
        s['descent']+=1;pending.append(replace(G,D=req-1));continue
    new=split_box(G,n,n,spare)
    if not new or s['boxes']>=20000:
        print('FAIL',n,h,s['boxes'],G,val,goal,flush=True)
        evaluate(n,h,G,B,L,goal,True)
        return
    if req<=G.D:new=[replace(g,D=req-1) for g in new]
    s['split']+=1;pending.extend(new)
 print('CLEAR',n,h,s['boxes'],round(monotonic()-start,3),dict(s),flush=True)
if __name__=='__main__':
 for v in sys.argv[1:]:
    if ':' in v:
        n,h=map(int,v.split(':'))
        check(n,h)













