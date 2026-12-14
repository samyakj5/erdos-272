"""Inputs for priority.go with a refinement by the actual minimum member size."""
import sys
from pathlib import Path
from math import comb
from collections import defaultdict
from functools import cache
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from priority_main import m,bnd,goal,M,lower,medium,P,triple,second_pair
sys.path.insert(0,str(here.parent/'algebra'))
from newprice import QNEW,totalprice
from strong import gridfee
from slotgraph import packages

@cache
def shortfall(n,k,a,v):
    acc=[0]*n
    base=0
    for d in range(2,(n-1)//2+1):
        T=bnd(n,d)
        vals=range(3,min(T+1,k))
        if v and d in P:base+=gridfee(T,v,k,k)
        else:base+=max(1,v)*sum(min(i,T-i+1) for i in vals)
        for u in range(1,min(k-1,T)):
            acc[u*d]+=sum((v-(i-2 if d in P and v else 0) if v else 1)*min(i-u,T-i+1)
                          for i in range(max(3,a,u+1),min(T+1,k)))
    return base-max(acc),max(acc)

@cache
def witness(n,h,k,a):
    if k==h:return 10**9,10**9
    u=a-1;t=k-1
    raw=t*u*(2*n-4-u-t)//2
    return raw,raw+second_pair(n)*u*t

def trial(n,h,step):
    assert 150<=n<=209 and 12<=h<=15 and step>0
    q=QNEW[h];s=bnd(n,2)-2
    R=comb(n-1,2)-comb(n-1-h,2)
    J=goal(n)-M(n)-R
    L=max(n-1,lower(n,h))
    assert q>=s>0
    groups=defaultdict(list)
    for d in range(0,m(n)+1,step):
        D=min(m(n),d+step-1)
        packs=packages(n,h,D,6)
        W=max(w for w,v in packs)
        cost=(q-comb(h-1,2))*W+totalprice(n,h,D)
        if medium.uncovered(n,m(n)-D)+cost<q*(L+1):continue
        B=max(v+(q-comb(h-1,2))*w for w,v in packs)+totalprice(n,h,D)
        for k in range(3,h+1):
            p=triple(1)[k][1]
            p2=min(triple(2)[k][2],comb(k-1,2)-(k-1)//2)
            assert 1<=p<s
            def target(v,a,cap):
                lb,reb=shortfall(n,k,a,v)
                def charge(r,fee):
                    reserve=(r-triple(1)[max(a,3)][1])*(n-2) if a<k else 0
                    upper=B+fee-(q-v)*(L+1)-v*(J+d+1)-r*R+reserve
                    if upper<lb:return 0
                    return lb+(upper-lb)*v//(v-r)+1
                val=charge(p,0)
                if p<p2<v:
                    val=min(val,charge(p2,medium.surcharge(n,k,m(n)-D,p2)))
                val=min(val,v*(cap-J-d-1)+1)
                if val<=lb:return 0
                return val+reb
            results=[]
            for a in range(2,k+1):
                raw,wtd=witness(n,h,k,a)
                cap=min(raw,(wtd+W)//2)
                if cap<=max(L,J+d+shortfall(n,k,a,0)[0]):continue
                x,y=target(q,a,cap),target(s,a,cap)
                if min(x,y)>0:results.append((x,y))
            if results:
                groups[k].append((d,D,*map(max,zip(*results))))
    for k,rows in groups.items():
        print('start',n,h,q,s,0,m(n),k)
        for row in rows:print('box',*row)
        print('end',flush=True)
if __name__=='__main__':
 if len(sys.argv)==1:raise ValueError('Give at least one range')
 for z in sys.argv[1:]:
    n0,n1,h0,h1,step=map(int,z.split(','))
    assert n0<=n1 and h0<=h1
    for n in range(n0,n1+1):
        for h in range(h0,h1+1):trial(n,h,step)
