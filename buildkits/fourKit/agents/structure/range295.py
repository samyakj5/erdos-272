from pathlib import Path
import sys,time,collections
sys.path.insert(0,str(Path(__file__).resolve().parent))
def regular(n):
    def cap(v):return sum(min(t,v+1-t)for t in range(4,v+1))
    return sum(cap((n-1)//d+1)for d in range(2,(n-1)//3+1))
def target(n,A,T):return n*(n-1)//2+(n+3)//4-regular(n)-A*T

from functools import lru_cache
@lru_cache(None)
def hull(n,p):
    out=0
    for d in range(2,(n-1)//3+1):
        counts=[0]*d
        for a in range(p+1):
            b=max(a+3*d,p+(a-p)%d)
            if b<n:counts[a%d]+=1+(n-1-b)//d
        out+=max(counts)
    return out

def quota(n,target):
    if target<7*n-22:return target-(n-1)
    return target-min(n-1,max(4,8*n-26-target))
import span295,span290,span264,match262

def check(n,A,T,lz,z,le,e,high,dbg=False):
    needed=target(n,A,T)+lz+le
    o=n+1-A-T
    bonus=regular(n)-max(hull(n,p)for p in range(A-1,A+o))
    assert bonus>=0
    total=tr=10**6
    for m in (8,):
        f,r=span295.bound(n,A,T,z,e,4,m)
        total=min(total,f);tr=min(tr,r)
        if total<=quota(n,needed+bonus):return 'raw'
        if total<=needed+bonus-1 and tr<=needed+bonus-n+1:return 'root'
    if o>=11 or n<=3*o:return False
    q=1
    while (A-q)*(T-q)>z:q+=1
    if q<2:return False
    norm=total-bonus;reduced=tr-bonus
    if o:
        cost=match262.price(n,A,T,q,0,0,z,e,())
        norm=min(norm,span264.price(n,A,T,z,e)+cost)
        special=span264.price(n,A,T,z,e,4,4,2)+cost
        internal=span264.price(n,A,T,z,e,4,4,1)+match262.price(n,A,T,q,0,0,z,e,(),2)
        reduced=min(reduced,max(special,internal))
    if norm<=quota(n,needed):return 'proj'
    if norm<=needed-1 and reduced<=needed-n+1:return 'paired'
    if high<1:return False
    goal=needed-1 if reduced<=needed-n+1 else quota(n,needed)
    if match262.test(n,A,T,lz,z,e,goal,high,3,4,dbg):return 'angular'
    if high>=2:
        f,r=span290.bound(n,A,T,z,e,4,12)
        total=min(total,f);tr=min(tr,r)
        if total<=quota(n,needed+bonus):return 'nest'
        if total<=needed+bonus-1 and tr<=needed+bonus-n+1:return 'mixed'
        if high==3:
            goal=needed-1 if tr<=needed+bonus-n+1 else quota(n,needed)
            if match262.test(n,A,T,lz,z,e,goal,5,5,4,dbg):return 'step5'
    return False

def prove(n,o,zmax):
    counts=collections.Counter()
    for A in range(1,(n+1-o)//2+1):
        T=n+1-o-A
        stack=[(0,min((A-1)*(T-1),zmax),0,A*T-1)]
        while stack:
            lz,z,le,e=stack.pop()
            if lz+le>=A*T:continue
            z=min(z,A*T-le-1);e=min(e,A*T-lz-1)
            counts['checks']+=1
            width=z-lz+e-le
            high=3 if width==0 else 2 if width<=4 else 1
            result=check(n,A,T,lz,z,le,e,high)
            if result:
                counts[result]+=1;continue
            if not width:return counts,(A,T,z,e)
            if (z-lz)*2>=e-le:
                m=(lz+z)//2
                stack.extend([(lz,m,le,e),(m+1,z,le,e)])
            else:
                m=(le+e)//2
                stack.extend([(lz,z,le,m),(lz,z,m+1,e)])
    return counts,None

def run(lo,hi,o,d):
    assert __debug__ and 21<=lo<=hi<=64 and 0<=o<lo and d>0
    st=time.monotonic();bad=0;checked=0
    for n in range(lo,hi+1):
        z=n*n//d
        counts,fail=prove(n,o,z)
        print('PASS'if fail is None else 'FAIL',n,o,z,dict(counts),fail,flush=True)
        bad+=fail is not None;checked+=counts['checks']
    print('total',lo,hi,o,d,checked,bad,round(time.monotonic()-st,3))
if __name__=='__main__':run(*map(int,sys.argv[1:]))
