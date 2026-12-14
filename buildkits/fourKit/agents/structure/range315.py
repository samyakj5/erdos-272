from pathlib import Path
import sys,time,collections
sys.path.insert(0,str(Path(__file__).resolve().parent))
from range295 import regular as regular4,target as target4
from functools import lru_cache
import span295,span290,span264,match262,match311,wing315

@lru_cache(None)
def reg5(n):
    return sum(sum(min(h,v+1-h)for h in range(5,v+1)) for d in range(2,(n-1)//4+1) for v in [(n+d-1)//d])
@lru_cache(None)
def regular(n):
    return reg5(n)+sum(min(2,(n+d-1)//d-3)for d in range(2,(n-1)//3+1))
def target(n,A,T):
    return n*(n-1)//2+(n+3)//4-regular(n)-A*T
@lru_cache(None)
def hull(n,p):
    out=0
    for d in range(2,(n-1)//3+1):
       long=[0]*d;short=[0]*d
       for a in range(p+1):
          b=max(a+3*d,p+(a-p)%d)
          if b<n:
             if b==a+3*d:
                short[a%d]+=1;b+=d
             if b<n:long[a%d]+=1+(n-1-b)//d
       out+=max(x+min(2,y) for x,y in zip(long,short))
    return out
def first(n,A,T,lz,z,le,e,width,stats,dbg=False):
    needed=target(n,A,T)+lz+le
    o=n+1-A-T
    bonus=regular(n)-max(hull(n,p)for p in range(A-1,A+o))
    assert bonus>=0
    if needed+bonus>=13*n-59:return 'nominal'
    if width>90:return False
    if o<=2:
        f,r=span295.bound(n,A,T,z,e,4,8)
        if f<=needed+bonus:return 'raw'
    if o<11 and 3*o<n:
       q=1
       while (A-q)*(T-q)>z:q+=1
       if q>=2:
          v=needed+regular(n)-reg5(n)-n
          if o:
              cost=match311.price(n,A,T,q,0,0,z,e,())
              f=span264.price(n,A,T,z,e)+cost
              if f<=v:return 'proj'
          if width<=45 or e<=48:
              if match311.test(n,A,T,lz,z,e,v,2,3,4,dbg):return 'angle'
              if width<=14 and match311.test(n,A,T,lz,z,e,v,4,4,4,dbg):return 'angle4'
              if not width and match311.test(n,A,T,lz,z,e,v,5,5,4,dbg):return 'angle5'
    if width>44:return False
    if needed+bonus<8*n-40 and width>0:return False
    for i in range(o+1):
        if A==T and i>o-i:break
        saved=regular(n)-hull(n,A-1+i)
        if needed+saved>=13*n-59:continue
        stats['calls']+=1
        trial=wing315.trial(n,A,T,z,e,i,lz+le,0,dbg)
        if trial!=1:
            stats['fail'+str(trial)]+=1
            return False
    return 'witness'

def solve(n,o,A,out=True,dbg=False,limit=0):
    st=time.monotonic()
    T=n+1-o-A
    assert 22<=n<=58 and 1<=A<=T and o>=0 and __debug__
    stats=collections.Counter()
    stack=[(0,(A-1)*(T-1),0,A*T-1)]
    while stack:
        lz,z,le,e=stack.pop()
        budget=13*n-60-target(n,A,T)
        z=min(z,A*T-le-1,budget-le);e=min(e,A*T-lz-1,budget-lz)
        if z<lz or e<le:continue
        stats['checks']+=1
        if stats['checks']%100==0 and out:print('part',n,o,A,stats['checks'],(lz,z,le,e),dict(stats),round(time.monotonic()-st,2),flush=True)
        w=z-lz+e-le
        result=first(n,A,T,lz,z,le,e,w,stats,dbg)
        if result:
            stats[result]+=1;continue
        if w==0:return stats,(z,e)
        if limit and stats['checks']>=limit:return stats,('limit',)
        if (z-lz)*2>=e-le:
            m=(lz+z)//2
            stack.extend([(lz,m,le,e),(m+1,z,le,e)])
        else:
            m=(le+e)//2
            stack.extend([(lz,z,le,m),(lz,z,m+1,e)])
    return stats,None

def run(n,o,firstA,lastA=0):
    assert __debug__ and 22<=n<=58 and 0<=o<=n-3
    if not lastA:lastA=firstA
    assert 1<=firstA<=lastA<=(n+1-o)//2
    t=time.monotonic();bad=0
    for A in range(firstA,lastA+1):
        st=time.monotonic()
        stats,fail=solve(n,o,A)
        print('PASS' if fail is None else 'FAIL',n,o,A,dict(stats),fail,round(time.monotonic()-st,3),flush=True)
        bad+=int(fail is not None)
    print('total',n,o,firstA,lastA,bad,round(time.monotonic()-t,3))
if __name__=='__main__':run(*map(int,sys.argv[1:]))
