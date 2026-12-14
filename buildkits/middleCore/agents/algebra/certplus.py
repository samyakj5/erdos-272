import sys
if '--fast' in sys.argv:
    from accelerate import *
else:
    from plus import *
from collections import Counter
from time import perf_counter
def sizes(N,M):
    tops=[3,5,7,9]
    end=isqrt(90*90*M)//100
    tops+=list(range(10,end+1))
    tops +=[isqrt(c*c*M)//100 for c in (102,120,150,185,230,310)]
    z=2*M//25
    k=2
    for h in tops+[z]:
        h=min(h,z)
        if k<=h:
            yield k,h
            k=h+1
    assert k==z+1

def bands(N,M,k,u):
    z=2*M//25
    low=k
    end=min(z,max(2*u,M//25))
    yield Improved(N,M,k,u,low,end,False)
    low=end+1
    for top in [3*M//50,7*M//100,z]:
        if top>=low:
            yield Improved(N,M,k,u,low,top,True)
            low=top+1
    assert low==z+1

def test_range(N,M,ks=None,maximum=20000,mode='brief',refined=True):
    st=perf_counter()
    records=[]
    alls=Counter()
    failures=[]
    for k,u in sizes(N,M) if ks is None else ks:
        for b in bands(N,M,k,u):
            s,f=verifier.prove(b,maxboxes=maximum,refined=refined)
            records.append((s['boxes'],b))
            alls+=s
            if mode=='full' or f:
                print(b,s['boxes'],f,round(perf_counter()-st,2),flush=True)
            if f:failures.append((b,f))
    worst=max(records,key=lambda t:t[0])
    print(N,M,'bands',len(records),'failed',len(failures),'boxes',alls['boxes'],'worst',worst[0],worst[1].K,'seconds',round(perf_counter()-st,2),flush=True)
    return alls,failures

if __name__=='__main__':
    args=list(map(int,[x for x in sys.argv[1:] if x.isdigit()]))
    if args:
        test_range(*args[:2],ks=[(k,k) for k in args[2:]] or None,mode='full' if '--dbg' in sys.argv else 'brief')
