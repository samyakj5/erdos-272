"""Checked box cover of consecutive board sizes with exact k,h and short-branch alternatives."""
from launch import *
import sys
if '--gap' in sys.argv:import gappair
if not __debug__:raise RuntimeError('Do not turn off assertions.')
def sweep_group(a,b,k,hmax,budget,group=1,code=0):
    # group=1 uses exact h. Alternatives are 1,2,3 for first and second (both overlap choices).
    assert 120<=a<=b<=299 and 6<=k<=hmax<=min(max(10,2*a//25),17) and group>0 and 0<=code<=3
    tasks=[(a,b,h,min(h+group-1,hmax),br)for h in range(k,hmax+1,group)for br in (1,2,3)if not code or br==code]
    total=bad=proved=0
    start=perf_counter()
    while tasks:
        lo,hi,h,v,br=tasks.pop(0)
        B=Slender(lo,hi,k,k,h,v,False,min(2,br),br==3)
        size=verifier.prove(B,maxboxes=budget if lo<hi or h<v else max(120000,budget))
        count=size[0]['boxes']
        total+=count
        f=size[1]
        if f is None:
            proved+=(hi-lo+1)*(v-h+1)
            print('PASS',lo,hi,k,h,v,br,count,round(perf_counter()-start,2),dict(size[0]),flush=True)
        elif lo==hi and h==v:
            bad+=1;print('FAIL',B,count,f,flush=True)
        elif hi-lo>=v-h:
            mid=(lo+hi)//2
            tasks.extend([(lo,mid,h,v,br),(mid+1,hi,h,v,br)])
        else:
            mid=(h+v)//2
            tasks.extend([(lo,hi,h,mid,br),(lo,hi,mid+1,v,br)])
    need=(hmax+1-k)*(b-a+1)*(1 if code else 3)
    assert bad+proved==need
    print('Sweep',a,b,k,hmax,proved,need,bad,total,round(perf_counter()-start,2),flush=True)
    return bad
if __name__=='__main__':
    r=sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
