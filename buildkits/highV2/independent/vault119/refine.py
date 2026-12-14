from collections import defaultdict
from pathlib import Path
import sys
D=Path(__file__).resolve().parents[2]/'agents/structure'
src=D/'orbit119.py'
ns={'__file__':str(src),'__name__':'orbitrefine'}
def failed(inc,out):
 starts=iter(x.split()for x in Path(inc).read_text().splitlines() if x.startswith("start")); bad=[]
 result=defaultdict(dict)
 for l in Path(out).read_text().splitlines():
    z=l.split()
    if z[0]=="fail":bad.append(tuple(map(int,z[1:5])))
    if z[0]=="board":
        tag=next(starts)
        assert tag[1:3]==z[1:3]
        for n,h,d,q in bad:
            assert [str(n),str(h)]==z[1:3]
            result[n,h].setdefault((d,q),set()).add(int(tag[-1]))
        bad=[]
 assert not bad and not next(starts,None)
 return result
def source(delta,sp):
    s=src.read_text().replace('return n<=90','return True').replace('packages2(n,h,D,3)',f'packages2(n,h,D,{sp})').replace('spacing=3 if refined(n,h)',f'spacing={sp} if refined(n,h)')
    s=s.replace('work=[(d,min(m(n),d+step-1)) for d in range(0,m(n)+1,step)]','work=[(d,min(r,d+step-1)) for l,r in todo for d in range(l,r+1,step)]').replace('for k in range(3,7):','for k in sorted(next(ks for (l,r),ks in todo.items() if l<=d<=D<=r)):').replace('2 if (n,h)==(81,28) else 7 if refined(n,h) else 35',str(delta-1))
    return s
if __name__=='__main__':
 inc,out,l,h,d,sp=sys.argv[1:7]
 exec(compile(source(int(d),int(sp)),str(src),'exec'),ns)
 for (n,q),todo in sorted(failed(inc,out).items(),reverse=True):
    if int(l)<=n<=int(h):
        ns['todo']=todo
        ns['trial'](n,q,250)

