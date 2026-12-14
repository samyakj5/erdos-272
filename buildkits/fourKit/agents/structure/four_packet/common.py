"""A single k=4, h<=11 wrapper round the small-board geometry estimates."""
import sys,time
from pathlib import Path
here=Path(__file__).resolve().parents[3]/'independent'/'next279'/'shoal'/'algebra'
sys.path.insert(0,str(here))
if not __debug__:raise RuntimeError("assertions required")
if sys.platform=='darwin':sys.argv.append('--side')
sys.argv+=['--simple','--boost','--gap']
import probe44 as v
def run(n,H):
    assert 70<=n<=181 and 4<=H<=11
    v.verifier.estimate=v.gates
    t=time.monotonic()
    failed=boxes=0
    for h in range(4,H+1):
        for j in (1,2,3):
            B=v.march.Slender(n,n,4,4,h,h,False,min(2,j),j==3)
            s,f=v.verifier.prove(B,maxboxes=60000)
            boxes+=s['boxes']
            if f is None:print('PASS',n,n,4,h,h,j,s['boxes'],round(time.monotonic()-t,3),dict(s),flush=True)
            else:
                failed+=1
                print('FAIL',n,n,4,h,h,j,s['boxes'],f,flush=True)
    print('common',n,H,failed,boxes,round(time.monotonic()-t,3),flush=True)
if __name__=='__main__':
    for x in (v for v in sys.argv[1:] if not v.startswith('--')):
        a,b,h=map(int,x.split(':'))
        for n in range(a,b+1):run(n,h)
    print('imports',*[p.stem for p in sorted({Path(m.__file__).resolve() for m in sys.modules.values() if getattr(m,'__file__',None)})if p.is_relative_to(here.parent)])
