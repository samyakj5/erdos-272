"""All minimum-five families whose pairs of 5-members meet in one or four."""
from pathlib import Path
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ap411 as api
def proof(n):
 assert __debug__ and 24<=n<=37
 start=time.monotonic();hold=[]
 for p in range((n-1)//2,-1,-1):
    ok=False
    for q,mode in [(15,0)]:
       if api.verify(n,p,q,mode,n,level=0,cut=6)>0:
          ok=True
          break
    if not ok:hold.append(p)
    print('pivot',n,p,'PASS' if ok else 'OPEN',q,mode,round(time.monotonic()-start,3),flush=True)
 print('final',n,'PASS' if not hold else 'OPEN',hold,round(time.monotonic()-start,3),flush=True)
 return not hold
if __name__=='__main__':
 status=[proof(int(x)) for x in sys.argv[1:]]
 if not all(status):raise SystemExit(1)
