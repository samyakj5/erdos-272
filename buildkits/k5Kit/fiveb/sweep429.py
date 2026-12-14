"""Minimum size five with at most n members of size exactly five."""
from pathlib import Path
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
import ap407
def proof(n,cap):
 assert __debug__ and 25<=n<=36 and 0<=cap<=n
 start=time.monotonic();hold=[]
 for p in range((n-1)//2,-1,-1):
    ok=ap407.verify(n,p,14,0,cap,level=0,cut=0)>0
    if not ok and n>=34:
       import ap411
       ok=ap411.verify(n,p,15,0,cap,level=0,cut=0)>0
    if not ok:hold.append(p)
    print('pivot',n,p,'PASS' if ok else 'OPEN',cap,round(time.monotonic()-start,3),flush=True)
 print('final',n,'PASS' if not hold else 'OPEN',cap,hold,round(time.monotonic()-start,3),flush=True)
 return not hold
if __name__=='__main__':
 status=[proof(int(x),int(x)) for x in sys.argv[1:]]
 if not all(status):raise SystemExit(1)
