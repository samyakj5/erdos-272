import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from check import task
from time import monotonic
import sys
n,h,c,lo,hi=map(int,sys.argv[1].split(':'))
assert 22<=n<=31 and h==4 and 0<=c<(n+1)//2 and 0<=lo<=hi<n
st=monotonic();ok=1
for p in range(lo,hi+1):
 t,k,w=task(n,h,c,p)
 print('PIV',n,h,c,p,t,k,round(monotonic()-st,2),flush=True)
 if t!=1:print("OPEN",n,h,c,p,t,k,w,flush=True);ok=0
print('FINISH',n,h,c,lo,hi,ok,flush=True)
sys.exit(1-ok)

