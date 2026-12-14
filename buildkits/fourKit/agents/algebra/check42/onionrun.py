from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from onion import native,I
from time import monotonic
def verify(n,p,w,cap=100000000):
    if not __debug__ or not (21<=n<=24 and 0<=p<=(n-1)//2 and 0<=w<=250 and 0<cap<=10**9):raise ValueError
    out=(I*259)();out[0]=1 if n<=23 else 2;out[1]=w
    tick=monotonic()
    ok=native(n,p,cap,out)
    print('ONION',n,p,w,'PASS'if ok==1 else 'FAIL',out[0],out[1],out[2],round(monotonic()-tick,3),flush=True)
    if ok!=1:raise RuntimeError
if __name__=='__main__':verify(*map(int,sys.argv[1:]))
