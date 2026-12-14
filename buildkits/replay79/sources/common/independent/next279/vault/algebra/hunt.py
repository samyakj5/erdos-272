from portal import *
from terrain import probe
def test(B,G):
    v=steep(B,G)
    if B.lower() in PNEW:
        q=advanced(B,G)
        if B.H>B.lower() and B.H in PNEW:q=min(q,advanced(B,G,B.H))
        v=min(v,((q+B.budget4())//4+1,0,'rate'))
    if B.lower() in QSTAR:
        q=price3(B,G)
        v=min(v,((q+B.budget4())//4+1,0,'sharp'))
    return v
def read(w):
 for s in open(w):
    p=s.index(') (')+1;b=eval(s[:p]);v=eval(s[p+1:]);yield b,v[-1],v
if __name__=='__main__':
 for n in [int(x)for x in sys.argv if x.isdigit()]:
    for k in range(7,13):
      for h,br in [(k,1),(k+1,1),(k,2)]:
        if h>2*n//25:continue
        print(*probe(n,k,h,h,None,br,160,272+k,test),flush=True)

