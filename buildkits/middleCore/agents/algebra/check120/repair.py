"""One-board singleton repair for k=7 or k=8."""
if not __debug__:raise RuntimeError
from spectrum import *
import spindle
spindle.install()
if __name__=='__main__':
    n,k,h,j=[int(x)for x in sys.argv if x.isdigit()]
    assert '--simple' in sys.argv and 120<=n<=149 and 7<=k<=8 and k<=h<=10 and 1<=j<=3
    if k==8:
        import fir
        verifier.estimate=fir.lean
    B=march.Slender(n,n,k,k,h,h,False,min(j,2),j==3)
    stats,f=verifier.prove(B,maxboxes=120000)
    print('FAIL' if f else 'PASS',B,stats,f)
    assert f is None
