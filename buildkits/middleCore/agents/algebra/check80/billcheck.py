"""Small integer lower bounds used below 120 by stitch and plum."""
from math import comb
from audit17 import singles
from audit_prices import shifted,A,phi
from gridpaper import audit
if not __debug__:raise RuntimeError
def tail(k,L):
    return sum(phi[j]*A(k,j)for j in range(L,k))
def check():
    assert all(2*shifted(L)>=42 for L in range(10,120))
    assert shifted(10)>=27
    for h,v in enumerate((2,4,6,11,14,19),3):
        assert min(singles(h),comb(h,2)-h//2)>=v,(h,v)
    assert singles(11)>=34
    for k,L,v in ((5,3,4),(6,4,6),(7,3,21),(8,3,32)):
        assert tail(k,L)>=v,(k,L,tail(k,L))
    for L,f,q,v in ((4,3,21,14),(5,2,21,14),(5,3,32,22),(6,2,32,22),(7,2,42,30),(8,2,42,42),(9,2,42,42)):
        found=min((z for z,_ in audit(L,f,q)),default=q)
        assert found>=v,(L,f,q,found)
        print('Minimum',L,f,found)
    print('Verified small price bounds')
if __name__=='__main__':check()
