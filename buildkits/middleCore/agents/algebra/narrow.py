"""Additional ambient estimates. Run narrow.py --side N M kmin kmax 15 350000."""
from coupling import *
from newprice import price_new,QNEW
def narrow(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if level==0:return clusters(B,G,limit,level,refined,dbg,early)
    a=(10**12,0,'skip')
    k=B.lower()
    if k in QNEW and B.K>=11:
        q=price_new(B,G,k,Geometry(B,G,2).near(1),B.branch==2)
        if q<G.D:a=((q+B.budget4())//4+1,0,'rate')
        if early is not None and a[0]<=early:return a
    old=min(a,clusters(B,G,limit,level,refined,dbg,early))
    if early is not None and old[0]<=early:return old
    if B.K>=7:
        e,f=engage(B,G,dbg)
        old=min(old,(*max(e,f),'weigh'))
    return old
verifier.estimate=narrow
if __name__=='__main__':
    trial(*[int(x) for x in sys.argv[1:] if x.isdigit()])
