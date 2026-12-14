from sumac import *
import topiary,quill,stitch,tapestry,maplebook
@cache
def data96():return maplebook.charges96()
@cache
def listed(n,a,q,o,z,mode):
    C=topiary.data8() if mode==42 else data96()
    b=tapestry.BOOK[8]if mode==42 else BOOK96
    return topiary.bill(n,a,q,o,z,C,b,2)
def profile8(X,mode):
    n=X.B.N;a=min(X.A,X.T);q=X.mid;G=X.G;o=G.hi;z=G.hz
    before=tapestry.fee(n,8)if mode==42 else extra96(n)
    for args in ((40,14,14,360),(37,15,16,390),(34,16,18,440),(30,16,21,480),(27,17,26,500)):
        A,Q,O,Z=args
        if a>=A and q<=Q and o<=O and z<=Z:
            return min(before,listed(n,A,Q,O,Z,mode))
    return before
priorprice=stitch.price
def priced8(B,G,goal,level=2,limit=8,dbg=False):
    if B.K!=8 or B.H!=8 or B.branch!=1:return priorprice(B,G,goal,level,limit,dbg)
    X=Geometry(B,G,level)
    v=profile8(X,42)
    saved=stitch.fee
    stitch.fee=lambda n,L:v if L==8 else saved(n,L)
    try:return priorprice(B,G,goal,level,limit,dbg)
    finally:stitch.fee=saved
def bound8(B,G,dbg=False):
    original=maplecap(B,G,dbg)
    if B.K!=8 or B.H!=8 or B.branch!=1:return original
    X=Geometry(B,G,2)
    v=profile8(X,96)
    n=B.N
    if v>=extra96(n):return original
    U=nr.inner_near(X,1)
    I=missing(n-G.lo,G.hz)
    if 2*G.hz>(n-G.lo-1)*(n-G.lo-2):I=comb(n-G.lo,3)
    E=G.hi*quill.cold(n,8)
    return min(original,(4*I+11*E+41*U+v)//96)
stitch.price=priced8
quill.cap=bound8
