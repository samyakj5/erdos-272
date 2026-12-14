"""A short witness, prices on six-member exceptions, and exterior positions."""
from redtide import *
@cache
def raw_alt(n,h,i,o,t):
    if not i:return 10**10
    less=5 if i==3 else 6
    known=min(less-int(t),5 if i>=2 else 6)
    # Absent ordinary intervals allow all positions of a shortest row to be exterior.
    def p(x,j):return localprice(n,7,x,3,j)
    partial=[p(x,less) for x in range(o)]
    disc=[max(0,p(x,7)-p(x,less)) for x in range(o)]
    extra=[max(0,p(x,h)-p(x,7)) for x in range(o)]
    best=0
    for x in range(o//2+1):
        v=sum(partial[:x])+sum(partial[:o-x])
        v+=sum(sorted(disc[:x]+disc[:o-x],reverse=True)[:known])
        v+=max(extra[:o-x],default=0)
        best=max(best,v)
    return best
def newraw(B,G,U,i,prior):
    if not i:return prior
    Q=tip(B,G)
    E=raw_alt(B.N,B.H,i,G.hi,G.hi<B.N)
    F=doubles(B.N)
    a=(3*Q+4*E+12*U+4*F)//24
    b=(Q+2*E+4*U+F)//10
    c=(3*Q+7*E+14*U+(7*F+1)//2)//33
    return min(prior,a,b,c,(Q+E+3*U+F)//6)
@cache
def smallmods(n,h):
    r=7-int(h>7)
    rate=trellis.direct(n,2,7,10)
    C=lambda q:q*(n-2)-comb(q,2)+rate[q]
    def pair(u,v,j):
        a=u-j;b=v-j
        return C(h)+(j-1)*C(r)-r*comb(j,2)+min(a*C(b)-b*(a*j+comb(a,2)),b*C(a)-a*(b*j+comb(b,2)))
    four=max(pair(4,7,j)for j in range(1,4))
    five=max(pair(5,5,j)for j in range(2,5))
    # At most one shorter member of length 5, all others have length six.
    ex=1+max(sum(max(0,min(6-g//d,(n-1)//d-4))for d in range(2,g+1)if g%d==0)for g in range(1,n))
    many=max(pair(5,7,j)for j in range(1,5))
    return max(four,five),many,ex
@cache
def adjusted(B,g):
    few,many,ex=smallmods(B.N,B.H)
    return max(few,many-max(0,gain(B)-g-ex))
