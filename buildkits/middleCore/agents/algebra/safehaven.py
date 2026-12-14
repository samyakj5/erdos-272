"""Use location-aware t=3 prices throughout. Take a one-sided difference first."""
from inlet import *
import marina,jetty,boathouse,mooring
basebudgets=budgets
@cache
def hinged(B,G):
    Q,T=basebudgets(B,G)
    if G.hi<=B.N//2:
        T=min(T,outertotal(B.N,B.K,B.H,3,G.hi))
    return Q,T
for mod in (bay,marina,jetty,boathouse,mooring):mod.budgets=hinged
@cache
def extreme(n,K,m):
    if m<2:return 0
    values=trellis.direct(n,2,K,10)
    one=list(map(max,zip(*(towline.direction(n,2,K,10,x) for x in range(n)))))
    return max(0,min(values[q]+q*(K-4)-one[q]for q in (m-1,m)))
prevgroup=sallow.grouping
@cache
def groupedge(n,k,h,t):
    old=prevgroup(n,k,h,t)
    if h!=k or k!=8 or t!=2:return old
    C=lambda q:q*(n-2)-comb(q,2)+trellis.direct(n,2,k,10)[q]
    terms=[]
    for j in (4,5):
        a=k-j
        end=a*C(a)-a*a*(a+2*j-1)//2-extreme(n,k,a)
        terms.extend(b*C(8)-8*comb(b,2)+(j-b)*C(8-b)-(8-b)*(comb(j,2)-comb(b,2))+end for b in range(1,j))
    for j in range(1,5):
        a=6-j
        terms.append(j*C(8)-8*comb(j,2)+a*C(a)-a*a*(a+2*j-1)//2+4*C(2)-52)
    return min(old,max(terms))
sallow.grouping=groupedge
acacia.part3=groupedge
