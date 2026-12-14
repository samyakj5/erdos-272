"""Disjoint labels even on adjacent repeated cores. Count a third exterior incidence."""
from jettyline import *
import sallow
@cache
def together(n,k,h):
    assert k==8
    prev=sallow.paired(n,k,h)
    b=1 if h>k else n//6
    D=(n-6)//2
    return min(prev,premass(n,k,h)+max(7*b,D-1+6*(b-1)))
# Sallow's independent case with the partial witness alternatives at sizes four and five.
acacia.small=lambda n:together(n,8,8)
@cache
def doubles(n):
    return fabric2.price(n,fabric2.pack({Y:2 for Y in duplicates()}))
def third(B,G,U,dbg=False):
    old=quayside(B,G,U,dbg)
    n=B.N;o=G.hi
    E=budgets(B,G)[1]
    Q=tip(B,G);F=doubles(n) if B.K==7 else 0
    bound=(E+Q+3*U+F)//6
    if dbg:print('third',E,Q,U,F,bound)
    return min(bound,old)
bay.rowprice=third
