"""Optimize the relative weights of internal triples and external charges."""
from highwater import *
old_raw=bay.rowprice
def mixedtip(B,G,U,dbg=False):
    val=old_raw(B,G,U,dbg)
    Q=tip(B,G)
    E=bay.budgets(B,G)[1]
    F=doubles(B.N)if B.K==7 else 0
    a=(3*Q+4*E+12*U+4*F)//24
    b=(Q+2*E+4*U+F)//10
    c=(3*Q+7*E+14*U+(7*F+1)//2)//33
    if dbg:print('mixedtip',Q,E,U,F,a,b,c,val)
    return min(val,a,b,c)
bay.rowprice=mixedtip
