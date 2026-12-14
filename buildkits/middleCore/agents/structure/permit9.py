"""A common surcharge for integer labels on one grid."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from corridor import sixty
from functools import cache
from math import comb
sixty.QT[9]=48
@cache
def charged(limited):
    _,B=sixty.tablet(9)
    p=B+[0]*1300
    shape={}
    def add(S,v):
        if v<=0:return
        for T in (S,{-x for x in S}):
            A=tuple(sorted(x-min(T) for x in T))
            shape[A]=max(v,shape.get(A,0))
    for L in range(7,158):
        base=set(range(1,L+1))
        if L>7 and sixty.S.shifted(L)<=(35 if limited and L>8 else 28):
            for a in range(1,L-1):
                add(base|{-a},(35 if limited and L>8 else 28)-comb(L,2)+sixty.loss(L,-a,0)-p[a])
        if 2*sixty.S.shifted(L)>=48:continue
        for a in range(1,L-1):
            for b in range(a,2*L+1):
                for z in (-b,L+1+b):
                    if z!=-a:add(base|{-a,z},48-L*L+sum(sixty.loss(L,-a,z))-p[a]-p[b])
    return shape
@cache
def ap(U):
    if not U:return False
    if len(U)<3:return True
    a=min(U);d=(max(U)-a)//(len(U)-1)
    return d>0 and len(range(a,max(U)+1,d))==len(U) and set(range(a,max(U)+1,d))==U
def graph(limited,cap=200):
    V=[];W=[]
    for S,k in charged(limited).items():
        if S[-1]>=cap:continue
        for i in range(S[-1]+1):
            V.append(frozenset(x-i for x in S));W.append(k)
    E=[sum(1<<j for j,v in enumerate(V)if i!=j and ap(v&u))for i,u in enumerate(V)]
    return V,E,W
def price(limited=False,lim=200,dbg=False):
    V,E,W=graph(limited,lim)
    n=len(E);best=0;steps=0
    order=sorted(range(n),key=lambda i:(W[i],E[i].bit_count()),reverse=True)
    V=[V[i]for i in order];W=[W[i]for i in order]
    E=[sum(1<<j for j,b in enumerate(order) if E[i]&(1<<b))for i in order]
    def color(U):
        cost=0;ans=[]
        while U:
            mask=U;col=0
            while mask:
                bit=mask&-mask;i=bit.bit_length()-1
                U^=bit;mask=(mask^bit)&~E[i]
                col=max(col,W[i])
                ans.append((i,cost+col))
            cost+=col
        return ans
    bound=max([c for i,c in color((1<<n)-1)],default=0)
    packs=[W[i]+max([c for j,c in color(E[i])],default=0)for i,v in enumerate(V) if min(v)==0]
    return min(bound,max(packs,default=0))
if __name__=='__main__':
    for flag in (False,True):
        for width in [200,16,12,10]:
            print(flag,width,price(flag,width),flush=True)
    assert all(price(flag,w)<=c for flag in (False,True) for w,c in [(8,0),(10,12),(12,56),(16,113),(200,138)])
    print('Surcharge checks passed')
