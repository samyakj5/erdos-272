"""Primitive ordinary-grid loss, conditioned on the number of actual ordinary intervals."""
from oriented119 import *
from pathlib import Path
_here=Path(__file__).resolve().parent
tables=dict(table)
for _row in (_here/'tail119.tab').read_text().splitlines():
    _u,_w,*_fees=map(int,_row.split())
    assert len(_fees)==2+max(0,min(_w,75)-10)
    tables.setdefault(_u,{})[_w]=_fees
profileA={}
stages=[0,1,4,8,12,16,24]
for _row in (_here/'stage119.tab').read_text().splitlines():
    _idx,_w,*_fees=map(int,_row.split())
    assert len(_fees)==m(_w)+1
    profileA[_w,stages[_idx]]=_fees
assert len(profileA)==117*7
@cache
def reserve(n,p):
    R=[0 if p==0 else -10**9]
    for w in range(3,n+1):
        fee=profileA[w,p]
        R=[max(u,v)for u,v in zip(R,fee)] + fee[len(R):]
    return R
@cache
def forced(w,g,u):
    if g>w:return 0
    if g==1:return tables[u][w][1]
    return max(forced(w-1,g,u),max(u*(w-j+1)*(j-g+1)-100*both(w-j,j) for j in range(g,w+1)))
@cache
def tail(n,h,u):
    N=n-1;t=N//(h-1)
    active=[0,0]+[tables[u][N//d][h-9] if N//d>=h else 0 for d in range(2,t+1)]
    duty=[0]+[u*medium.f(h,1+N//d)for d in range(1,t+1)]
    AA=BB=-10**9
    blockers=[(z,J)for z,J in lists(n,t) if z+sum(duty[d]for d in J)>0]
    for c,(sumA,sumB,row) in enumerate(profile(n,u)):
        a=sumA-row[1][0];b=sumB-row[1][1]
        diffA=[0,0];diffB=[0,0]
        for d in range(2,t+1):
            aa,bb=row[d]
            act=bb
            if (N-c)//d>=h:act=max(bb,min(active[d],bb+u*medium.f(h,(N-c)//d)))
            b+=act-bb
            diffA.append(duty[d]-aa)
            diffB.append(duty[d]-act)
        A=a;B=b
        for z,J in blockers:
            assert 1 not in J
            A=max(A,a+z+sum(diffA[d]for d in J))
            B=max(B,b+z+sum(diffB[d]for d in J))
        AA=max(AA,A)
        if N-c>=h:BB=max(BB,B)
    return max(AA,BB)
@cache
def stagecost(n,h,u,p):
    N=n-1;t=N//(h-1)
    if not p:return tail(n,h,u)
    E=0;diff=[0,0]
    for d in range(2,N//2+1):
        w=N//d
        g=max(1,(p+d-1)//d)
        a,b=tables[u][w][:2]
        v=forced(w,g,u)
        if w>=h:v=max(v,min(tables[u][w][h-9],v+u*medium.f(h,w)))
        if not p:v=max(v,a)
        E+=v
        if d<=t:diff.append(u*medium.f(h,w+1)-v)
    return E+max(z+sum(diff[d]for d in J)for z,J in lists(n,t))
@cache
def cases(n,h,p):
    N=n-1;X=comb(N-h,2)
    return [(u,(u-100)*X-stagecost(n,h,u,p)) for u in tables]
@cache
def stronger(n,h,d,D,mode):
    N=n-1
    low=m(n)-D;high=m(n)-d
    def option(p):
        F=reserve(n,p)[low]
        return max(((x-(u-100)*high-100*F+u-1)//u,u)for u,x in cases(n,h,p))
    vals=[option(p)for p in (stages[:1] if mode==0 else stages[1:])]
    return n+N//4-1+min(x for x,u in vals),min(u for x,u in vals)
