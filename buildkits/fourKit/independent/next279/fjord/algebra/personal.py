"""Local prices for a point and for a pair. See personal.md."""
from slices import *
from math import comb
@cache
def weights(k,t,A,B=1):
    # w(X,a) is the least number outside a progression through a,
    # truncated at t. w(X,{a,b}) dominates w(X,a) and w(X,b).
    vals=[]
    # f>=floor(k/2) all incidences have weight at least floor(k/2) or t.
    top=k//2
    for f in range(1,top+1):
        b=min(f,t)
        mu=min(t,max(f,min((k-f)//2,k-2*f-1))) if f<top else b
        value=10**9
        for x in range(k+1):
            if b*A*x>=value:break
            for p in range(max(f-x,0),f+1):
                # f-p labels exterior. For f=top actual f might exceed it,
                # so we only use the elementary broken edge count.
                e=b*x+(mu-b)*(f-p)
                q=max(0,(f-x)*(k-1-f))
                g=p*max(0,k-x-2*p-1) if f<top else 0
                v=A*e+B*(b*max(q,g)+(mu-b)*g)
                value=min(value,v)
        vals.append(value)
    for i in range(len(vals)-2,-1,-1):
        vals[i]=min(vals[i+1],vals[i])
    return tuple(vals)

@cache
def ledger(k,t):
    # dual multipliers for exterior and broken costs
    res=[]
    for w in sorted({1,2,k//3,k//2,k-3,k-4,k-5,k-2,k-1-t,k-t,2*k//3,k}):
        if w<1:continue
        price=weights(k,t,w,1)
        for j in range(min((k-2)//3+1,len(price))):
            den=price[j]
            if den==0:continue
            deficits=[price[i+1]-price[i] for i in range(j)]
            while deficits and deficits[-1]==0:deficits.pop()
            res.append((den,w,tuple(deficits)))
    return res

def localbill(b,G,early=None,dbg=False):
    M=b.M;k=b.K;L=b.lower()
    U=Geometry(b,G,2)
    best=(10**10,0,'skip')
    w={}
    for t in sorted(set((max(1,(L+1)//3),max(2,(L-1)//2),min(L-2,3),min(L-2,2)))):
        cap=star(M,t,k)
        E=G.hi*cap+(star(M,t,b.V)-cap if G.hi else 0)
        Q=total_anchors(b,G,t)
        for den,a,df in ledger(L,t):
            num=E*a+Q
            if num>=den*best[0]:continue
            for i,j in enumerate(df,1):
                if not j:continue
                if i not in w:w[i]=U.near(i)
                num+=j*w[i]
            if num//den<best[0]:
                best=(num//den,t,'personal')
                if dbg:print('localcharge',t,a,weights(L,t,a),df,den,E,Q,best)
            if early is not None and best[0]<=early:return best
    return best

def pointwise(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if level==0:return slices(B,G,limit,level,refined,dbg,early)
    a=localbill(B,G,early=early,dbg=dbg)
    if early is not None and a[0]<=early:return a
    return min(a,slices(B,G,limit,level,refined,dbg,early))
verifier.estimate=pointwise
if __name__=='__main__':
    trial(*[int(x) for x in sys.argv[1:] if x.isdigit()])
