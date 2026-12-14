from joint290 import *

@lru_cache(5000)
def qprices(lam,t):
    return tuple(b*(lam*b-lam*(lam-1)//2 if b>=lam else b*(b+1)//2) for b in range(1,t+1))

def gate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    X=Geometry(B,G,level)
    k=B.lower();M=B.M
    best=(B.cost(1),1,'fixed')
    w=[]
    for t in range(1,min((k-2)//3+1,limit)+1):
        if t>1:w.append(X.near(t-1))
        cap=star(M,t,B.U)
        high=star(M,t,B.V)
        exterior=G.hi*cap+(high-cap if G.hi else 0)
        graph=G.hz*star(M,t,1)
        if dbg:print('t',t,'w',w,'exterior',exterior,'graph',graph)
        for lam in range(1,t+1):
            p=qprices(lam,t)
            m=(lam*exterior+graph+sum((p[i+1]-p[i])*v for i,v in enumerate(w)))//p[-1]
            best=min(best,(m,t,'gate'+str(lam)))
            if dbg:print('lam',lam,m)
        if early is not None and best[0]<=early:return best
    return best

def gate_estimate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    val=joint(B,G,limit,level,refined,dbg,early)
    if (early is not None and val[0]<=early):return val
    return min(val,gate(B,G,limit,level,refined,dbg,early))

verifier.estimate=gate_estimate

def failures():
    for n,k,h,v,d,o,z,e,a in [
       (290,11,12,13,9772,13,183,410,0),(290,12,12,12,13744,20,172,454,0),
       (292,11,12,13,8768,12,145,324,2),(292,12,12,12,12632,16,533,338,5)]:
        yield Joint(n,n+1,k,k,h,v,False,1),Geo(d,o,o,z,z,e,e,a,a)
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for B,G in failures():
            print(B,(B.budget4()+G.minimum(B.N))//4,gate(B,G,dbg=True),flush=True)
