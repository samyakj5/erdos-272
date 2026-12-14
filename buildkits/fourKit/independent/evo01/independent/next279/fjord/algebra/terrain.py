from joint290 import *
from random import Random
def probe(n,k,H=None,V=None,M=None,mode=1,trials=200,seed=123,fn=None):
    if H is None:H=k
    if V is None:V=H
    if M is None:M=n
    if fn is None:fn=verifier.estimate
    B=Joint(n,M,k,k,H,V,False,mode)
    r=Random(seed)
    S=[]
    for i in range(trials):
        d=0.02+0.23*r.random()
        o,z,a=r.random(),r.random(),r.random()**2
        if i>50:
            _,_,(d,o,z,a),_,_=r.choice(S[:2+int(r.random()*5)])
            sigma=r.choice([.03,.07,.12,.2])
            d=min(.251,max(0,d+sigma*(r.random()-.5)/3))
            o,z,a=(min(1,max(0,u+sigma*(r.random()-.5))) for u in (o,z,a))
        G=makegeo(n,d,o,z,a)
        if G is None:continue
        G=G.tighten(n,M)
        if G is None:continue
        u,_,name=fn(B,G)
        q=(G.minimum(n)+B.budget4())//4
        S.append((u-q,name,(d,o,z,a),u,G))
        S.sort(key=lambda x:-x[0])
    return B,S[0]
if __name__=='__main__':
    ns=[int(x) for x in sys.argv if x.isdigit()]
    for n in ns:
        for k in range(7,15):
            print(*probe(n,k),flush=True)
