"""Residue competitions for at most two labels per row."""
from slotted import *
from sharp import central_length,ecap
from itertools import combinations_with_replacement as cwr
from slim import slim
@cache
def plans(d):
    t=min(d,6)
    def compact(z):
        s=0
        for i,h in enumerate(z):
            s+=h
            if s<i*(i+1):return False
        return True
    # Only the classes with score < 6 need inclusion; give the remaining ones score 6.
    choices=[z for i in range(t+1) for z in cwr(range(6),i) if compact(z)]
    choices.sort(key=lambda z:tuple(z)+(6,)*(t-len(z)))
    actions=[]
    for z in choices:
        z=z+(6,)*(t-len(z))
        if any(all(a<=b for a,b in zip(v,z))for v in actions):continue
        actions.append(z)
    return [(tuple((i,z.count(i)) for i in set(z))) for z in actions]

@lru_cache(350000)
def dual(M,k,d,e,extrasingle=10**8):
    L=k-2;B=(M-1)//d+1
    if e<=0 or B<L:return (0,0)
    v0=(B-1)//(L-1)
    v=min((B-3)//(L-3),(B-1+4*int(d%2==0 or d%3==0))//(L-1))
    w=min(B,e,e//d+2)
    W=w*v
    P=min(W,min(v,2)*w+2*(v-1))
    S0=min(e*v,2*e+2*w*(v0-1)+4*(v-1))
    singles=min(extrasingle,slim(M,k,1,d,e)) if B>=k-1 else 0
    m0=min(2*e+w*(v0-2)+2*(v-1) if v0>=2 else 2*e+2*(v-1), (S0+singles)//2)
    bound=[m0,W+2*v,max(W,P+4*v),max(P+2*v,6*v),max(P,4*v),10*v//3,3*v]
    for i in range(5,0,-1):bound[i]=max(bound[i],bound[i+1])
    for i in range(1,len(bound)):bound[i]=min(bound[i],m0)
    def close(x):
        return max(sum(x[j]*a for j,a in p)for p in plans(d))+max(0,d-6)*x[6]
    counts=close(bound)
    weighted=close([min(S0,2*b) for b in bound])
    return min(counts,(singles+weighted)//2),weighted

def duel(X,show=False):
    B=X.B;M=B.M;G=X.G;k=B.lower()
    o=G.hi;z=G.hz
    c0=u0=0
    for d in range(1,1+(M-1)//(k-3)):
        e0=min(ecap(B.N,M,2,k,d,G.D),active((k-7)*d+2,o,z,M))
        m1=opp(B.N,M,G,k,d) if (k-2)*d<M else 0
        m,u=dual(M,k,d,e0,m1)
        old=X.step(2,d)
        if show:print(d,e0,old,m,u)
        c0+=min(m,old)
        u0+=min(u,2*old)
    return min(c0,(u0+stronger(X,1))//2)

if __name__=='__main__':
 print('plans',len(plans(6)))
 for line in open('sample160.log'):
    p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
    if B.lower()<8:continue
    X=Geometry(B,G,2)
    print(B.K,B.H,B.branch,'W1',stronger(X,1),'W2',matching(X,2),duel(X,('--dbg' in sys.argv and B.K==11 and B.H==11 and B.branch==1)))

