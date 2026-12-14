"""Rows with two or more labels and a broken interior at the ordinary pivot."""
from trio import *

@lru_cache(300000)
def farbound(q,A,T,H,z,e,dbg=False):
    # H upper side width, A<=T lower bounds
    if q<5 or A<2 or A*T*(q-4)<=2*z*(q-3):return INF
    for l in range(3,q-2):
        g=(H-2)//(q-l-1)
        if g>=A+1 or (A-g+1)*(T-1)*(l-2)<=z*(l-1):return INF
    z1=z*(q-3)//(q-4)
    Q=A-1
    while Q>0 and Q*Q>e and (A-Q)*(T*Q-e)<=z1*Q:Q-=1
    if Q<=0 or Q*Q<=e:return INF
    s=e//Q
    m=2*Q-ceilroot(4*(Q*Q-e))
    D=z1//(A-s)
    if D>Q:return INF
    if dbg:print('far',q,A,T,H,z,e,Q,s,m,D)
    return m*comb(D,2)
def crevice(B,G,level=2,dbg=False):
    L=B.lower();k=B.K;M=B.M
    if L<5 or not level:return INF,0,'farstrip'
    X=Geometry(B,G,level);A=X.A;T=X.T;H=(M-G.lo+1+G.ha)//2
    w=X.near(1)
    def term(r):
        c=farbound(L-r,min(A,T),max(A,T),H,G.hz,G.he,dbg)
        if c>=INF:return INF
        o=G.hi
        t=2 if not r else min(4,max(2,min((L-2)//2,L-5)))
        e=(o*star(M,t,k)+star(M,t,B.V)-star(M,t,k)) if o else 0
        return w+c+e//t
    return min((term(r),r,'farstrip') for r in range(min(2,L-4)))
if __name__=='__main__':
    from activeboxes import boxes
    for B,G in boxes('turn/k*.log'):
        Q=(B.budget4()+G.minimum(B.N))//4
        cost=crevice(B,G,dbg='--debug' in sys.argv)
        print(B.N,B.K,B.H,B.branch,int(B.pair),G.hi,G.hz,G.he,Q,'diff',min(cost[0]-Q,99999),cost[1])
