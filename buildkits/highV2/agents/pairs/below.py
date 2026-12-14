"""Standalone test of the first threshold below 300."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from strong import *
from tworoot import prices,extra as oldextra,triple,one_test
import medium
@cache
def block_s(lo,H):
    N=lo+3
    t=N//(H-1)
    assert t<=21
    fees=[0]+[120*medium.f(H,1+N//d) for d in range(1,t+1)]
    cap=0
    for B in medium.families(t):
        D=sum(comb(max(0,lo//v-1),2) for v in B)
        D-=sum(comb(N//(v*w),2) for v,w in combinations(B,2))
        T=sum((N//(v*z))*(N//(w*z)) for v,w,z in combinations(B,3))
        fee=sum(fees[d] for d in range(1,t+1) if any(d%v==0 for v in B))
        cap=max(cap,100*(T-D)+fee)
    return cap
def lower(n,h):
    N=n-1
    u=120
    add=block_s(n//5*5,h)
    a,b=medium.basecost(n)
    for d in range(1,N//h+1):
        w=N//d
        b+=max(0,min(u*medium.f(h,w),medium.mixed[w]-medium.forced[w]))
    cost=add+max(a,b)
    return n+N//4-1+((u-100)*comb(N-h,2)-cost)//u



def improved(n,h):
    N=n-1
    S=bnd(n,2)-2
    J=goal(n)-M(n)-comb(N,2)+comb(N-h,2)
    L=max(n-1,lower(n,h))
    q0=min(triple(2)[h][2],comb(h-1,2)-(h-1)//2)
    for alternate in (True,False):
        if alternate:
            q=q0
        else:
            q=Q[h] if h in Q else prices(h)[0]
        if q<S:continue
        D=m(n)
        while D>=0:
            A=m(n)-D
            E=medium.surcharge(n,h,A,q) if alternate else (extra if h in Q else oldextra)(n,h,D,q)
            B=budget(n,D)+E
            if medium.uncovered(n,A)+E<q*(L+1):return True
            new=min(B//q,(B-(q-S)*(L+1))//S)-J-1
            if new>=D:break
            D=new
        if D<0:return True
    return False
if __name__=='__main__':
    for a,b,t,end in [(150,159,32,40),(160,169,30,40),(170,179,26,40),(180,199,25,34),
                      (200,209,23,31),(210,219,22,31),(220,226,21,31),
                      (227,247,20,31),(248,299,19,29)]:
        for n in range(a,b+1):
            for h in range(t,end+1):
                assert improved(n,h),(n,h)
        print(a,b,t,end,'passed',flush=True)

