"""An alternative certificate for one zero-based pivot at 43<=n<=53 and h>=7.
All members of size <7 must share c, and all of size <6 share c,d.
Run beside phasefee.py and close.py, with central42.py and its inputs available.
"""
from pathlib import Path
import sys, argparse
from math import comb
from hashlib import sha256
from collections import Counter
from functools import lru_cache

here=Path(__file__).resolve().parent
R=here.parents[1]
sys.path[:0]=[str(here),str(R/'swarm/boards/284')]
from phasefee import Grid,simultaneous
from close import refine
import central42 as C

def forms(n,p,c,t,path):
    # Rank shapes of size 6 without a five-point progression and all shapes at size >=7.
    raw=path.read_bytes()
    assert sha256(raw).hexdigest()=='e4da6b29e6cd5939e08608e75b1c5b5c5398bcee9c12170d6dc08bb8663c7717'
    out={}
    def put(m,k,v,d=99,x=0,w=0):
        Y=[i for i in range(n)if m>>i&1]
        assert 6<=k==len(Y)<=9 and 0<v<21
        if k==6 and not m>>c&1:return
        charge=4*(21-v)
        if m>>c&1:charge-=t*sum(c in row for row in C.unspanned(Y))
        if charge>0:out[m]=(-charge,d,x%d,x,w,m)
    for line in raw.splitlines():
        m,k,v,one,g,split=map(int,line.split())
        assert 6<=k<=9 and 0<v<21
        if m.bit_length()>n or (k==6 and one):continue
        Y=[i for i in range(n)if m>>i&1]
        assert m&1 and k==len(Y)and v==len(list(C.unspanned(Y)))
        if k==6 and 4*(21-v)<=t*max(0,v-10):continue
        d,x,w=99,0,0
        if k==7 and one:
            for x in Y:
                core=[i for i in Y if i!=x]
                d=core[1]-core[0]
                if all(b-a==d for a,b in zip(core,core[1:])):
                    w=core[0]
                    break
            else:raise AssertionError(Y)
        for a in range(max(0,p+1-m.bit_length()),min(p+1,n+1-m.bit_length())):
            if k==6 and not (m<<a)>>c&1:continue
            put(m<<a,k,v,d,x+a,w+a)
    for d in range(1,1+(n-1)//4):
        for a in range(n-4*d):
            core=sum(1<<(a+j*d)for j in range(5))
            for x in (range(n) if core>>c&1 else (c,)):
                if core>>x&1 or min(a,x)>p or max(a+4*d,x)<p:continue
                m=core|(1<<x)
                if C.ap(m) or m in out:continue
                v=len(list(C.unspanned(i for i in range(n)if m>>i&1)))
                assert 1<=v<=10
                put(m,6,v,d,x,a)
    return sorted(out.values())

class Ranking(C.Ranking):
    def initial(self,c,S):
        if not S:return self.full
        U=0
        for x in S:U|=self.at[x]
        return U

def unconditional(c,d,p):
    count=sum(min(Y)<=p<=max(Y)for j in range(2,6)for Y in C.supports(c,d,j))
    assert 0<=count<=20
    return (80-C.T)*(C.N+7)+(4+C.T)*count

def solve(n,p,c,B,grids,depth,t):
    mx,cells=C.limits(c)
    D=comb(n-1,2)-c//2-(n-1-c)//2-min(c,n-1-c)
    budget=4*(21*(comb(n,2)+(n+3)//4+1)-C.P.net(n)-C.P.overlaps(n))-t*D
    weights=[-row[0]for row in B.M]
    eligible=sum(1<<i for i,w in enumerate(weights)if w)
    assert eligible==B.initial(c,None)
    steps=0
    least=10**9

    @lru_cache(5000)
    def color(U):
        total=0
        while U:
            choices=U
            best=0
            while choices:
                bit=choices&-choices
                i=bit.bit_length()-1
                if weights[i]>best:best=weights[i]
                U^=bit
                choices&=B.G[i]
            total+=best
        return total

    def cuts_basic():
        return [(cells[l][r],mask) for (l,r),mask in B.obstruct.items()]
    phases=[]
    def cuts_strong():
        cap=simultaneous(C.P,grids(),n,p,c,phases,t)
        assert len(phases)==6
        assert cap[0]==mx
        grouped={}
        for i,u in enumerate(cap[1:]):
            if u<mx:grouped[u]=grouped.get(u,0)|(1<<i)
        return list(grouped.items()),cap[1:]

    def establish(U,room,upper,cuts,cap,left):
        # T<=upper. If the proof stalls we can branch on an exceptional row.
        nonlocal steps,least
        U&=eligible
        if room<=0:return False
        j=0
        while True:
            steps+=1
            low=room-color(U)
            if low>upper:
                least=min(least,low-upper)
                return True
            old=U
            while j<len(cuts) and cuts[j][0]<low:
                U&=~cuts[j][1]
                j+=1
            if U==old:break
        if left<=0 or not U:return False
        bit=U&-U
        i=bit.bit_length()-1
        return (establish(U&~(B.G[i]|bit),room-weights[i],min(upper,cap[i]),cuts,cap,left-1)
                and establish(U^bit,room,upper,cuts,cap,left-1))

    def jobs():
        yield 'all',-1,B.full,756
        for d in range(n):
            if d==c:continue
            pair,S3,S4,r2,r3=C.reserves(c,d)
            r2+=9*(11-t)
            r3+=9*(11-t)
            for tag,S,price in [('pair',pair,unconditional(c,d,p)),('three',S3,r2),('four',S4,r3)]:
                yield tag,d,B.initial(c,S),price

    basic=sorted(cuts_basic())
    unresolved=[]
    count=0
    for tag,d,U,reserve in jobs():
        count+=1
        if not establish(U,budget-reserve,mx,basic,None,0):
            unresolved.append((tag,d,U,reserve))
    assert count==1+3*(n-1)
    pre=len(unresolved)
    if unresolved:
        strong,cap=cuts_strong()
        cuts=sorted(strong+basic)
        for tag,d,U,reserve in unresolved:
            if not establish(U,budget-reserve,mx,cuts,cap,depth):
                print('refine',n,p,c,tag,d,reserve,budget,mx,flush=True)
                margin=refine(B,U&eligible,budget-reserve,weights,color,phases,cap,mx)
                if margin>0:
                    least=min(least,margin)
                    continue
                print('OPEN',n,p,c,tag,d,reserve,budget,mx,flush=True)
                return False
    print('root',n,p,c,'cases',count,'strengthened',pre,'steps',steps,'least',least,flush=True)
    return True

def main():
    if not __debug__:raise RuntimeError('Use assertions')
    options=argparse.ArgumentParser()
    options.add_argument('n',type=int,choices=range(43,54))
    options.add_argument('pivot',type=int)
    options.add_argument('t',type=int,choices=range(4,12))
    options.add_argument('--depth',type=int,default=2)
    options.add_argument('--roots',nargs='+',type=int)
    options.add_argument('--shapes',type=Path,default=R/'independent-shapes.txt')
    args=options.parse_args()
    n,p=args.n,args.pivot
    assert 0<=p<(n+1)//2 and 0<=args.depth<=10
    C.N=n
    C.pivot=p
    C.T=t=args.t
    assert (C.Q,C.H)==(21,7)
    choices=range(n) if args.roots is None else args.roots
    assert all(0<=c<n for c in choices)
    for c in choices:
        M=forms(n,p,c,t,args.shapes)
        B=Ranking(M)
        @lru_cache(1)
        def grids():
            masks=[m[-1]for m in M]
            return {(d,j):Grid(n,p,d,j,masks)for d in range(1,1+(n-1)//5)for j in range(d)}
        print('shapes',n,p,c,t,len(M),flush=True)
        if not solve(n,p,c,B,grids,args.depth,t):
            raise SystemExit(2)
        grids.cache_clear()
    last=9 if n==53 else 8
    if args.roots is None:
        print('PASS tariff',n,7,last,p,6,'roots',n,'cases',n*(1+3*(n-1)),'t',t)
    else:
        print('PARTIAL tariff',n,7,last,p,6,choices,'t',t)

if __name__=='__main__':main()
