"""Read Penthouse receipts, independently evaluate original and replacement reserves."""
import re
from pathlib import Path
from itertools import combinations, product
from math import gcd, comb
if not __debug__:raise RuntimeError("Enable assertions")

base=Path(__file__).resolve().parent
def missing(X):
    for a,b,c in combinations(sorted(X),3):
        step=gcd(b-a,c-b)
        if not set(range(a,c+1,step))<=X:
            yield a,b,c

def old(n,q):
    P={0,2,4,6}
    ext={-6,-4,-2,1,3,5,8,10,12}
    costs=[]
    for A in [ext, {x for x in ext if x%2==0},ext-{-2}]:
        for c in P:
            charged=[]
            for x in A:
                bad=list(missing(P|{x}))
                price=4*(q-len(bad))-(q-10)*sum(c in z for z in bad)
                charged.append(max(0,price-(q+6)))
            costs.append(sorted(charged,reverse=True))
    m=(n-1)//10
    j=max(sum(mask) for mask in product(range(2),repeat=m)
          if not any(mask[i-1] and mask[2*i-1] for i in range(1,1+m//2)))
    dp=[[0]*n for _ in range(j+1)]
    for s in range(j+1):
        for u in range(4,n):
            choices=[dp[s][u-1]]
            for r in range(1,u-2):
                for rich in range(min(s,1)+1):
                    prices=costs[:4] if rich else costs[4:]
                    cost=(q+6)*r+max(sum(p[:r]) for p in prices)
                    choices.append(cost+dp[s-rich][u-r-3])
            dp[s][u]=max(choices)
    return dp[j][n-1]

def receipt(path):
    table={}
    for line in path.read_text().splitlines():
        a=re.fullmatch(r'PASS (\d+) (\d+) \((\d+), (\d+)\) [0-9.]+',line)
        if a:
            n,h,b,r=map(int,a.groups())
            assert b>0 and (h,n) not in table
            table[h,n]=b,r
    return table

def extra_pair():
    pair={0,12}
    # Positions in each short X for which all triples {c,d,z} are spanned in X.
    labels={i*(12//j) for j in range(1,5) for i in range(j-4,5)}-pair
    subsets=[]
    for size in range(4):
        for Y in combinations(labels,size):
            X=set(Y)|pair
            if not any(pair<=set(z) for z in missing(X)):
                subsets.append(frozenset(Y))
    assert [sum(len(Y)==i for Y in subsets)for i in range(4)]==[1,3,8,18]
    L={Y for Y in subsets if {-12,6}<=Y}
    R={Y for Y in subsets if {6,24}<=Y}
    for A in (L,R):
        assert len(A)==5 and all(any(missing((Y&Z)|pair)) for Y,Z in combinations(A,2))
    others=set(subsets)-L-R
    assert len(others)==21
    def matching(sets):
        assign={}
        def augment(Y,seen):
            for x in Y-seen:
                seen.add(x)
                if x not in assign or augment(assign[x],seen):
                    assign[x]=Y
                    return True
            return False
        return sum(augment(Y,set())for Y in sets)
    for minimum,cap in enumerate((9,8,5,0)):
        for left in L|{frozenset()}:
            for right in R|{frozenset()}:
                chosen={Y for Y in others|{left,right} if len(Y)>=minimum}
                if len(chosen&L)>1 or len(chosen&R)>1: continue
                assert len(chosen)-matching(chosen)<=cap
    print('Bounds for short members when minimum is at least 2,3,4,5 are n+7,n+6,n+3,n-2')

def main():
    extra_pair()
    data=receipt(base/'results/mid56prepB/penthouse5.log')
    assert data==receipt(base/'portico/penthouse5.log')
    placements=[]
    for X in [(0,1,2,4),(0,2,3,4)]:
        bad=list(missing(set(X)))
        assert len(bad)==2
        placements.extend(sum(c in T for T in bad) for c,d in combinations(X,2))
    assert sorted(placements)==[1]*6+[2]*6
    for h,n,expected in [(7,37,115),(8,48,23),(9,59,751)]:
        q=comb(h-1,2)
        m=data[h,n][0]+old(n,q)
        assert m-((2*q+8)*(n+3)+16*(2*q-8)+6*(q-6)+24)==expected
    assert data[7,38][0]+old(38,15)-(34*36+26*10)==29
    for h,lo,hi,left,right,boundary in [(7,34,36,3068,2373,490),(8,43,47,4110,4026,339),(9,53,58,6875,6290,857)]:
        q=comb(h-1,2)
        margin=[]
        for n in range(lo,hi+2):
            b,r=data[h,n]
            R=old(n,q)
            m=b+R
            A=(3*q+6)*(n+7)+20*(q-6)
            B=(3*q-6)*(n-2)+10*(q+6)
            assert r==0
            print('h,n,b,R,room,all,max5,margins',h,n,b,R,m,A,B,m-A,m-B)
            if n<=hi:
                margin.append((m,A))
                assert m>A
            else:
                assert m-B==boundary
        assert min(u for u,v in margin)==left and max(v for u,v in margin)==right
if __name__=='__main__': main()
