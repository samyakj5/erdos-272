"""Independent structural count and ledger receipt check, orders 25 to 30.

For a positive-deficit six-set, v<14 forces a four-term progression.
Indeed, without one only three-term progression triples are spanned.
There are at most 0+1+2+2+1+0=6 of those by their middle ranks.
Thus v>=C(6,3)-6=14. Each longer positive-deficit set has a prefix
of length six that is regular or has v<14. Extend surviving prefixes.
The case n=30 contains all translated shapes needed throughout.

No C++ imports and no dependence on other readers. The grid and clique
algorithm is NOT rerun here. The independent root-pricing calculation
for (30,13,13) is separate.
"""
from pathlib import Path
from itertools import combinations
from collections import Counter
from math import comb

OUT=Path(__file__).resolve().parents[1]/'expected'
BOARDS=range(25,31)
ALL=tuple(range(30))
if not __debug__:
    raise RuntimeError('Assertions required')

def line(a,d,m):
    return tuple(range(a,a+m*d,d))

def regularities():
    # Record all triples contained in each progression.
    # The smallest segment on an admissible grid is the least progression.
    hull={}
    for d in range(1,15):
        for a in ALL:
            for z in range(a+2*d,30,d):
                seg=tuple(range(a,z+1,d))
                for b in seg[1:-1]:
                    hull[a,b,z]=frozenset(seg)
    assert len(hull)==comb(30,3)
    return hull

HULL=regularities()
def count_row(Y):
    Y_set=frozenset(Y)
    private=[T for T in combinations(Y,3) if not HULL[T].issubset(Y_set)]
    return len(private),Counter(i for T in private for i in T)

def shapes():
    X=set()
    for d in range(1,10):
        for a in range(30-3*d):
            L=line(a,d,4)
            spare=set(ALL).difference(L)
            if a:
                X.update(tuple(sorted((0,q)+L)) for q in spare if q)
            else:
                X.update(tuple(sorted(M+L)) for M in combinations(spare,2))
    for m in (5,6,7,8):
        extend=set()
        cnt=0
        regular=0
        good=0
        for Y in (X if m>=6 else ((0,)+T for T in combinations(ALL[1:],4))):
            cnt+=1
            v,rx=count_row(Y)
            if v>=14:
                continue
            if v==0:
                regular+=1
            else:
                assert m<8
                good+=1
                yield Y,v,rx
            if 6<=m<8:
                extend.update(Y+(i,) for i in ALL[Y[-1]+1:])
        assert regular==29//(m-1)
        print('length',m,'normalized tested',cnt,'regular',regular,'crooked v<14',good)
        if m>=6: X=extend

def candidate_counts():
    forms={n:Counter() for n in BOARDS}
    vertices={n:[[0]*31 for c in range(15)] for n in BOARDS}
    # Costs depend on c only through its offset from the least term.
    # Use differences for all pivots, and count each translate first
    # at the smallest board among 25..30 on which it fits.
    minima={n:[14]*9 for n in BOARDS}
    for Y,v,rx in shapes():
        m=len(Y)
        for n in BOARDS:
            if Y[-1]<n: minima[n][m]=min(minima[n][m],v)
        for shift in range(30-Y[-1]):
            r=Y[-1]+shift
            n=max(r+1,25)
            forms[n][m]+=1
            roots=(tuple(i+shift for i in Y) if m==5 else range(15))
            for c in roots:
                if c>=15 or 3*v+4*rx[c-shift]>=42: continue
                row=vertices[n][c]
                row[shift]+=1
                row[r+1]-=1
    for n in range(26,31):
        forms[n].update(forms[n-1])
        for c in range(15):
            for k in range(31): vertices[n][c][k]+=vertices[n-1][c][k]
    for n in BOARDS:
        for col in vertices[n]:
            for i in range(1,len(col)): col[i]+=col[i-1]
            assert col[-1]==0
    return forms,vertices,minima

def reserve(n,c):
    # Directly form every short set with at most one mark. A single-mark
    # deficit above 21 matters only over its own interval of pivots.
    # All intervals contain c, so their union at any given threshold
    # of the deficit is another interval.
    best=[(0,None)]*n
    for d in range(n):
        if d==c: continue
        a,b=sorted((c,d))
        unmarked={2*a-b,2*b-a}
        if (a+b)%2==0: unmarked.add((a+b)//2)
        unmarked.intersection_update(range(n))
        marks=set(range(n)).difference({c,d},unmarked)
        starts=[0]*(n+1)
        def add(l,r,amt):
            starts[l]+=amt
            starts[r+1]-=amt
        def item(*extra):
            Y=tuple(sorted((a,b)+extra))
            v,rx=count_row(Y)
            return 42-3*v-4*rx[c],Y[0],Y[-1]
        for k in (0,1,2):
            for tup in combinations(unmarked,k):
                score,l,r=item(*tup)
                add(l,r,score)
        for x in marks:
            F=sorted([item(x)]+[item(x,j) for j in unmarked],reverse=True)
            lo=hi=c
            for i,(score,l,r) in enumerate(F):
                if score<=21: break
                lo=min(lo,l)
                hi=max(hi,r)
                after=max(21,F[i+1][0]) if i+1<len(F) else 21
                add(lo,hi,score-after)
        score=21*len(marks)
        for p in range(n):
            score+=starts[p]
            if score>best[p][0]: best[p]=(score,d)
    return best

def main():
    forms,vertices,minima=candidate_counts()
    count=0
    levels=Counter()
    for n in BOARDS:
        cases=set()
        higher=0
        nonap=[T for T in combinations(range(n),3) if len(HULL[T])>3]
        reserve_lists=[reserve(n,c) for c in range((n+1)//2)]
        U=[sum(3+4*(c in T) for T in nonap) for c in range((n+1)//2)]
        lines=iter((OUT/f'{n}.txt').read_text(encoding='ascii').splitlines())
        for m in range(5,9):
            minval=minima[n][m]
            assert next(lines)==f'FORMS {n} {m} {comb(n-1,m-1)} {minval} {forms[n][m]}'
        for c in reversed(range((n+1)//2)):
            for rank in range(n):
                tag,*t=next(lines).split()
                assert tag=='TEST'
                nn,cc,p,wt,lev,num,cap,s,d,goal,upper,slack=map(int,t)
                assert (n,c,4)==(nn,cc,wt) and p in range(n) and (c,p) not in cases
                assert p==(n-1)//2+((rank+1)//2 if rank%2 else -(rank//2))
                assert lev==1+int((n,c,p)==(30,13,13))
                assert (s,d)==reserve_lists[c][p]
                assert num==vertices[n][c][p] and num<=12000
                assert cap==42*(comb(n,2)+(n+3)//4+1)-U[c]
                assert goal==cap-s-1 and goal==upper and slack==0
                if lev==2:
                    assert (U[c],num,cap,s,d,goal)==(13066,3113,5582,1177,9,4404)
                    print('special',(n,c,p),'U',U[c],'V',num,'cap',cap,'S',s,'d',d,'goal',goal)
                higher=max(higher,num)
                cases.add((c,p))
                levels[lev]+=1
            row=next(lines).split()
            assert row==['ROW',str(n),str(c),str(len(cases)),'0']
        assert next(lines)==f'PASS {n} {len(cases)} 0'
        assert not list(lines)
        assert len(cases)==n*((n+1)//2)
        assert higher==(1885,2081,2321,2572,2919,3182)[n-25]
        count+=len(cases)
        print(n,'translated v<14',[forms[n][m] for m in (5,6,7)],'max vertices',higher,'records',len(cases))
    print('level counts',dict(levels),'total',count)
    assert count==2318 and levels==Counter({1:2317,2:1})

if __name__=='__main__':
    main()
