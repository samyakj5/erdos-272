"""Independent checks for the n=22..23 weighted clique calculation.

The triple compatibility condition here is encoded by a symmetric forbidden
triple hypergraph, as opposed to dynamically identifying split pairs. The
second part computes hull coverage by direct AP-subset unions. Small-grid
cell overlap tests use explicit sets of triples.
"""
from itertools import combinations,product
from collections import Counter
from functools import cache

if not __debug__: raise RuntimeError("enable assertions")

def mask(points): return sum(1<<x for x in points)

@cache
def ap(n):
    return {mask(range(i,i+size*d,d))
            for size in range(1,n+1)
            for d in range(1,n)
            for i in range(n-(size-1)*d)}
def fours(n):
    return {X: w-5 for X,w in
            ((mask(g),8-uncovered(g))for g in combinations(range(n),4))
            if w>5}
def uncovered(g):
    # Within a block a spanning progression is determined by starting
    # point, step, and end. Accumulate all triples in such progressions.
    T=set(combinations(g,3))
    S=set(g)
    for x,y in combinations(g,2):
        m=[x,y]
        while m[-1]+y-x in S:m.append(m[-1]+y-x)
        T.difference_update(combinations(m,3))
    return len(T)
def inspect22():
    weights=fours(22)
    rows=sorted(weights,key=lambda X:(-weights[X],sum(1 for Y in weights if X&Y in ap(22)),-X))
    assert len(rows)==170
    size=len(rows)
    single=[1<<i for i in range(size)]
    neighbor=[mask(j for j,B in enumerate(rows) if i!=j and A&B in ap(22))
              for i,A in enumerate(rows)]
    bans=[[0 for _ in rows]for _ in rows]
    count=0
    for i,j,k in combinations(range(size),3):
        A,B,C=rows[i],rows[j],rows[k]
        if (A&B&C).bit_count()!=1:continue
        if all(D.bit_count()!=2 for D in (A&B,B&C,C&A)):continue
        count+=1
        bans[i][j]|=single[k]
        bans[j][k]|=single[i]
        bans[k][i]|=single[j]
    for i,j in combinations(range(size),2):
        bans[i][j]=bans[j][i]=bans[i][j]|bans[j][i]
    weight=[weights[X] for X in rows]
    calls=0;best=-1;arg=None
    def search(possible,chosen,w):
        nonlocal calls,best,arg
        calls+=1
        if w>best:best=w;arg=chosen
        # Repeatedly form a maximal independent set. Record maximum
        # vertex weight anywhere in this color, including later entries.
        pending=possible;bound=w;colors=[]
        while pending:
            available=pending
            color=0;extra=0
            while available:
                v=available&-available;i=v.bit_length()-1
                extra=max(extra,weight[i]);color|=v
                available&=~(neighbor[i]|v)
            pending^=color;bound+=extra;colors.append((bound,color))
        for bound,color in reversed(colors):
            if bound<=best:return
            while color:
                i=color.bit_length()-1
                color^=single[i];possible^=single[i]
                p=possible&neighbor[i]
                for j in chosen:p&=~bans[i][j]
                search(p,chosen+(i,),w+weight[i])
    search((1<<size)-1,(),0)
    assert best==28
    answer=tuple(rows[i]for i in arg)
    assert sum(weights[X] for X in answer)==28
    assert all(A&B in ap(22) for A,B in combinations(answer,2))
    assert all((Z&A&B).bit_count()!=1 for A,B in combinations(answer,2)
               if (A&B).bit_count()==2 for Z in answer)
    print('PASS hypergraph',size,count,best,calls,answer)
def blocks():
    results=Counter(uncovered((0,)+g)for g in combinations(range(1,24),6))
    assert results.pop(0)==3
    assert sum(results.values())==100944 and min(results)==11
    print('PASS crooked sevens',sum(results.values()),min(results))
def explicit(n):
    A=ap(n)
    totals=0
    @cache
    def cell(x,y,d):
        assert (y-x)%d==0
        items={mask((x,b,y))for b in range(x+d,y,d) if mask((x,b,y)) not in A}
        H=(y-x)//d+1
        assert len(items)==H-2-H%2
        return items
    for t in range(30):
        used=set();deduct=0;allowed=0
        for x,y in combinations(range(n),2):
            ordinary=cell(x,y,1)
            a=cell(x,y,2)if x%2==y%2==t%2 else set()
            b=cell(x,y,3)if x%3==y%3==t%3 else set()
            c=cell(x,y,6)if x%6==y%6==t%6 else set()
            assert a&b==c and (a|b)<=ordinary
            d=cell(x,y,5)if x%5==y%5==t%5 else set()
            if not d:continue
            assert d<=ordinary and len(d)==2
            room={(x+i,y-j)for i,j in product(range(5),repeat=2)}
            assert used.isdisjoint(room)
            value=sum(len(cell(i,j,1))for i,j in room)
            assert value>=100*len(d)
            assert value=={15:238,20:362}[y-x]
            used.update(room);totals+=1
    print('PASS overlap',n,totals)
if __name__=='__main__':
    inspect22();blocks();explicit(22);explicit(23)
