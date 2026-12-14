"""Independent diagnostic of the root of the sole level-two branch.

Zero-based coordinates board 30 and c=p=13. This code computes the
regular allocation, restricted grid scores, and candidate order directly.
It never invokes the original verifier.
"""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from review import ALL, HULL, shapes
from collections import Counter
from functools import lru_cache

n=30
c=p=13
RANGE=range(1,8)
target=4404
def mask(Y):
    return sum(1<<i for i in Y)
AP={mask(tuple(range(a,b+1,d))) for d in range(1,30) for a in ALL for b in range(a,n,d)}
def point_order():
    keys={}
    for a in ALL:
        for d in range(1,10):
            for m in [5,6]:
                progression=tuple(range(a,a+d*(m-1),d))
                if progression[-1]>=n: continue
                for q in ALL:
                    if q in progression or q in (a-d,progression[-1]+d): continue
                    Y=tuple(sorted(progression+(q,)))
                    keys[Y]=max(keys.get(Y,()),(d,a,q))
    def by_key(v):
        fee,Y=v
        if Y in keys:
            d,a,q=keys[Y]
            key=(d,q%d,q,a)
        else:
            key=(31,0,0,0)
        return -fee,key,Y
    V=[]
    for row,v,rx in shapes():
        for s in range(n-row[-1]):
            if not s<=p<=s+row[-1]: continue
            if len(row)==5 and c-s not in row: continue
            fee=42-3*v-4*rx[c-s]
            if fee>0: V.append((fee,tuple(i+s for i in row)))
    return sorted(V,key=by_key)

CELLS={g:[] for g in RANGE}
INTERVAL={}
for g in RANGE:
    for r in range(g):
        pts=tuple(range(r,n,g))
        rows=[]
        for i,x in enumerate(pts):
            row=[]
            for j in range(i+1,len(pts)):
                z=pts[j]
                Y=pts[i:j+1]
                ok=len(Y)>=5 and x<=p<=z and (len(Y)>5 or c in Y)
                row.append((x,z,mask(Y) if ok else 0))
            rows.append(tuple(row))
        CELLS[g].append(tuple(rows))

def closure(g,prices):
    # Forward row recurrence storing a best path among prefixes.
    # Ties favour the smallest starting y_0 then largest successors.
    winner=None
    for r,rows in enumerate(CELLS[g]):
        size=len(rows)
        prev=[(0,())]*size
        for i,row in enumerate(rows):
            nxt=[None]*size
            best=prev[0] if i==0 else prev[i-1]
            total=0
            for y in range(i,size):
                best=max(prev[y],best)
                if y>i:
                    x,z,ok=row[y-i-1]
                    total+=672*bool(ok)-prices[x,z]
                nxt[y]=(best[0]+total,best[1]+(y if i else -y,))
            prev=nxt
        val,path=prev[-1]
        if winner is None or val>winner[0]:
            ends={r+g*i:r+g*abs(y) for i,y in enumerate(path)}
            winner=(val,ends)
    return winner

def allocation():
    parts={}
    for T,H in HULL.items():
        if len(H)==3: continue
        x,y,z=T
        grids=[g for g in RANGE if x%g==y%g==z%g and len(ALL[x%g::g])>=5]
        share=dict.fromkeys(grids,0)
        part=16*(3+4*(c in T))
        if len(grids)==1: share[1]=part
        else: share[1]=share[grids[1]]=part//2
        parts[T]=share
    assert len(parts)==3850
    values=[]
    best=None
    for r in range(20):
        P={g:Counter() for g in RANGE}
        for (a,b,z),dist in parts.items():
            for g,w in dist.items():
                assert w>=0
                P[g][a,z]+=w
        assert sum(sum(Q.values()) for Q in P.values())==16*13066
        opt={g:closure(g,P[g]) for g in RANGE}
        score=sum(val for val,_ in opt.values())
        values.append(score)
        if best is None or score<best[0]:
            best=score,P,tuple(opt[g][0] for g in RANGE)
        for (a,b,z),dist in parts.items():
            used=[g for g in dist if opt[g][1].get(a,-1)>=z]
            if not used: continue
            total=0
            for g in dist:
                if g not in used:
                    total+=min(16,dist[g])
                    dist[g]=max(0,dist[g]-16)
            for i,g in enumerate(used):
                dist[g]+=total//len(used)+(i<total%len(used))
            assert sum(dist.values())==16*(3+4*(c in (a,b,z)))
    print('unrestricted grid evaluations, sixteenths',values)
    print('best one-based round',values.index(best[0])+1,'bound',best[0]//16,'steps',best[2])
    return best

def prepare(P):
    # Precompute the base cost and assign one bit to each candidate regular
    # member. A conditioning requirement is a conjunction of bit masks.
    program={}
    elig={}
    for g in RANGE:
        plan=[]
        members=[]
        for rows in CELLS[g]:
            grid=[]
            for row in rows:
                cells=[]
                for x,z,regular in row:
                    bit=0
                    if regular:
                        bit=1<<len(members)
                        members.append(regular)
                    cells.append((P[g][x,z],bit))
                grid.append(cells)
            plan.append(grid)
        program[g]=plan
        elig[g]=members
    @lru_cache(maxsize=None)
    def restricted(g,eligible):
        val=0
        for grid in program[g]:
            size=len(grid)
            # prev[y] stores max over all earlier path endings <= y.
            prev=[0]*size
            for i,row in enumerate(grid):
                nxt=[0]*size
                best=prev[i]
                nxt[i]=best
                running=0
                y=i
                for cost,bit in row:
                    y+=1
                    running-=cost
                    if eligible&bit: running+=672
                    v=running+prev[y]
                    if v>best: best=v
                    nxt[y]=best
                prev=nxt
            val=max(val,prev[-1])
        return val
    def allowed(X):
        return tuple(sum(1<<j for j,I in enumerate(elig[g]) if X&I in AP) for g in RANGE)
    return allowed,restricted

def main():
    cost,P,unrestricted=allocation()
    allow,dp=prepare(P)
    assert tuple(dp(g,-1) for g in RANGE)==unrestricted
    V=point_order()
    assert len(V)==3113
    print('candidate count',len(V),'by size',dict(Counter(len(Y) for _,Y in V)))
    print('fee counts',sorted(Counter(w for w,Y in V).items()))
    hits=[allow(mask(Y)) for w,Y in V]
    scores=[tuple(dp(g,x) for g,x in zip(RANGE,row)) for row in hits]
    assert all(0<=a<=b for row in scores for a,b in zip(row,unrestricted))
    single=[sum(row)//16 for row in scores]
    rank=sorted(range(len(V)),key=lambda i:-single[i])
    print('singleton ceilings',min(single),max(single),'largest plus vertex',max(t+w for t,(w,Y) in zip(single,V)))
    for i in rank[:3]:
        print('early singleton',i,V[i],scores[i])
    return V,hits,scores,single,rank,dp

if __name__=='__main__':
    main()
