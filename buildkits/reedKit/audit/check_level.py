"""Diagnostic stand-alone clique check for the exceptional (30,13,13) only."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from special import AP, ALL, mask, main, target
from time import process_time
from collections import Counter

def graph(V):
    # Incidence columns. Split neighbourhoods by the exact intersection.
    by_point=[0]*len(ALL)
    for i,(_,Y) in enumerate(V):
        for pt in Y:
            by_point[pt]|=1<<i
    edges=[]
    for i,(_,Y) in enumerate(V):
        matched=[(0,(1<<len(V))-1)]
        for pt in Y:
            col=by_point[pt]
            matched=[(row|bit,bits&term) for row,bits in matched for bit,term in
                     ((1<<pt,col),(0,~col)) if bits&term]
        edges.append(sum(bits for row,bits in matched if row in AP))
        assert not edges[-1]>>i&1
    return edges

def diagnostics():
    V,hits,U,G,order,dp=main()
    edges=graph(V)
    print('edges',sum(x.bit_count() for x in edges)//2)
    cost=[x for x,_ in V]
    def price(pool):
        # A clique meets each greedily extracted independent set at most once.
        score=0
        while pool:
            color=pool
            score+=cost[(color&-color).bit_length()-1]
            while color:
                x=color&-color
                pool^=x
                color^=x
                color&=~edges[x.bit_length()-1]
        return score
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--first',type=int,default=0,help='inclusive rank of outer vertex')
    parser.add_argument('--stop',type=int,default=len(V),help='exclusive rank of outer vertex')
    parser.add_argument('--refine',action='store_true',help='test all pair and triple branches in range')
    parser.add_argument('--stride',type=int,default=1,help='subsample ranks for diagnostics')
    args=parser.parse_args()
    assert args.stride>=1
    assert 0<=args.first<args.stop<=len(V)
    print('range',args.first,args.stop,'stride',args.stride,'refining',args.refine)
    assert max(G)<=target and max(a+b for a,b in zip(G,cost))<=target
    stats=Counter()
    def ids(A):
        while A:
            bit=A&-A
            yield bit.bit_length()-1
            A-=bit
    def minimum(x,y):
        return sum(min(a,b) for a,b in zip(U[x],U[y]))//16
    def pair(x,y):
        return sum(dp(g,a&b) for g,(a,b) in enumerate(zip(hits[x],hits[y]),1))//16
    def refine(i,A,e):
        m={j:minimum(i,j) for j in ids(A)}
        while e+G[i]>target:
            cut=sum(1<<j for j in ids(A) if e+m[j]<=target)
            if not cut: break
            A-=cut
            smaller=cost[i]+price(A)
            if smaller>=e: break
            e=smaller
        if e+G[i]<=target:
            stats['pair_elimination']+=1
            return
        stats['pair_cases']+=1
        if args.stride>1: print('needs pair cases',r,i,A.bit_count(),e+G[i])
        earlier=0
        for j in sorted(ids(A),key=lambda j:-m[j]):
            B=earlier&edges[j]
            earlier|=1<<j
            w=cost[i]+cost[j]
            mass=w+price(B)
            if mass+m[j]<=target: continue
            stats['exact_pair_grid']+=1
            g=pair(i,j)
            assert g<=m[j]
            if mass+g<=target: continue
            stats['level_two_pairs']+=1
            if args.stride>1: print('needs level two',r,i,j,B.bit_count(),mass+g)
            assert w+g<=target
            # B's inherited order is decreasing m by construction of A.
            previous=0
            for k in sorted(ids(B),key=lambda k:-m[k]):
                C=previous&edges[k]
                previous|=1<<k
                weight=w+cost[k]+price(C)
                if weight+g<=target: continue
                stats['triple_grid']+=1
                ceiling=min(g,pair(j,k),pair(i,k))
                assert weight+ceiling<=target,(i,j,k,weight,ceiling)
    before=0
    high=0
    for r,i in enumerate(order[:args.stop]):
        earlier=before&edges[i]
        before|=1<<i
        if r<args.first or (r-args.first)%args.stride: continue
        stats['outer']+=1
        e=cost[i]+price(earlier)
        upper=e+G[i]
        high=max(high,upper)
        if upper>target:
            stats['needs_pair_bound']+=1
            if args.refine: refine(i,earlier,e)
    print('largest singleton+color upper',high,'statistics',dict(stats))
    if args.refine:
        print('tested branches passed in range',args.first,args.stop,'stride',args.stride)
    print('elapsed',round(process_time(),3))

if __name__=='__main__':
    diagnostics()
