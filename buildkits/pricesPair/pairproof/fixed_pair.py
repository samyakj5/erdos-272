"""Direct finite proof of anchored charges. Python >=3.10, no dependencies.
For B in {2,3,4} a set S has price min(2, |S|-max(B,L)), where L is the
length of its longest progression containing the fixed pair. For any
family with pairwise progression intersections, this bounds the excess
over |union|-B by a small monotone table. All masks are exact integers.
"""
import sys,json
from pathlib import Path
from itertools import combinations
if not __debug__:raise RuntimeError("Enable assertions")
from math import gcd
from collections import Counter
from bisect import bisect_right
def sets(n,g):
 d={1}
 for i in range(1,g):
    if g%i:continue
    d|={a|sum(1<<j for j in range(0,g,i)) for a in d}
 for u in sorted(d):
    steps=[i for i in range(1,g+1) if g%i==0 and (u >> (i%g))&1]
    if len(steps)<2:continue
    exterior={0}
    for i in reversed(steps):
        side=[0]
        for x in range(i,n-g,i):side.append(side[-1]|(1<<(x-1)))
        exterior={a|b for a in exterior for b in side}
    yield u|(1<<g),steps,sorted(exterior)
from functools import cache
def generate(n,g,params):
    # param = unused positions B and maximal row price t, positive.
    top=n-1-g
    def jump(d):
        return sum(1<<(i-1) for i in range(d,top+1,d))
    stride={d:jump(d) for d in range(1,g+1) if g%d==0}
    @cache
    def side(d,x):
        missing=stride[d]&~x
        if not missing:return top//d
        return (missing&-missing).bit_length()//d-1
    def reverse(x):
        return sum(1<<(n-1-k) for k in range(1,x.bit_length()+1) if (x>>(k-1))&1)
    out={p:[]for p in params}
    for M,steps,lst in sets(n,g):
        N=M.bit_count()
        length=[x.bit_length() for x in lst]
        table={x:tuple(side(d,x) for d in steps) for x in lst}
        reverse0={x:reverse(x)for x in lst}
        def fee(a,b):
            return max(l+r+1+g//d for d,l,r in zip(steps,table[a],table[b]))
        for i,a in enumerate(lst):
            for b in lst[i:bisect_right(length,top-length[i])]:
                m=N+a.bit_count()+b.bit_count()
                f=fee(a,b)
                if f==m:continue
                candidates=[(B,t,min(t,m-max(f,B)))for B,t in params if m>B]
                if not candidates:continue
                if a:
                    h=fee(a^(1<<(a.bit_length()-1)),b)
                    candidates=[(B,t,c) for B,t,c in candidates if m-1-max(h,B)<c]
                    if not candidates:continue
                if b:
                    h=fee(a,b^(1<<(b.bit_length()-1)))
                    candidates=[(B,t,c) for B,t,c in candidates if m-1-max(h,B)<c]
                    if not candidates:continue
                base=(M<<(n-1))|reverse0[a]|(b<<(n+g))
                for d in steps:
                    if d==1:continue
                    aa=a&stride[d];bb=b&stride[d]
                    w=g//d+1+aa.bit_count()+bb.bit_count()
                    if w==m:continue
                    
                    # maximum AP through the two anchors uses a step divisible by d
                    ff=max(1+g//u+side(u,a)+side(u,b)for u in steps if u%d==0)
                    candidates=[(B,t,c)for B,t,c in candidates if w-max(ff,B)<c]
                    if not candidates:break
                for B,t,c in candidates:
                    out[B,t].append((base,c))
                    if a!=b:out[B,t].append(((M<<(n-1))|reverse0[b]|(a<<(n+g)),c))
    return out
def ap(x):
    x//=x&-x
    if x==1:return True
    return (x-1)&~(x*((x-1)&(1-x)))==0
def ref_ap(x):
    points=[i for i in range(x.bit_length()) if x>>i&1]
    return len(set(b-a for a,b in zip(points,points[1:])))<=1
def bits(m):
    while m:
        j=(m&-m).bit_length()-1
        yield j
        m^=1<<j
def prune(n,g,lst):
    # A surviving row in any minimal obstruction must have every mark shared.
    incident=[0]*(2*n)
    for i,(x,p)in enumerate(lst):
        for j in bits(x):incident[j]|=1<<i
    active=(1<<len(lst))-1
    while True:
        before=active
        for i in bits(active):
            x,c=lst[i]
            uncovered=x
            neighbours=active^(1<<i)
            while uncovered:
                j=min(bits(uncovered),key=lambda j: (incident[j]&neighbours).bit_count())
                k=incident[j]&neighbours
                # Every row sharing j must also contain the shortest AP containing both anchors and j.
                h=gcd(g,abs(j-(n-1)))
                for u in range(min(j,n-1),max(j,n-1+g)+1,h):k&=incident[u]
                for b in bits(k):
                    y=lst[b][0]
                    v=x|y
                    if v.bit_length()-(v&-v).bit_length()<n and ap(x&y):
                        uncovered&=~y;break
                    neighbours^=1<<b
                else:break
            if uncovered:active^=1<<i
        if before==active:return [lst[i]for i in bits(active)]
def check(n,g,B,t,rows):
    if not rows:return 0,{}
    ranks=sorted(rows,key=lambda z:(z[0].bit_count(),-z[1],z[0]))
    m=len(ranks)
    assert len({x for x,c in ranks})==m
    near=[0]*m
    high=0
    for i,(x,f) in enumerate(ranks):
        assert 1<=f<=t and f+B<=x.bit_count() and not ap(x)
        high|=int(f==2)<<i
        for j in range(i):
            y=ranks[j][0]
            u=x|y
            if u.bit_length()-(u&-u).bit_length()<n and ap(x&y):
                near[i]|=1<<j
                near[j]|=1<<i
    calls=0
    pos={}
    def visit(mask,support,surplus):
        nonlocal calls
        calls+=1
        if surplus>0:
            pos[support]=max(pos.get(support,0),surplus)
        if not mask:return
        # Upper bound on every prefix from a partition into independent classes.
        total=0;order=[];prefix=mask
        while mask:
            choose=mask;charge=2 if mask&high else 1
            total+=charge
            while choose:
                cand=choose&high or choose
                b=cand&-cand;i=b.bit_length()-1
                mask^=b
                choose=(choose^b)&~near[i]
                order.append((b,i,total))
        for b,i,upper in reversed(order):
            if surplus+upper<=0:break
            prefix^=b
            x,f=ranks[i]
            u=support|x
            cost=surplus+f-(x&~support).bit_count()
            if cost+upper-f>0:
                visit(prefix&near[i],u,cost)
    # branch on the largest member first
    for i in range(m-1,-1,-1):
        x,c=ranks[i]
        visit(near[i]&((1<<i)-1),x,B+c-x.bit_count())
    keep={}
    for x,v in sorted(pos.items(),key=lambda z:z[0].bit_count()):
        if not any(y&~x==0 and k>=v for y,k in keep.items()):keep[x]=v
    return calls,keep

def pair_fee(n,x,y):
    a,b=sorted((x,n-1-y))
    g=y-x
    if g==6:return int(a>=3 and b>=6 or b>=12)+int(a>=3 and b>=12)+int(a>=12)
    if g==10:return int(a>=20)
    if g==12:return int(a>=6 and b>=12 or b>=24)+int(a>=6 and b>=24)
    if g==18:return int(a>=9 and b>=18)
    return 0
def expected(g,B):
    if g not in (6,12):return set()
    if B==3:
        terms=[((-6,0,2,3,4,6,12),1),((-12,-6,0,2,3,4,6,9),1),((-12,-6,0,2,3,4,6,9,12),2)]
    else:terms=[((-12,-6,0,2,3,4,6,9,12),1)]
    return {(tuple(sorted(g//6*(6-i if r else i)for i in v)),c)for v,c in terms for r in range(2)}
def stars(n,R,width):
    # R is the complete list of monotone implications. The location x
    # is the centre of the star, and earlier partners are excluded.
    largest=0
    for x in range(n):
        by={}
        for g,entries in R.items():
            for y in (x-g,x+g):
                p=min(x,y)
                good=[(sum(1<<(p+t)for t in term),v) for term,v in entries
                      if p+min(term)>=0 and p+max(term)<n]
                if good:by[y]=good
        @cache
        def order(rem,earlier):
            if not rem:return 0
            return min(max((v for h,v in by[y]if not h&earlier),default=0)
                       +order(rem[:j]+rem[j+1:],earlier|1<<y)for j,y in enumerate(rem))
        for w in range(1,min(width,len(by))+1):
            largest=max(largest,max(order(z,0)for z in combinations(by,w)))
    return largest
def main():
    for x in range(1,1<<16):assert ap(x)==ref_ap(x)
    n=53
    D={B:{} for B in (2,3,4)}
    totals={B:Counter()for B in D}
    for g in range(1,n):
        A=generate(n,g,[(B,2)for B in D])
        for B in D:
            raw=A[B,2]
            v=prune(n,g,raw)
            calls,out=check(n,g,B,2,v)
            reduced={(tuple(j+1-n for j in bits(mask)),z) for mask,z in out.items()}
            if B<4:assert reduced==expected(g,B),(B,g,reduced)
            if reduced:D[B][g]=sorted(reduced)
            totals[B].update(dict(minimal=len(raw),surviving=len(v),visits=calls,patterns=len(out)))
            if raw:print('GAP',g,B,len(raw),len(v),calls,len(out),flush=True)
    assert set(D[4])=={6,10,12,18}
    assert totals[4]['patterns']==27
    translations=0
    for g,L in D[4].items():
        for v,w in L:
            for m in range(1,n+1):
                for x in range(-min(v),m-max(v)):
                    assert pair_fee(m,x,x+g)>=w,(v,w,m,x)
                    translations+=int(m>=35)
    assert translations==6283
    for B,T in D.items():
        print('SUMMARY',B,dict(totals[B]),'possible gaps',sorted(T))
        charges=[stars(m,T,6)for m in range(1,n+1)]
        print('STAR',B,[(j+1,c)for j,c in enumerate(charges)if j==0 or c!=charges[j-1]])
        assert all(c<={2:5,3:(0 if m<=18 else 1 if m<=24 else 2 if m<=36 else 3 if m<=48 else 4 if m==49 else 7),4:7}[B] for m,c in enumerate(charges,1))
    print("PATTERNS",json.dumps(D,sort_keys=True))
    print("PASS two-unit pair charges, 53 positions and all substrings")
if __name__=='__main__':main()

