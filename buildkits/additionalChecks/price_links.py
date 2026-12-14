"""Independent supplementary check of the price at (m,L)=(12,7).
The optional argument is a saved complete stdout of the upper150 tables phase.
The text comparison is additional to requiring a successful replay exit.
"""
import sys
from ast import literal_eval
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb, gcd, lcm
from pathlib import Path
if not __debug__:
    raise RuntimeError("Keep assertions enabled")

def private(points):
    return sum(not all(t in points for t in range(a,c,gcd(b-a,c-b)))
               for a,b,c in combinations(sorted(points),3))

def short_counts():
    # The doubled coordinate convention of price150.
    P=set(range(2,19,2))
    for Y,expected in [((-6,-2,22),78),((-2,22,26),78),
                       ((-10,-6,-2),84),((22,26,30),84)]:
        X=P|set(Y)
        assert len(X)==12 and private(X)==expected
    # The size-eleven gain by limiting the number of five-term progressions.
    def A(j):
        return sum(range(11-j,0,-j))
    base=sum(A(j)*sum(gcd(i,j)==1 for i in range(1,j)) for j in range(5,11))
    assert base==90 and A(4)==10 and A(2)//3==8 and base+2*(A(4)-8)==94
    # Gap-one price for a length-eight single-label core.
    assert comb(8,2)-private(set(range(1,9))|{-1})==9

def check_121():
    # Every active coordinate has denominator dividing D. An inactive point in
    # a triple with an active point and a core point needs an extra factor E.
    L,f=7,5
    D=lcm(*range(1,L))
    E=lcm(*range(1,f+1))
    unit=D*E
    C=frozenset(i*unit for i in range(1,L+1))

    def extensions(a,b,limit):
        # Place endpoints a,b at each increasing pair of ranks. All shorter
        # progressions can be prolonged in this enumeration.
        if a>b:a,b=b,a
        out=set()
        for u,v in combinations(range(limit),2):
            step,rem=divmod(b-a,v-u)
            assert rem==0 and step>0
            out.update(a+step*(i-u) for i in range(limit))
        return out-{a,b}

    def required(a,b,c):
        a,b,c=sorted((a,b,c))
        g=gcd(b-a,c-b)
        if c-a>=g*L:return None
        P=frozenset(range(a,c+1,g))
        if 0 in P or (L+1)*unit in P:return None
        if len(P-C)>f:return None
        return P

    core_success=Counter()
    for x,y in combinations(C,2):
        for z in extensions(x,y,L)-C:
            P=required(x,y,z)
            if P is not None:
                core_success[P-C]+=1
    # A successful triple forces every noncore point on its progression
    # active. Close unions of such forced sets in increasing cardinality.
    active={frozenset()}
    for H in sorted(core_success,key=len):
        active.update({Y|H for Y in active if len(Y|H)<=f})
    assert Counter(map(len,active))=={0:1,1:16,2:156,3:1196,4:7849,5:45714}

    @cache
    def candidates(y):
        assert y%E==0
        rows=[]
        for x in C:
            for z in extensions(x,y,f+1)-C:
                P=required(x,y,z)
                if P is not None and P&C=={x}:
                    rows.append((z,P-C))
        return rows

    @cache
    def inactive_lower(r):
        # Rank distance v allows at most v+1 completions, one per reduced
        # denominator. Denominators 4 and 5 together would require five
        # distinct intervening labels besides the two fixed ones.
        return min(sum(L-min(4,j-i+1) for i,j in combinations(ranks,2))
                   for ranks in combinations(range(f),r))

    @cache
    def needed(x,y,z):
        P=required(x,y,z)
        return None if P is None else P-C

    def too_long(X):
        return any(all(a+(b-a)*i in X for i in range(2,L+1))
                   for a,b in combinations(sorted(X),2))

    threshold=121
    for Y in active:
        r=f-len(Y)
        # Count all label/core/core triples except those whose required
        # labels are present. The other classes of charged triples are
        # disjoint by their active, inactive and core multiplicities.
        price=f*comb(L,2)+inactive_lower(r)
        price-=sum(core_success[frozenset(H)] for length in range(1,len(Y)+1)
                   for H in combinations(Y,length))
        if price>=threshold:continue
        for a,b in combinations(sorted(Y),2):
            for c in C:
                W=needed(a,b,c)
                price+=W is None or len(Y|W)>f
        for a,b,c in combinations(sorted(Y),3):
            W=needed(a,b,c)
            price+=W is None or len(Y|W)>f
        if price>=threshold:continue
        if r and Y:
            saves=Counter(z for y in Y for z,W in candidates(y) if z not in Y and len(Y|W)<=f)
            price+=r*len(Y)*L-sum(sorted(saves.values(),reverse=True)[:r])
        assert price>=threshold or too_long(C|Y),(price,sorted(Y))
    print("Verified the 121 lower bound")

def transcript(path):
    parts={}
    section=None
    for line in path.read_text().splitlines():
        if line=="Completed tables":break
        if line.startswith("Running "):
            section=Path(line.split()[1]).name
            if section in parts:raise ValueError("duplicate stage "+section)
            parts[section]=[]
        elif section:parts[section].append(line)
    else:raise ValueError("incomplete tables phase")
    def select(name,prefix):
        rows=[x for x in parts[name+".py"] if x.startswith(prefix)]
        assert len(rows)==1,(name,prefix,rows)
        return rows[0]
    assert select("exact5","five-pattern maps ")=="five-pattern maps 2420"
    line=select("exact5","closures Counter(")
    states=literal_eval(line[len("closures Counter("):-1])
    assert set(states)==set(range(5,11)) and sum(states.values())==18430
    half=[(8,3,13,62),(7,4,499,62),(9,3,1102,88),(8,4,22692,88),
          (7,5,391758,88),(10,3,171,108),(9,4,9833,108),
          (8,5,288771,108),(9,5,16,108)]
    for L,f,n,q in half:
        prefix=f"Half-grid cases {L} {f} "
        assert select("audit_prices",prefix)==f"{prefix}{n} lower bound {q}"
    for name,L,f,count in [("audit97",9,3,12),("audit99",9,3,25),
                           ("audit120",10,3,2),("audit120",9,4,6)]:
        line=select(name,f"{L} {f} Counter(")
        left,right=line.split("[(",1)
        values=literal_eval("[("+right)
        assert len(values)==len(set(values))==int(left.split()[-1])==count
        used=set()
        for value,Y in values:
            labels=Y if name=="audit99" else tuple(round(2*y) for y in Y)
            if name!="audit99":assert all(2*y==k for y,k in zip(Y,labels))
            assert labels not in used
            used.add(labels)
            if len(labels)!=f:
                assert (name,labels,value)==("audit99",(-2,22),97)
                continue
            X=set(range(2,2*L+1,2))|set(labels)
            assert len(X)==L+f and private(X)==value
        if name=="audit99":assert (-2,22) in used
    print("Matched the printed secondary counts in the supplied tables transcript")

if __name__=="__main__":
    if len(sys.argv)>2:raise SystemExit("Use price_links.py [tables-stdout]")
    short_counts()
    check_121()
    if len(sys.argv)==2:transcript(Path(sys.argv[1]))
