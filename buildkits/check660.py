"""Independent verification of the fixed 60–79 schedules. No solver imports.

Usage: python3 -IB check660.py PATH/TO/replay79 [--fresh PATH/TO/REPLAY]
The default checks the distributed records and small auxiliary enumerations.
--fresh additionally requires all full replay logs and the support outputs.
Neither mode proves which executable produced an output, or validates a tree
of unprinted box dismissals. No candidate search over the 660 cases is run.
"""
from __future__ import annotations
import argparse
import ast
from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb, gcd, lcm
from pathlib import Path
import re
import sys

if not __debug__ or sys.version_info < (3, 11):
    raise RuntimeError("Use Python 3.11+ without -O")

MANIFEST = '85f353d7d0b422efe25032cc55bae28cc159256a9301845f30d650da52fe57a4'
A = 'agents/algebra/check42/'
N = 'independent/review272/north/'
T = 'independent/next279/vault/algebra/'
TEN = 'board 61 large 3168 room 24509 margin 10685 c 7 p 30'
FIRST = dict(coast=(60,2247280), cover=(1,117691), grain=(48,1531561),
             joint=(1,207214), patch=(1,203029), petal=(3,205910), ray=(72,448284),
             rim=(19,671860), sand=(1,157803), stem=(2,192807), strata=(1,292922),
             support=(6,798460), zipper=(1,37098))
OTHER = {60:dict(ray=(133,605396), grain=(57,154468), expanse=(25,236960),
                 sum=(2,60394), cape=(1,122272), cove=(1,91334), halves=(1,185850)),
         70:dict(ray=(206,496618), grain=(14,15601))}
SIX = [(0,0,'reef',21050),(1,1,'bloom',53591),(2,2,'bloom',70854),
       (3,3,'azure',48929),(4,4,'azure',49711),(5,5,'azure',40407),
       (6,6,'coral',55746),(7,9,'reef',126555),(10,14,'reef',142542),
       (15,23,'reef',239363),(24,61,'reef',128051)]
NORTH = [(0,8,173399,115359),(9,11,102064,108477),(12,12,23191,27827),
         (13,15,69005,68875),(16,18,68291,60609),(19,23,71613,49265),
         (24,30,52239,16440),(31,61,6595,925)]
PARTS = {6:SIX, **{h:[(l,u,'north',row[h-7]) for l,u,*row in NORTH] for h in (7,8)}}
SPECIAL = {(61,5,5,1):('cover',1143,117691), (61,5,10,1):('joint',1144,207214),
           (61,6,6,2):('halves',1656,185850), (61,6,6,3):('cape',1536,122272),
           (61,6,7,2):('cove',1752,91334), (61,6,7,3):('sum',1535,26973),
           (61,6,9,1):('strata',1296,292922), (62,6,6,1):('patch',1411,203029),
           (62,6,7,1):('sand',1411,157803), (62,6,6,2):('sum',1775,33421),
           (69,6,9,3):('grain',1991,474)}
DOMAIN = {(n,k,h,j) for n in range(60,80) for k in (5,6)
          for h in range(k,11) for j in (1,2,3)}

def raw(path):
    assert path.is_file() and not path.is_symlink(),path
    return path.read_bytes()

def lines(path):
    data=raw(path)
    assert data.endswith(b'\n') and not set(b'\x00\r')&set(data),path
    return data.decode('ascii').splitlines()

def digest(path):
    return sha256(raw(path)).hexdigest()

def files(root):
    assert root.is_dir() and not root.is_symlink(),root
    out=set()
    for p in root.rglob('*'):
        assert not p.is_symlink(),p
        if p.is_dir():continue
        assert p.is_file(),p
        out.add(p.relative_to(root).as_posix())
    return out

def sums(path):
    lookup={}
    for line in lines(path):
        d,name=line.split('  ')
        assert re.fullmatch('[a-f0-9]{64}',d) and name not in lookup,line
        assert all(re.fullmatch('[A-Za-z0-9_:.+-]+',x) and x not in {'.','..'}
                   for x in name.split('/')),name
        lookup[name]=d
    return lookup

def tsv(path,header):
    h,*rows=lines(path)
    assert h.split('\t')==header.split(),h
    for line in rows:
        cells=line.split('\t')
        assert len(cells)==len(header.split()) and all(cells),line
        yield cells

def catalog(root):
    assert digest(root/'SHA256SUMS')==MANIFEST,'different replay79 snapshot'
    manifest=sums(root/'SHA256SUMS')
    assert files(root)==set(manifest)|{'SHA256SUMS'},'unexpected or missing package file'
    for path,h in manifest.items():
        assert digest(root/path)==h,path
    by_profile=defaultdict(dict)
    indexed=set()
    for loc,h,labels in tsv(root/'catalog.tsv','location sha256 profiles'):
        assert loc not in indexed and manifest[loc]==h,loc
        indexed.add(loc)
        if loc.startswith('support/'):
            assert labels=='support'
            name=loc[8:]
        else:
            assert loc.startswith('sources/') and 'support' not in labels.split(',')
            name=loc.split('/',2)[2]
        for profile in labels.split(','):
            assert re.fullmatch('[a-z0-9]+',profile) and name not in by_profile[profile]
            by_profile[profile][name]=root/loc
    assert indexed=={p for p in manifest if p.startswith(('sources/','support/'))}
    aux=by_profile['support']
    for profile,tree in by_profile.items():
        if profile!='support':
            assert digest(tree[T+'figprice.py'])==digest(aux['figprice.py'])
            for kernel in ('reactor','atlas','flank','contour'):
                assert T+kernel+'.cpp' in tree
            assert 'agents/structure/phasefast.c' in tree
    for profile in ('local','north80'):
        tree=by_profile[profile]
        assert digest(tree[N+'scalar61.py'])==digest(aux['scalar61.py'])
        assert "return target4(n,6,h,1,'delta')" in tree[N+'check.py'].read_text()
        assert ('delta' in addbacks(tree[A+'low80.py']))==(profile=='local')
    return by_profile

@cache
def addbacks(path):
    module=ast.parse(raw(path))
    functions={f.name:f for f in module.body if isinstance(f,ast.FunctionDef)}
    # Earlier profiles call formula directly, keeping the odd-board subtraction.
    if 'target4' not in functions:
        assert 'return formula(self.N,self.K,self.H,j)' in path.read_text()
        return set()
    literals=[ast.literal_eval(s) for s in ast.walk(functions['target4']) if isinstance(s,ast.Set)]
    names,=literals
    assert all(type(n) is str for n in names)
    return names

@cache
def interval_count(width,m,gap=0):
    # Independently maximize each length's number of placements over ALL
    # positions of an anchor pair at separation gap, allowing coincident anchors.
    a=max((sum(start<=p and p+gap<start+m for start in range(width-m+1))
           for p in range(width-gap)),default=0)
    assert a==max(0,min(m-gap,width+1-m))
    return a

@cache
def long_total(n,L):
    return sum(interval_count(w,i) for b in range(2,n)
               for w in [1+(n-1)//b] for i in range(L,w+1))

@cache
def first_short(n,k):
    return n-1+max(sum(interval_count(1+(n-1)//d,i,g//d)
                       for d in range(2,g+1) if g%d==0 for i in range(3,k))
                   for g in range(1,n))

def constant(key):
    n,k,h,j=key
    p=(first_short(n,k) if j==1 else n if j==3 else
       min(n,1+k*(k-1)) if k==h else min(h,(n-1)//(k-1)))
    return 4*(comb(n,2)+(n+3)//4-p-long_total(n,k+(j!=1)))-(n+1)**2

def number(word):
    assert re.fullmatch('0|[1-9][0-9]*',word),word
    return int(word)

@dataclass(frozen=True)
class Row:
    key:tuple
    worker:str
    profile:str
    part:tuple
    boxes:int
    target:int
    @property
    def label(self):
        n,k,h,j=self.key
        return '-'.join(map(str,(n,k*1000+10*h+j,*self.part)))+'.log'
    @property
    def prefix(self):
        tag='PART' if self.part else 'PASS'
        return ' '.join(map(str,(tag,*self.key,self.worker,*self.part,self.boxes)))+' '

def row(fields,profiles):
    n,k,h,j=key=tuple(map(number,fields[:4]))
    assert key in DOMAIN,key
    w,p,lo,hi,b,c,status=fields[4:]
    b,c=map(number,(b,c))
    part=() if (lo,hi)==('-','-') else (number(lo),number(hi))
    r=Row(key,w,p,part,b,c)
    if key==(61,6,10,1):
        assert (w,p,b,c,status,part)==('ten','ten',0,24509-144*(61+35),'direct-margin',())
        assert c==10685 and c>0
        return r
    assert w!='ten' and b>0 and c>0
    assert (status=='PART' if part else status=='checked4'),fields
    assert bool(part)==(n==61 and k==6 and j==1 and h in PARTS),fields
    if part:
        assert (*part,w,b) in PARTS[h],fields
    if w=='north':
        assert part and h in (7,8) and p==('local' if part[0]==0 else 'north80')
    elif w=='ray':
        assert p in {'direct80','cape80'}
    elif w=='cover':
        assert p=='strict61' and key==(61,5,5,1)
    elif w in {'joint','halves','cove'}:
        assert p=='local'
    else:
        assert p==w+'80',fields
    if key in SPECIAL:assert (w,c,b)==SPECIAL[key],fields
    if w in {'zipper','petal','stem','patch'}:assert (k,h,j)==(6,6,1)
    tree=profiles[p]
    if w!='north':
        assert A+w+('61.py' if w=='joint' else '80.py') in tree
        if part:assert A+w+'part.py' in tree
    older=(w in {'coast','cover','grain','ray','rim','expanse','sum'} or p=='north80')
    effective='delta' if w=='north' else w
    assert (effective not in addbacks(tree[A+'low80.py']))==older,fields
    assert c==constant(key)-int(n%2==1 and older),fields
    return r

def stats(text):
    # Parse a dictionary of literal unsigned counters only. Duplicate names fail.
    assert re.fullmatch(r"\{'[A-Za-z0-9_-]+': [0-9]+(?:, '[A-Za-z0-9_-]+': [0-9]+)*\}",text),text
    result={}
    for entry in text[1:-1].split(', '):
        key,value=entry.split(': ')
        name=key[1:-1]
        assert name not in result
        result[name]=number(value)
    return result

def disposition(r,line,timed=False):
    assert line.startswith(r.prefix),(r.label,line)
    text=line[len(r.prefix):]
    elapsed=0.
    if timed:
        token,text=text.split(' ',1)
        assert re.fullmatch(r'[0-9]+(?:\.[0-9]{1,3})?',token),token
        elapsed=float(token)
        assert 0<=elapsed<10**9
    d=stats(text)
    assert d.pop('boxes')==r.boxes and d.pop('checked4')==r.target,r
    assert sum(d.values())==r.boxes,r
    # Each counted split pushes two children, each descent pushes one.
    # Tightening can reject children without incrementing the box count.
    assert r.boxes<=1+2*d.get('split',0)+d.get('descent',0),r
    if r.worker=='patch':assert (d['trace'],d['split'],d['descent'])==(1953,19776,163479)
    if r.worker=='sand':assert d['trace']==88
    return d,elapsed

def strict(root,profiles,r,counts):
    path=root/'strict'
    receipts=sums(path/'receipt.sha256')
    assert set(receipts)=={'61:5051.log','61:5051.err','command.txt','sources.sha256',
                          'kernels.sha256','time.txt','toolchain.txt'}
    for name in ('command.txt','sources.sha256','kernels.sha256'):
        assert receipts[name]==digest(path/name)
    assert receipts['61:5051.err']==sha256(b'').hexdigest()
    assert receipts['61:5051.log']==digest(path/'stdout.txt')
    assert lines(path/'command.txt')==['python3 -IBu check42/low80.py --worker cover --budget 250000 61 5051']
    source=sums(path/'sources.sha256')
    assert len(source)==160 and len(profiles['strict61'])==127
    assert set(sums(path/'kernels.sha256'))=={'appendix/agents/structure/phasefast.so'}|{
        'appendix/'+T+'lib'+x+'.so' for x in ('reactor','atlas','flank','contour')}
    for key,f in profiles['strict61'].items():
        old=source['appendix/'+key]
        if key=='agents/structure/speed70.py':
            assert old=='1b90dc135a43817c5d18a60ddf6a111127bafd7778bbbe5238408802baaa5faa'
            assert digest(f)=='a3e0c6c847e8b6b8fe53e6b9d05a702a9ea3592bb552707d34e20875917c5c20'
        else:assert old==digest(f)
    passed,footer=lines(path/'stdout.txt')
    assert footer=='Sweep 61 cover 1 1 117691 []'
    assert disposition(r,passed,True)[0]==counts
    history,=lines(path/'history.txt')
    assert history.startswith(r.prefix)
    assert stats(history[len(r.prefix):])=={'boxes':r.boxes,**counts}

def sand(path):
    data=lines(path)
    assert len(data)==88
    for line in data:
        tag,*nums=line.split(' ')
        n,o,a,z,e,q,reserve,goal,bound=map(number,nums)
        assert tag=='TRACECOVER' and n==62 and 0<=o<=3
        assert 0<=a<n-o and (n+1-o-a)%2==0 and reserve==69
        area=((n+1-o)**2-a*a)//4
        floor_sum=goal+area-1907
        # Rounding shrinks z^-+e^- and enlarges each of Z,E,Q. A feasible box
        # must contain at least one interval and have z^-+e^- <= z+e <= Q.
        assert 0<=floor_sum<=q<=z+e and floor_sum<area
        assert reserve<=bound<=goal<1907,line
        assert any(all(x%g==0 for x in (z,e,q,floor_sum))
                   and (g!=1 or z+e==q==floor_sum)
                   for g in ((64,16,1) if o<2 else (16,4,1))),line
    return data

def recorded(root,profiles):
    cols='n k h j worker profile lo hi boxes target status'
    plan=[row(t,profiles) for t in tsv(root/'plan.tsv',cols)]
    assert len(plan)==len({r.label for r in plan})==684
    assert {r.profile for r in plan}==set(profiles)-{'support'}|{'ten'}
    counts={}
    groups=defaultdict(list)
    for r,line in zip(plan,lines(root/'records.txt'),strict=True):
        groups[r.key].append(r)
        if r.worker=='ten':assert line==TEN
        else:
            counts[r]=disposition(r,line)[0]
            if r.worker=='cover':strict(root,profiles,r,counts[r])
    assert set(groups)==DOMAIN and len(groups)==660
    for key,rows in groups.items():
        n,k,h,j=key
        if key in {(61,6,t,1) for t in PARTS}:
            observed=sorted((*r.part,r.worker,r.boxes) for r in rows)
            assert observed==PARTS[h],key
            assert [o for lo,hi,_,_ in observed for o in range(lo,hi+1)]==list(range(n+1))
            assert sum(r.boxes for r in rows)=={6:976799,7:566397,8:447777}[h]
        else:
            assert len(rows)==1 and not rows[0].part,key
    assert len(counts)==683
    assert sum(r.boxes for r in plan)==11071785
    assert sum(r.boxes for r in plan if r.key[-1]==1)==9102892
    def check_table(rows,expected):
        actual=defaultdict(list)
        for r in rows:actual[r.worker].append(r.boxes)
        assert {w:(len(bs),sum(bs)) for w,bs in actual.items()}==expected
    check_table([r for r in plan if r.key[3]==1 and not r.part and r.boxes],FIRST)
    for start,expected in OTHER.items():
        check_table([r for r in plan if start<=r.key[0]<start+10 and r.key[3]!=1],expected)
    second=[r for r in plan if r.key[3]!=1]
    assert len(second)==440 and sum(r.boxes for r in second)==1968893
    expected=sorted([*map(str,r.key),r.worker,str(r.boxes)] for r in second)
    assert sorted(s.split() for s in lines(profiles['local'][A+'j23plan.txt'])
                  if s and not s.startswith('#'))==expected
    assert (first_short(61,5),long_total(61,5),first_short(61,6),
            long_total(61,6),long_total(61,7),first_short(62,6),long_total(62,6))==(
            69,530,78,483,440,79,483)
    for allowance in (21,22):
        shift=4*(1846-allowance-440)-62**2-1296
        assert shift==4*(121-allowance)
    traces=sand(root/'sand.txt')
    print('Pinned records cover 660 alternatives, 683 subdivision rows and one separate comparison.')
    print('216 whole first cases, 11 + 8 + 8 partition rows, 440 other cases, 11071785 boxes.')
    return plan,counts,traces

# Expected literal tables in scalar61.tex. Compare to source without importing it.
SCALAR={
    7:(0,0,0,0,103,190,244,293,299,316,335,353,399,428,437,447,453,476,
       504,538,552,582,611,633,664,682,695,702,740,784,853,928,964),
    8:(0,0,0,0,0,35,64,77,148,156,156,170,229,229,237,249,271,284,
       331,361,372,380,380,382,382,386,386,388,402,442,453,473,509,551,617,672)}
H={7:(9,6,5,4,4,2,1,0,0,0,0),8:(15,9,7,6,5,2,1,0,0,0,0)}

def literal(path,key):
    node,=[item.value for item in ast.parse(raw(path)).body if isinstance(item,ast.Assign)
           and len(item.targets)==1 and isinstance(item.targets[0],ast.Name) and item.targets[0].id==key]
    return ast.literal_eval(node)

def scalar_tables(tree,fresh):
    path=tree['scalar61.py']
    assert literal(path,'H')==H and literal(path,'F')==SCALAR
    for h,values in SCALAR.items():
        start=sum(H[h])
        assert (start,len(values))=={7:(31,33),8:(45,36)}[h]
        assert all(x<=sum(interval_count(1+60//b,i) for i in range(6,2+60//b))
                   for b,x in enumerate(H[h],2))
        if not fresh:continue
        *body,end=lines(fresh/'support'/f'scalar{h}.log')
        assert end.split()==['FULL',str(h)]+[f'{i}:{x}' for i,x in enumerate(values,start)]
        top=[0]*len(values[::5])
        nodes=0
        for c,line in zip(range(30,-1,-1),body,strict=True):
            a,cc,b,s,d,p,e,m,t,*entries=line.split()
            assert (a,b,d,e,t,number(cc))==('c','slots','prices','nodes','bound',c)
            assert number(p)>=number(s) and number(m)>nodes
            nodes=number(m)
            now=list(map(number,entries))
            assert all(x<=y<=z for x,y,z in zip(top,now,values[::5],strict=True))
            top=now
        assert top==list(values[::5])

def ticks(r,progress,elapsed):
    lo,hi=r.part
    n,k,h,j=r.key
    stride=25000 if r.worker in {'reef','coral'} else 12000
    prev=0.
    for expected,line in zip(range(stride,r.boxes+1,stride),progress,strict=True):
        prefix=['TICK',str(n)]+([str(h)] if r.worker=='north' else [])+[str(lo),str(hi),str(expected)]
        header,geo=line.split(' Geo(')
        *tag,t=header.split(' ')
        assert tag==prefix and re.fullmatch(r'[0-9]+\.[0-9]{1,2}',t),line
        assert prev<=float(t)<=elapsed+0.006
        prev=float(t)
        assert geo.endswith(')')
        actual={}
        for pair in geo[:-1].split(', '):
            field,value=pair.split('=')
            assert field not in actual
            actual[field]=number(value)
        assert list(actual)=='D lo hi lz hz le he la ha'.split()
        D,low,high,z,Z,e,E,a,A=actual.values()
        assert lo<=low<=high<=hi and z<=Z and e<=E and a<=A<=n+1-low,line
        assert low*(2*n+2-low)+4*(z+e)+a*a<=D<=(n+1)**2,line

def fresh_logs(fresh,profiles,plan,counts,traces):
    p=fresh/'logs'
    assert files(p)=={r.label for r in plan},'incomplete logs, extra files, or pending work'
    for profile,tree in profiles.items():
        folder=fresh/profile
        assert not folder.is_symlink()
        for path,source in tree.items():
            assert digest(folder/path)==digest(source),(profile,path)
    for r in plan:
        text=lines(p/r.label)
        if r.worker=='ten':
            expected=[f'core {m} {L} {z}' for m,L,z in
                      [(10,8,19),(11,8,13),(11,9,22),(12,10,31),(13,11,34)]]
            expected.append('exception lists 28 70')
            for n,wide,margin,c,pivot in [(60,2888,13345,8,31),(61,3168,10685,7,30),(62,3168,9821,10,33)]:
                room=margin+144*(n+35)
                expected.append(f'board {n} large {wide} room {room} margin {margin} c {c} p {pivot}')
            assert text==expected and TEN in text,(r.label,text)
            continue
        if not r.part:
            assert text.pop()==f'Sweep {r.key[0]} {r.worker} 1 1 {r.boxes} []',r
        d,elapsed=disposition(r,text.pop(),True)
        assert d==counts[r],(r.label,'changed disposition counts',d,counts[r])
        if r.part:ticks(r,text,elapsed)
        elif r.worker=='sand':assert text==traces,r
        else:assert text==[],(r.label,text[:1])
    print('Matched 684 full replay logs to the selected outcomes, ranges and auxiliary outputs.')

def ap(X):
    a=sorted(X)
    return len(a)<=2 or len({y-x for x,y in zip(a,a[1:])})==1

def pair_supports():
    # Generate all unions of APs on the fixed anchors rather than testing
    # closure of arbitrary subsets of a preselected universe.
    for k in (5,6):
        D=lcm(*range(1,k-1))
        base={0,D}
        closed={frozenset()}
        for m in range(3,k):
            for i,j in combinations(range(m),2):
                step=D//(j-i)
                extra=frozenset((x-i)*step for x in range(m))-base
                closed|={old|extra for old in closed if len(old|extra)<=k-3}
        assert [sum(len(u)==size for u in closed) for size in range(4)]==(
                [1,3,8,0] if k==5 else [1,3,8,18])
        # Hall deficiency = max_{A subset of positions} (#rows contained in A − |A|).
        # Remove incompatible supports by considering their two cliques first.
        conflict={frozenset((x,y)) for x,y in combinations(closed,2) if not ap((x&y)|base)}
        exceptional=[{X for X in closed if pair<=X} for pair in ({-12,6},{6,24})] if k==6 else []
        assert conflict=={frozenset(q) for group in exceptional for q in combinations(group,2)}
        if k==6:
            left,right=exceptional
            assert (len(left),len(right),len(left&right),len(conflict))==(5,5,1,20)
        pos=sorted(set().union(*closed))
        encoded={X:sum(1<<pos.index(x) for x in X) for X in closed}
        bounds=[]
        for minimum in range(2,k):
            possible={X for X in closed if len(X)+2>=minimum}
            # Subset zeta transform to count unexceptional
            # rows with support contained in each set of positions.
            any_bad=set().union(*exceptional)
            count=[0]*(1<<len(pos))
            for X in possible-any_bad:count[encoded[X]]=1
            for i in range(len(pos)):
                for mask in range(len(count)):
                    if mask>>i&1:count[mask]+=count[mask^(1<<i)]
            if k==6:
                for mask in range(len(count)):
                    a,b=({x for x in S&possible if encoded[x]&~mask==0} for S in exceptional)
                    count[mask]+=max(int(bool(a|b)),int(bool(a-b))+int(bool(b-a)))
            bounds.append(max(c-mask.bit_count()-2 for mask,c in enumerate(count)))
        assert bounds==({5:[2,1,-2],6:[7,6,3,-2]}[k]),bounds
        print(f'Short supports k={k} count {len(closed)}, excess over n by minimum size {bounds}.')

@cache
def root_segment(x,y):
    return frozenset(range(min(0,x,y),max(0,x,y)+1,gcd(x,y)))

def signed_patterns():
    """All nonisolated primitive signed supports with diameter <=61, r<=5.

    Fix the nearest positive d and its maximal run. For an outsider y,
    precharge the pairs y,x (x in run) whose necessary least segment uses
    an impossible term or more than f outsiders. This avoids a parity cutoff.
    Complete only in increasing precharge order. Test final defects directly.
    """
    diameter=61
    out={}
    for d in range(1,diameter//2+1):
        for u in range(2,diameter//d+1):
            for a in range(min(u,diameter//d-u)+1):
                core=set(range(-a*d,(u+1)*d,d))
                outside={x for x in range(u*d-diameter,diameter-a*d+1)
                         if abs(x)>=d and x not in core and x not in {-(a+1)*d,(u+1)*d}}
                allowed=core|outside
                floor=1+int(a>0)
                for f in range(max(1,6-len(core)),5//floor+1):
                    cand=[]
                    for y in outside:
                        lost=0
                        for x in core-{0}:
                            span=root_segment(y,x)
                            if not span<=allowed or len(span-core)>f:
                                lost+=1
                                if lost+(f-1)*floor>5:break
                        if lost+(f-1)*floor<=5:
                            assert lost>=floor
                            cand.append((lost,y))
                    cand.sort()
                    def extend(start,left,room,lo,hi,extra):
                        if left:
                            for i in range(start,len(cand)-left+1):
                                cost,y=cand[i]
                                if cost*left>room:break
                                first,last=min(lo,y),max(hi,y)
                                if last-first<=diameter:
                                    extend(i+1,left-1,room-cost,first,last,extra+(y,))
                            return
                        if gcd(d,*extra)!=1:return
                        X=core|set(extra)
                        pairs=[]
                        for i,y in enumerate(extra):
                            for x in (core-{0})|set(extra[:i]):
                                if not root_segment(y,x)<=X:
                                    pairs.append((x,y))
                                    if len(pairs)>5:return
                        degrees=Counter(z for pair in pairs for z in pair)
                        if any(degrees[x]==len(X)-2 for x in X-{0}):return
                        assert 1<=len(pairs)<=5 and not ap(X)
                        for sign in (-1,1):
                            key=tuple(sorted(sign*x for x in X))
                            out[key]=len(pairs)
                    extend(0,f,5,-a*d,u*d,())
    return out

def clique_fee(weights,last):
    shapes=sorted(weights,key=lambda x:(-weights[x],x))
    sets=[set(q) for q in shapes]
    graph=[sum(1<<j for j,y in enumerate(sets) if i!=j and ap(x&y)) for i,x in enumerate(sets)]
    @cache
    def take(mask):
        # Any clique is empty or has a unique first index.
        best=0
        while mask:
            bit=mask&-mask
            i=bit.bit_length()-1
            mask^=bit
            best=max(best,weights[shapes[i]]+take(mask&graph[i]))
        return best
    @cache
    def at(l,r):
        return take(sum(1<<i for i,X in enumerate(shapes) if X[0]>=-l and X[-1]<=r))
    scores=[sum(at(c//d,(last-c)//d) for d in range(1,last+1)) for c in range(last+1)]
    assert scores==scores[::-1]
    return max(scores)

def signed_checks(fresh):
    shapes=signed_patterns()
    for width,name in [(61,'connected.txt'),(62,'fieldshapes.txt')]:
        use={x:v for x,v in shapes.items() if x[-1]-x[0]<width}
        assert Counter(use.values())=={1:2,2:12,3:44,4:100,5:154}
        if fresh:
            listed=[tuple(map(int,s.split())) for s in lines(fresh/'support'/name)]
            assert sorted(use)==listed,(name,'shape mismatch')
    first,second,third={},{},{}
    for key,r in shapes.items():
        X=set(key)
        off=X-{0}
        missing=[(x,y) for x,y in combinations(off,2) if not root_segment(x,y)<=X]
        assert len(missing)==r
        p=Counter(x for q in missing for x in q)
        deletable={x for x in X if ap(X-{x})}
        s=1 if deletable else 2
        if 3*s>r:third[key]=3*s-r
        if key[-1]-key[0]>60:continue
        if r<4:first[key]=4-r
        fees=[]
        for y in off:
            sy=1 if deletable-{0,y} else 2
            fees.append(2+3*sy-r-max(sy,p[y]))
        if max(fees)>0:second[key]=max(fees)
    assert (len(first),len(second),len(third))==(58,144,104)
    assert (clique_fee(first,60),clique_fee(second,60),clique_fee(third,61))==(75,140,66)
    print('Signed shapes 312 at each diameter, positive weights 58/144/104, fees 75/140/66.')
    return shapes

@cache
def totient(j):
    return sum(gcd(i,j)==1 for i in range(1,j))

def segment(x,y,z):
    step=gcd(y-x,z-x)
    return frozenset(range(min(x,y,z),max(x,y,z)+1,step))

def misses(X):
    return sum(not segment(*q)<=X for q in combinations(X,3))

def overlong(X,L):
    return any(all(x+j*(y-x) in X for j in range(2,L+1))
               for x,y in combinations(sorted(X),2))

def shapes_on_board(L,f,price):
    """Enumerate actual integer offsets for diameters <=78.

    Active labels occur with two core terms in a spanned triple. Their set is
    a union of hulls minus the core. Every remaining label loses ALL core pairs.
    The final enumeration uses all integer positions, including labels which
    cannot meet an active label in a spanned triple.
    """
    result={}
    for d in range(1,78//(L-1)+1):
        P=set(range(0,L*d,d))
        ext={x for x in range(max(P)-78,79) if x not in P and x not in {-d,L*d}}
        possible=P|ext
        def keep(Y):
            X=P|set(Y)
            if max(X)-min(X)>78 or gcd(d,*Y)!=1 or overlong(X,L):return
            v=misses(X)
            if v<price:
                assert len(X)==L+f and v>0
                result[tuple(sorted(x-min(X) for x in X))]=v
        if f==1:
            for x in ext:keep((x,))
            continue
        support=Counter()
        for x in ext:
            for a,b in combinations(P,2):
                hull=segment(a,b,x)
                if len(hull)<=L and hull<=possible and len(hull-P)<=f:
                    support[hull-P]+=1
        unions={frozenset()}
        for addition in support:
            unions|={Y|addition for Y in unions if len(Y|addition)<=f}
        for Y in unions:
            X=P|Y
            r=f-len(Y)
            lower=f*comb(L,2)-sum(n for H,n in support.items() if H<=Y)
            if lower>=price or max(X)-min(X)>78 or overlong(X,L):continue
            if not r:
                keep(Y)
                continue
            # Two inactive labels at ranks s,t allow at most t-s+1
            # successful denominators and at most L-1. See large-tables.
            lower+=min(sum(max(1,L-(t-s+1)) for s,t in combinations(ranks,2))
                       for ranks in combinations(range(f),r))
            if lower>=price:continue
            def blocked(a,b,c):
                hull=segment(a,b,c)
                return len(hull)>L or not hull<=possible or len(hull-X)>r
            lower+=sum(blocked(x,y,a) for x,y in combinations(Y,2) for a in P)
            lower+=sum(blocked(*q) for q in combinations(Y,3))
            if lower>=price:continue
            candidates=[]
            for z in ext-Y:
                if max(max(X),z)-min(min(X),z)>78:continue
                # A spanned triple with z can contain only one core term,
                # since a second core term makes z active.
                need=0
                for y in Y:
                    for a in P:
                        hull=segment(a,y,z)
                        if len(hull&P)>1 or len(hull)>L or not hull<=possible or len(hull-X)>r:
                            need+=1
                if lower+need<price:candidates.append((need,z))
            candidates.sort()
            def complete(i,left,total,Z):
                if not left:
                    keep(Y|Z)
                    return
                for idx in range(i,len(candidates)-left+1):
                    cost,z=candidates[idx]
                    if total+left*cost>=price:break
                    complete(idx+1,left-1,total+cost,Z|{z})
            complete(0,r,lower,set())
    return result

def price_lists():
    """Jointly enumerate the low-price exceptions and the direct-ten lists."""
    prime=[p for p in range(2,80) if all(p%d for d in range(2,p))]
    low={}
    ten=defaultdict(dict)
    for m in range(5,80):
        for L in range(2,m):
            f=m-L
            q=({5:6,6:10,7:15,8:21}.get(m,28) if f==1 else
               {5:7,6:14,7:21,8:32}.get(m,42))
            wide=10 if m in (6,7) else 36 if 10<=m<=13 else 0
            cutoff=max(q,wide)
            # Two independent mathematical lower bounds in large-tables.
            den=sum(totient(j)*sum(m-i for i in range(j,m,j)) for j in range(L,m))
            shift=comb(L,2)-sum(comb((L+p-1)//p,2) for p in prime if p<L)
            shift+=sum(comb(L//(2*p),2) for p in prime if 2<p<L)
            if max(den,f*shift)>=cutoff:continue
            for X,v in shapes_on_board(L,f,cutoff).items():
                if v<q:low[X]=q-v
                if v<wide:ten[m][X]=v
    assert [len(ten[m]) for m in (6,7,10,11,12,13)]==[10,0,22,4,2,0]
    return low,ten

@cache
def compatible(bits):
    if not bits:return False
    points=[]
    while bits:
        b=bits&-bits
        points.append(b.bit_length()-1)
        bits-=b
    return ap(points)

def price_table(prices):
    # Fix the leftmost translate, breaking ties in descending mask order.
    # Give each subsequent independent class the cost of its heaviest row.
    D=max(X[-1] for X in prices)
    base=sorted(((sum(1<<x for x in X),cost) for X,cost in prices.items()),reverse=True)
    rows=[(a<<j,cost) for a,cost in base for j in range(D+1)]
    order=sorted(range(len(rows)),key=lambda i:-rows[i][1])
    @cache
    def neighbors(i):
        x=rows[i][0]
        return sum(1<<j for j,(y,_) in enumerate(rows) if i!=j and compatible(x&y))
    @cache
    def greedy(mask):
        groups=[]
        total=0
        for i in order:
            if not (mask>>i)&1:continue
            for j,forbidden in enumerate(groups):
                if not (forbidden>>i)&1:
                    groups[j]|=neighbors(i)
                    break
            else:
                groups.append(neighbors(i))
                total+=rows[i][1]
        return total
    bounds=[0]
    for width in range(1,2*D+2):
        left=sum(1<<j for j,(x,_) in enumerate(rows) if x.bit_length()<=width)
        best=bounds[-1]
        for i in range(0,len(rows),D+1):
            if (left>>i)&1:
                left^=1<<i
                best=max(best,rows[i][1]+greedy(left&neighbors(i)))
        bounds.append(best)
    return bounds

def check_prices(tree):
    low,ten=price_lists()
    for k in (5,6,7):
        table=price_table({X:w for X,w in low.items() if len(X)>=k})
        named=literal(tree['figprice.py'],'LOW' if k<7 else 'BOOK')[k]
        assert table==named,(k,table,named)
    print('Reconstructed aggregate fee tables at 5, 6 and 7 on integer supports of diameter at most 78.')
    return ten

def ten_bound(signed,ten):
    """Use forward endpoint maxima, independently of ten.py's suffix recurrence."""
    from fractions import Fraction
    large={X:144-4*v for m in (10,11,12) for X,v in ten[m].items()}
    candidates={X for X,v in signed.items() if v<=3 and 6<=len(X)<=9}
    candidates|={tuple(x-y for x in X) for X in ten[6] for y in X}
    roots={}
    for X in candidates:
        S=set(X)
        r=sum(not root_segment(a,b)<=S for a,b in combinations(S-{0},2))
        price=144-4*misses(S)-26*r
        if price>0:roots[X]=price
    assert (len(large),len(roots))==(28,70)
    def color(prices):
        classes=[]
        total=0
        for key in sorted(prices,key=lambda t:(-prices[t],t)):
            X=set(key)
            for group in classes:
                if all(not (Y&X) or not ap(Y&X) for Y in group):
                    group.append(X)
                    break
            else:
                classes.append([X])
                total+=prices[key]
        return total
    @cache
    def big(width):
        D=max(X[-1] for X in large)
        return color({tuple(x+j for x in X):v for X,v in large.items()
                      for j in range(D+1) if X[-1]+j<width})
    @cache
    def rooted(a,b):
        return color({X:v for X,v in roots.items() if -a<=X[0] and X[-1]<=b})
    def G(j):
        return j-1-int(j%2==0)
    def triples(m):
        return comb(m,3)-(m-1)**2//4
    @cache
    def cost(width,c,beta):
        den=beta.denominator
        return [[4*beta.numerator*G(r-l)+26*den*(
                  totient(r-l) if r-l>=3 and c in (l,r) else
                  int(r-l>=3 and l<c<r and gcd(c-l,r-c)==1))
                 for r in range(l+1,width)] for l in range(width)]
    @cache
    def one(width,c,beta,L,R):
        if width<6 or L<0 or R>=width:return 0
        den=beta.denominator
        axes=cost(width,c,beta)
        prev=[0]*width
        for l in range(width):
            # prev[r] is best total through the previous row with endpoint <=r.
            cur=[0]*width
            cur[l]=prev[l]
            revenue=0
            for r,fee in enumerate(axes[l],l+1):
                revenue-=fee
                if l<=L and R<=r and r-l>=5 and (r-l>=9 or l<=c<=r):
                    revenue+=144*den
                cur[r]=max(cur[r-1],prev[r]+revenue)
            prev=cur
        return prev[-1]//den
    primes=[p for p in range(2,32) if all(p%q for q in range(2,p))]
    for n,E,margin,who,pivot in [(60,2888,13345,8,31),(61,3168,10685,7,30),(62,3168,9821,10,33)]:
        width=lambda b:1+(n-1)//b
        alpha=sum(max((Fraction(G(j),sum(G(p*j-a-b) for a in range(p) for b in range(p)))
                       for j in range(3,width(p))),default=0) for p in primes)
        assert 0<alpha<1
        overlap=sum(triples(width(p*q)) for p,q in combinations(primes,2))
        assert sum(big(width(d)) for d in range(1,n))==E
        room=144*(comb(n,2)+(n+3)//4+1)-4*(triples(n)+overlap)-E
        best=(10**30,)
        for c in range((n+1)//2):
            pool=sum(not ap({x,y,c}) for x,y in combinations(set(range(n))-{c},2))
            balance=room-26*pool-sum(rooted(c//d,(n-1-c)//d) for d in range(1,n))
            for p in range(n):
                total=0
                for b in range(1,(n-1)//5+1):
                    rate=1-alpha if b==1 else int(b in primes)
                    total+=max(one(1+(n-1-j)//b,c//b if c%b==j else -1,
                                   rate,(p-j)//b,(p-j+b-1)//b) for j in range(b))
                best=min(best,(balance-total-144*(n+35),c,p))
        assert best==(margin,who,pivot),(n,best)
        assert margin>0
    print('Direct calculation at 60,61,62 by forward recurrence, margins 13345,10685,9821.')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('package',type=Path,help='replay79 directory containing SHA256SUMS')
    parser.add_argument('--fresh',type=Path,help='full, unfiltered output directory of replay.py run')
    opt=parser.parse_args()
    profiles=catalog(opt.package)
    plan,counts,traces=recorded(opt.package,profiles)
    scalar_tables(profiles['support'],opt.fresh)
    pair_supports()
    signed=signed_checks(opt.fresh)
    ten=check_prices(profiles['support'])
    ten_bound(signed,ten)
    if opt.fresh is not None:
        fresh_logs(opt.fresh,profiles,plan,counts,traces)
    print('PASS 660/660 schedule and support checks'+
          (', full replay receipts matched.' if opt.fresh is not None else ', archived records only.'))
    print('No independent proof of process exits, scalar search, or unprinted subdivision steps.')

if __name__=='__main__':
    main()
