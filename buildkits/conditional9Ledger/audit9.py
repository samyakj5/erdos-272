"""Read and validate complete weight-nine root segments. No native calls."""
from pathlib import Path
from itertools import combinations
from math import comb
from hashlib import sha256
import argparse,re
if not __debug__:raise RuntimeError('Enable assertions')
HOME=Path(__file__).resolve().parent
KEYS={46:(46,7,8,19,6),47:(47,7,8,20,6)}
SOURCE='872220c6f8ae2265f592638fd066823df1406314abe8d69fc135669bc5425589'
GEN='491e081842fe97b300fda9d6c08f69fe7f308ee0bdbe98d419d1cb22bd439204'
SHAPES='e4da6b29e6cd5939e08608e75b1c5b5c5398bcee9c12170d6dc08bb8663c7717'
PINS={
 'tf47p20t9B':'aafc23ab646d3e12f66135b767874d9274a78ea26568fab9600f34e49ebd4840',
 'tf46p19t9':'c1472b635d43b70374bf4d17e8162b0c77ea325be6a6c557b9b1999163c3ea14',
 'tf46p19t9B':'a89c921c555777c1cb1472ca570532fdb533da23375ea66e9bce657a44f7570c',
 'tf47p20t9':'bacdf25e4c501f9f4eecd42c4f03d1ae10a17f37e37fed80e21d7bbe63369fa4',
}
def digest(data):
    return sha256(data).hexdigest()
def name(n,tail):
    return f'tf{n}p{KEYS[n][3]}t9'+('B' if tail else '')
def roots(n,tail):
    return list(range(1,n)) if tail else [0]
def pins(data):
    assert digest(data)==SOURCE
    files={}
    for line in data.decode('ascii').splitlines():
        h,f=line.split('  ')
        assert not Path(f).is_absolute() and '..' not in Path(f).parts and f not in files
        files[f]=h
    assert len(files)==21 and files['independent-shapes.txt']==SHAPES
    return files

def budget(n,c):
    def net(w):
        return comb(w,3)-(w-1)**2//4
    primes=[d for d in range(2,n) if all(d%j for j in range(2,d))]
    overlap=sum(net(1+(n-1)//(a*b)) for a,b in combinations(primes,2))
    slots=comb(n-1,2)-c//2-(n-1-c)//2-min(c,n-1-c)
    return 4*(21*(comb(n,2)+(n+3)//4+1)-net(n)-overlap)-9*slots

def reserve(n,p,c,d):
    x,y=sorted([c,d])
    placements=0
    for j in range(2,6):
        for i,k in combinations(range(j),2):
            step,r=divmod(y-x,k-i)
            if r:continue
            first=x-i*step
            if 0<=first<=p<=first+(j-1)*step<n:
                placements+=1
    assert 0<=placements<=20
    return 71*(n+7)+13*placements

def fields(pattern,text):
    m=re.fullmatch(pattern,text)
    assert m is not None,text
    return m.groups()

def parse(n,tail,data,rc):
    assert rc==b'0\n'
    p=KEYS[n][3]
    wanted=roots(n,tail)
    tag=name(n,tail)
    assert re.fullmatch(rb'[ -~\n]+\n',data)
    assert not re.search(rb' (?:0[0-9]|-0)',data)
    lines=data.decode('ascii').splitlines()
    assert lines[-1]==f'PARTIAL tariff {n} 7 8 {p} 6 {wanted} t 9'
    j=0
    result={}
    for c in wanted:
        shape,=fields(fr'shapes {n} {p} {c} 9 (\d+)',lines[j])
        j+=1
        assert 0<int(shape)<2**n
        refinements=[]
        limits=set()
        last=-1
        while j<len(lines) and lines[j].startswith('refine '):
            method,d,r,b,mx=fields(fr'refine {n} {p} {c} (all|pair|three|four) (-?\d+) (\d+) (\d+) (\d+)',lines[j])
            d,r,b,mx=map(int,(d,r,b,mx))
            assert budget(n,c)==b and 0<=mx<b-r
            limits.add(mx)
            if method=='all':
                assert d==-1 and r==756
                order=0
            else:
                assert 0<=d<n and d!=c
                order=1+3*d+('pair','three','four').index(method)
                if method=='pair':
                    assert r==reserve(n,p,c,d)
                else:
                    assert r>=9*(11-9)
            assert order>last
            last=order
            mode,calls,margin=fields(r'closed by (last row|phases) (\d+) margin (\d+)',lines[j+1])
            calls,margin=int(calls),int(margin)
            assert 0<=calls<=(201 if mode=='last row' else 201+6*3001)
            assert 1<=margin<=b-r-mx
            refinements.append((method,d,r,b,mx,mode,calls,margin))
            j+=2
        assert len(limits)<=1
        cases,strong,steps,least=map(int,fields(
            fr'root {n} {p} {c} cases (\d+) strengthened (\d+) steps (\d+) least (\d+)',lines[j]))
        j+=1
        assert cases==1+3*(n-1) and len(refinements)<=strong<=cases
        assert steps>=cases+strong and 0<least<=budget(n,c)-756
        assert all(least<=row[-1] for row in refinements)
        assert c not in result
        result[c]=(int(shape),cases,strong,steps,least,refinements)
    assert j==len(lines)-1 and list(result)==wanted
    assert digest(data)==PINS[tag],tag
    return result

def totals(records):
    V=list(records.values())
    return (len(V),sum(x[1] for x in V),sum(x[2] for x in V),sum(x[3] for x in V),
            min(x[4] for x in V),sum(len(x[5]) for x in V),
            sum(y[6] for x in V for y in x[5]))

def joined(n,first,second):
    assert list(first)==[0]
    assert list(second)==list(range(1,n)) and not first.keys()&second.keys()
    rows={**first,**second}
    assert set(rows)==set(range(n)) and totals(rows)[1]==n*(1+3*(n-1))
    if n==46:assert totals(rows)==(46,6256,1638,26498,1,2,402)
    else:
        assert n==47 and totals(first)==(1,139,105,1228,1,13,2561)
        assert totals(second)==(46,6394,4467,46269,1,535,131551)
        assert totals(rows)==(47,6533,4572,47497,1,548,134112)
        assert sum(y[5]=='phases' for x in rows.values() for y in x[5])==504
        assert sum(y[5]=='last row' for x in rows.values() for y in x[5])==44
    sizes=[v[0] for v in rows.values()]
    assert (min(sizes),max(sizes))=={46:(7773,8641),47:(8339,9252)}[n]
    return rows

def complete(results):
    assert set(results)==set(KEYS)
    ok=set()
    for n,records in results.items():
        assert n in KEYS
        assert set(records)==set(range(n)) and totals(records)[1]==n*(1+3*(n-1))
        assert all(x[1]==1+3*(n-1) and x[4]>0 for x in records.values())
        ok.add(KEYS[n])
    return ok

def verify(root):
    receipts=root/'receipts'
    hashes=pins((receipts/'source.sha256').read_bytes())
    for rel,h in hashes.items():
        assert digest((root/rel).read_bytes())==h,rel
    assert digest((root/'rank'/'shape_check.cpp').read_bytes())==GEN
    results={}
    for n in KEYS:
        segments=[]
        for tail in (False,True):
            tag=name(n,tail)
            log,rc=[receipts/(tag+end) for end in ('.log','.exit')]
            assert log.is_file() and rc.is_file()
            segments.append(parse(n,tail,log.read_bytes(),rc.read_bytes()))
        results[n]=joined(n,*segments)
    return results

def report(results):
    accepted=complete(results)
    for n,k in KEYS.items():
        print(':'.join(map(str,k)), 'COMPLETE' if k in accepted else 'OPEN',
              'roots, cases, strengthened, steps, least, refinements, calls',totals(results[n]))
    return accepted

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    report(verify(HOME))
