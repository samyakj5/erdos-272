"""Strict root partition for the 45-position, zero-based pivot 19 certificate."""
from hashlib import sha256
from pathlib import Path
import argparse,re

if not __debug__:raise RuntimeError('Enable assertions')
ROOT=Path(__file__).resolve().parent
KEY=(45,7,8,19,6)
PREFIX='extend45p19'
REPAIR='fix45p19'
SOURCES={
 PREFIX:'8184d909a92ac05a9556827d4922c9b9b74a85d8181699f69abcfa6d16cfcaf5',
 REPAIR:'729f9d20bb183c63f7dd0b6c84d7cd28616f4ceeefc7b5b1e789ed5a8d6f6fa1'}
LOGS={
 PREFIX:'22466526bcccc5583d643a357754be40124a1f785775bb79b5c9023e9b997bde',
 REPAIR:'fa0170b7b61bfcc46b0df5bba73596786b8407a433e0b69f55e81aa74f8d2aca'}
GEN='491e081842fe97b300fda9d6c08f69fe7f308ee0bdbe98d419d1cb22bd439204'
SHAPES='e4da6b29e6cd5939e08608e75b1c5b5c5398bcee9c12170d6dc08bb8663c7717'
PENT='16d6b4d29c770d424b6c24e500eabaa978698d6860a739b666af45a3846bfc45'
HEADER=['Size 6 core 4 supports 42 completions checked 28 14','shapes 45 19 8283']
STALLED='45 19 42 all -1 756 18794 12453'
EXPECTED={PREFIX:(42,5586,1105,21583,1),REPAIR:(3,399,67,1884,1)}
UNION=(45,5985,1172,23467,1)

def digest(data):
    return sha256(data).hexdigest()

def source_pins(first,second):
    maps=[]
    for tag,data in [(PREFIX,first),(REPAIR,second)]:
        assert digest(data)==SOURCES[tag],tag
        latest={}
        for row in data.decode('ascii').splitlines():
            h,name=row.split('  ')
            assert not Path(name).is_absolute() and '..' not in Path(name).parts and name not in latest
            latest[name]=h
        maps.append(latest)
    A,B=maps
    assert set(A)-set(B)=={'review3/extend45/'+s for s in ('extend45.py','conditional45.py')}
    assert set(B)-set(A)=={'review3/extendAll/'+s for s in ('extendAll.py','phases.py','close.py')}
    common=set(A)&set(B)
    assert len(common)==18 and all(A[s]==B[s] for s in common)
    return dict(A,**B)

def prior(data,rc,fresh=False):
    assert rc==b'0\n'
    if not fresh:assert digest(data)==PENT
    rows=data.decode('ascii').splitlines()
    assert len(rows)==44 and rows.count(HEADER[0])==1 and re.fullmatch(r'Verified 42 [0-9.]+',rows[-1])
    items={}
    for row in rows[:-1]:
        if row==HEADER[0]:continue
        match=re.fullmatch(r'PASS (\d+) (\d+) \((\d+), (\d+)\) [0-9.]+',row)
        assert match
        n,h,b,t=map(int,match.groups())
        assert n not in items and b>0
        items[n]=h,b,t
    assert set(items)==set(range(18,60)) and items[45]==(8,4356,0)
    margin=items[45][1]-(69*(45+7)+20*(21-6))
    assert margin==468
    return margin

def summarize(data):
    return (len(data),sum(v[0] for v in data.values()),sum(v[1] for v in data.values()),
            sum(v[2] for v in data.values()),min(v[3] for v in data.values()))

def records(lines,roots):
    assert len(lines)==len(roots)
    completed={}
    for line,c in zip(lines,roots):
        fields=re.fullmatch(r'root 45 19 (\d+) cases (\d+) strengthened (\d+) steps (\d+) least (\d+)',line)
        assert fields,line
        x,total,extra,steps,least=map(int,fields.groups())
        assert x==c and x not in completed and total==1+3*44 and 0<=extra<=total
        assert steps>=total+extra and 0<least<10**9
        completed[x]=(total,extra,steps,least)
    return completed

def segment(tag,data,rc,explicit=False):
    lines=data.decode('ascii').splitlines()
    assert lines[:2]==HEADER
    if tag==PREFIX:
        # Original full invocation stops at the first failed alternative
        # of root 42. The last complete root is 41.
        assert len(lines)==45
        if explicit:
            assert rc==b'0\n'
            assert lines[-1]=='PARTIAL extend45 45 7 8 19 6 '+str(list(range(42)))
            # Compare only completed lines with the historical prefix.
            assert digest(('\n'.join(lines[:-1])+'\n').encode('ascii'))=='e52c810a7bfeac3d39ef89ab83cc3dcfb4a03cab55da488e5e6faac52d7afc8d'
        else:
            assert rc==b'2\n' and lines[-1]=='OPEN '+STALLED
        completed=records(lines[2:-1],range(42))
    else:
        assert tag==REPAIR and not explicit and len(lines)==8 and rc==b'0\n'
        assert lines[2]=='refine '+STALLED and lines[3]=='closed by last row 65 margin 1'
        assert lines[-1]=='PARTIAL extendAll 45 7 8 19 6 [42, 43, 44]'
        completed=records(lines[4:-1],range(42,45))
        assert completed[42]==(133,23,642,1)
    assert summarize(completed)==EXPECTED[tag]
    if not explicit:assert digest(data)==LOGS[tag]
    return completed

def union(first,second):
    assert set(first)==set(range(42)) and set(second)==set(range(42,45))
    assert first.keys().isdisjoint(second.keys())
    completed={**first,**second}
    assert set(completed)==set(range(45)) and summarize(completed)==UNION
    return completed

def verify(root):
    receipts=root/'receipts'
    def item(tag,suffix):
        return (receipts/(tag+'.'+suffix)).read_bytes()
    pins=source_pins(item(PREFIX,'sha256'),item(REPAIR,'sha256'))
    for f,h in pins.items():assert digest((root/f).read_bytes())==h,f
    assert digest((root/'rank'/'shape_check.cpp').read_bytes())==GEN
    assert pins['independent-shapes.txt']==SHAPES
    h8=prior(item('penthouse5','log'),item('penthouse5','exit'))
    completed=union(*(segment(tag,item(tag,'log'),item(tag,'exit')) for tag in (PREFIX,REPAIR)))
    return completed,h8

def combine(ordinary,earlier,completed,h8):
    assert summarize(completed)==UNION and set(completed)==set(range(45)) and h8==468
    assert KEY not in earlier
    return ordinary|earlier|{KEY}

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    args=p.parse_args()
    completed,h8=verify(ROOT)
    print('Historical prefix exit 2, completed roots 0..41 only')
    print('Repair exit 0, completed roots 42..44 only')
    print('Joint roots, cases, strengthened, steps, terminal minimum',summarize(completed))
    print('Height-eight margin at least',h8)
    print('One alternative certificate for 45:7:8:19:6. No ledger total inferred.')
