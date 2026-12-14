"""Read recorded arithmetic. No native libraries, search replay or build."""
import argparse
from ast import literal_eval
from collections import Counter
from hashlib import sha256
from math import comb, isfinite
from pathlib import Path
import re
import runpy
import subprocess
import sys

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
ROOT=Path(__file__).resolve().parent
BANDS=((35,35,(18,8089,1044,0,0,0,6)),(36,51,(352,164508,13103,205,37,35,11)),
       (52,53,(53,14897,954,12,3,3,0)))


def keys(first,last):
    return [(n,p) for n in range(first,last+1) for p in range((n+1)//2)]


def verify_hashes():
    paths={}
    for line in (ROOT/'SHA256SUMS').read_text().splitlines():
        digest,name=line.split('  ')
        path=ROOT/name
        assert path.resolve(strict=True)==path and path.is_relative_to(ROOT) and name not in paths
        assert sha256(path.read_bytes()).hexdigest()==digest,name
        paths[name]=path
    print('Verified',len(paths),'file digests')
    return paths


def bill(n,x,parts):
    assert isinstance(x,tuple) and len(x)==15 and all(type(i) is int and i>=0 for i in x)
    terms=parts(n,x)
    beta=max(x[13]+2*(n+7),x[14]+2*(n+6),
             *(terms[i] for i in (41,42,43,51,52,53,54,62,63,64)))
    return (x[0]+beta)//2,beta


def counters(text):
    body,elapsed=text.rsplit(' ',1)
    assert isfinite(float(elapsed)) and float(elapsed)>=0
    values=literal_eval(body)
    assert isinstance(values,dict)
    assert set(values)<=set('cert cover flare2 flare3 flareok skip split step trials wing winstep'.split())
    assert all(type(i) is int and i>=0 for i in values.values())
    return Counter(values)


def split(path,n,p,parts):
    lines=path.read_text().splitlines()
    key=f'{n} 10 {p} '
    crt=lines[0].startswith('CRT ')
    if crt:
        assert lines[0].startswith('CRT '+key)
        goal,actual=map(int,lines.pop(0).split()[4:])
        assert 0<actual<=goal
    assert lines[0].startswith('base '+key)
    base,b,slack,x=lines[0][len(key)+5:].split(' ',3)
    B=comb(n,2)+(n+3)//4
    x=literal_eval(x)
    computed,beta=bill(n,x,parts)
    assert int(base)==computed==B-int(slack)<=B==int(b)
    if crt:
        assert x[0]==actual and goal==2*B+1-beta
    previous=Counter()
    for j,line in enumerate(lines[1:-1],1):
        assert line.startswith('trial '+key)
        fields=line.split(' ',13)
        a,A,t,T,s,q,lo,z,next_s=map(int,fields[4:13])
        assert 1<=a<=A<=p+1 and 1<=t<=T<=n-p and s>=1 and 0<=lo<=z<=q==A*T-s
        assert z<=min((A-1)*(T-1),q-min(a,5)-min(t,5)+1)
        x,rest=fields[13].split(') ',1)
        assert next_s==B+1-bill(n,literal_eval(x+')'),parts)[0]
        current=counters(rest)
        assert current['trials']==100*j and not previous-current
        previous=current
    assert lines[-1].startswith('PASS '+key)
    total=counters(lines[-1][len(key)+5:])
    assert not previous-total and len(lines)==2+total['trials']//100
    assert total['winstep']<=total['wing'] and total['flareok']<=total['flare2']+total['flare3']
    total['crt']=int(crt)
    return total


def centrals(paths):
    header='Size 6 core 4 supports 42 completions checked 28 14'
    for n,roots,total in [(39,20,341),(42,42,7175)]:
        rows=paths[f'receipts/central{n}.log'].read_text().splitlines()
        assert len(rows)==roots+2 and rows[0]==header
        count=0
        margins=[]
        for c,row in enumerate(rows[1:-1]):
            pattern=(rf'root {c} six ([0-9]+) extents 400 leaves ([0-9]+) least ([0-9]+)' if n==39 else
                     rf'root {c} six ([0-9]+) reserve4 756 cases 124 steps ([0-9]+) extra 0 least terminal ([0-9]+)')
            matched=re.fullmatch(pattern,row)
            assert matched,row
            r,k,v=map(int,matched.groups())
            assert min(r,k,v)>0
            count+=k
            margins.append(v)
        assert min(margins)==1 and count==total
        if n==39:
            assert rows[-1]=='PASS 39 7 7 19 6 reflected 20 extents 8000 leaves 341 least 1'
        else:
            assert rows[-1]=='PASS 42 7 7 20 6 roots 42 cases 5208 steps 7175 extra 0 least terminal 1'
        print(rows[-1])


def check(paths):
    short=runpy.run_path(str(paths['checkshort6.py']))
    short['audit'](None,34,lambda n,p:paths[f'receipts/short/{n}_{p}.log'])
    parts=runpy.run_path(str(paths['six/project487.py']))['parts']
    for lo,hi,expected in BANDS:
        tasks=keys(lo,hi)
        sums=Counter()
        for n,p in tasks:
            sums.update(split(paths[f'receipts/split/{n}_{p}.log'],n,p,parts))
        observed=(len(tasks),sums['trials'],sums['cover'],sums['wing'],
                  sums['flare2']+sums['flare3'],sums['flareok'],sums['crt'])
        assert observed==expected,(lo,hi,observed)
        print('Short or split',lo,hi,observed)
    rank=paths['receipts/rank.log']
    subprocess.run([sys.executable,'-IB',paths['rank/checklogs.py'],rank,paths['receipts/direct.log']],check=True)
    cells={}
    flows={}
    for row in rank.read_text().splitlines():
        if row.startswith('tested '):
            _,n,p,_,cnt,_,uses=row.split()
            key=int(n),int(p)
            assert key not in cells
            cells[key]=int(cnt)
            if int(uses):
                flows[key]=int(uses)
    assert set(cells)==set(keys(35,53)) and sum(cells.values())==583
    assert sum((v+1)//2 for v in cells.values())==503
    assert flows=={(53,26):46,(53,25):18,(53,24):11}
    centrals(paths)
    assert paths['receipts/central39-counter.log'].read_text().splitlines()==[
        'PASS direct trace graph 5628 rows 11001078 undirected edges']
    assert paths['receipts/central42-audit.log'].read_text().splitlines()==[
        'PASS log 42 roots, 124 cases per root, 7175 steps, least terminal 1',
        'PASS direct progressions for 1722 ordered anchor pairs at sizes 3, 4, 5',
        'PASS direct traces 6967 vertices 16716780 edges and exact deficits through all roots',
        'PASS individually constrained ordinary DP 19362 cells over 42 roots']
    print('PASS arithmetic checks on the recorded diagnostics')


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',type=Path,help='read rerun records in the named directory')
    args=parser.parse_args()
    paths=verify_hashes()
    if args.fresh:
        for key in paths:
            if key.startswith('receipts/'):
                paths[key]=args.fresh/key.removeprefix('receipts/')
    check(paths)
