"""Validate the finite interval-subdivision evidence for the middle boards.

Commands are generated for a Linux host, in a copy preserving this tree.
All paths in the packet are relative to work/erdos-272.
"""
from pathlib import Path
import sys,ast,re
from functools import cache
from collections import Counter,defaultdict
sys.path.insert(0,str(Path(__file__).resolve().parent))
from low import *
F=I/'next279/fjord/algebra'
E=I/'evo01'
G=E/'independent/next279/fjord/algebra'
O=I/'next279/shoal/algebra'
S=I/'side42b'
FAST={'flank','reactor','accel_corr','accel_sharp','atlas'}
def resolver(file):
    aero=file.is_relative_to(G)
    base=G if aero else F
    local=E if aero else ROOT
    overlay=S if aero else D if file.stem in ('fern77','fern78','fern79') else None
    aids=local/'agents'
    roots=(base,base.parent/'pairs',base.parent/'pairs/common',base.parent/'structure',aids/'structure',
           aids/'algebra',aids/'algebra/check60',aids/'algebra/check42',local/'independent')
    return roots,overlay

@cache
def imports(file):
    tree=ast.parse(file.read_text())
    names=set()
    for node in ast.walk(tree):
        if isinstance(node,ast.Import):names.update(x.name.split('.')[0]for x in node.names)
        if isinstance(node,ast.ImportFrom):names.add(node.module.split('.')[0])
    ignore={'fastjoint','pytest','numpy','scipy','matplotlib','pulp'}
    return names-set(sys.stdlib_module_names)-ignore

@cache
def closure(file,roots,overlay):
    queue=[file];seen=set();unknown=set()
    while queue:
        item=queue.pop()
        if item in seen:continue
        seen.add(item)
        for nm in imports(item):
            dirs=(overlay,)if nm in FAST and overlay else roots
            for d in dirs:
                z=d/(nm+'.py')
                if z.is_file():
                    queue.append(z);break
            else:unknown.add(nm)
    return seen,unknown

def parser(n,h,j,line):
    m=re.fullmatch(f'PASS {n} {n} 4 {h} {h} {j} '+r'(\d+) [\d.]+ (\{.*\})',line)
    if not m:return None
    b=int(m[1]);D=ast.literal_eval(m[2])
    check(type(D)==dict and all(type(k)==str and type(v)==int and v>=0 for k,v in D.items()),line)
    check(b==D.get('boxes',0) and 2*b==sum(D.values()),line)
    return b,D

def driver(n,h,j,file):
    folder,name=file.parent.name,file.name
    if file.is_relative_to(R):
        v={'fernA':'80g','fernB':'80g','fernC':'80g','fernG':81,'fernP':83,
           'fernU':86,'fernW':87,'fernH2':88,'fernL2':89,'fernM2':90}
        assert 5<=h<=10 and name==f'{n}:{h}{j}.log' and folder in v
        return G/f'fern{v[folder]}.py'
    m=re.match(r'^(balcony\d+|sweep144|cover144)-',name)
    if m:
        assert h==4 and (j==1 or not name.startswith('balcony')or int(m[1][7:])>=87)
        return A/(m[1]+'.py')
    if name.startswith('rail102'):
        assert h>4 and j==2 and n in (61,62)
        return A/'railing102.py'
    if name=='q60.log':return F/'probe44.py'
    if name.startswith('ripple48'):return F/'ripple48.py'
    m=re.match(r'^(fern\d+)(g)?',name)
    assert m,name
    if m[2]:return G/(m[1]+'g.py')
    return F/(m[1]+'.py')

def deps(ss,files):
    for p in sorted(files):
        seen,unknown=closure(p,*resolver(p))
        assert not unknown,(p.name,sorted(unknown))
        ss.source(*seen)

def split(ss,n,h,j,b,f):
    assert (n,h,j,b)==(61,4,1,6655)
    first=A/'sweep123-61-41.log'
    lines=first.read_text().splitlines()
    pat=r"FAIL 61 4 4 1 6655 \('leaves', 15\) [\d.]+ (\{.*\})"
    m=re.fullmatch(pat,lines[-1])
    check(m,'unexpected leaf count',first)
    stats=ast.literal_eval(m[1])
    assert stats['boxes']==b and stats['unresolved']==15 and sum(stats.values())==2*b
    leaves=[tuple(map(int,x.split()[1:7]))for x in lines if x.startswith('leaf ')]
    assert len(leaves)==len(set(leaves))==15
    assert all(r[0]==61 and r[-1]==1 for r in leaves)
    pat=r"PASS 61 61 4 4 4 1 6655 15 [\d.]+ \{'balcony144': 15\} sweep123-61-41.log"
    check(re.fullmatch(pat,f.read_text().strip()),'unresolved leaves',f)
    ss.run('split61',A,'python3 -Bu sweep123.py --simple --boost --gap 61 4 41',first)
    ss.run('close61',A,'python3 -Bu cover144.py sweep123-61-41.log --simple --boost --gap',f)

def middle(ss):
    keys=set();files=set();counts=Counter()
    for line in (HERE/'boxes.tsv').read_text().splitlines():
        n,h,j,b,f=line.split('\t')
        n,h,j,b=map(int,(n,h,j,b));f=ROOT/f
        assert n in range(48,70) and h in range(4,11) and 1<=j<=3
        check((n,h,j)not in keys,n,h,j,'duplicate');keys.add((n,h,j))
        if (n,h,j)in ss.cells:continue
        path=driver(n,h,j,f)
        assert path.is_file(),path
        files.add(path)
        if path.stem=='cover144':
            split(ss,n,h,j,b,f);files.add(A/'sweep123.py')
        else:
            lines=[parser(n,h,j,x) for x in f.read_text().splitlines() if x.startswith('PASS ')]
            matches=[stats for stats in lines if stats and stats[0]==b]
            check(matches,'no pass',n,h,j,hfile(f))
            counts.update(matches[0][1])
            cmd=f'python3 -Bu {path.name} --simple --boost --gap {n} 4 {h}{j}'
            ss.run(path.stem,path.parent,cmd,f)
        ss.assign(n,h,j,path.stem)
    ss.source(HERE/'boxes.tsv')
    return files,counts

def common(ss):
    tool=HERE/'common.py'
    ss.source(tool)
    modules=set()
    totals=Counter()
    for n in range(70,182):
        hmax=10 if n<150 else 11
        f=HERE/f'recheck{n}.log'
        lines=f.read_text().splitlines()
        cases=[(h,j)for h in range(4,hmax+1)for j in (1,2,3)]
        boxes=0
        for (h,j),line in zip(cases,lines):
            obj=parser(n,h,j,line)
            check(obj,'common',n,h,j,line)
            b,Dct=obj;boxes+=b;totals.update(Dct)
            ss.assign(n,h,j,'common')
        assert len(lines) in (len(cases)+1,len(cases)+2)
        if len(lines)==len(cases)+1:
            pat=f'Sweep {n} {n} 4 10 21 21 0 '+r'[\d.]+'
            assert hmax==10 and re.fullmatch(pat,lines[-1]),f
        else:
            pat=f'common {n} {hmax} 0 {boxes} '+r'[\d.]+'
            assert re.fullmatch(pat,lines[-2])and lines[-1].startswith('imports '),f
            modules.update(lines[-1].split()[1:])
        ss.run('common',HERE,f'python3 -IBu common.py {n}:{n}:{hmax}',f)
    for module in sorted(modules):
        file,=O.parent.glob('*/'+module+'.py')
        ss.source(file)
    return totals

if __name__=='__main__':
    p=Packet()
    common(p)
    ff,t=middle(p)
    print('Files',*sorted(x.name for x in ff))
    deps(p,ff)
    print('Total',len(p.files))
    for f in sorted(p.files):
        if 'CDLL' in f.read_text():print('native',rel(f))
