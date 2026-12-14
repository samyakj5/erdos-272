"""Verify k=4 interval coverage and provenance. No native binaries are invoked.

Run 'python3 -IBu verify.py --write' to explicitly re-index the original
private tree, or 'python3 -IBu verify.py' to compare it to the saved index.
"""
from pathlib import Path
import sys,ast,csv,io,hashlib
from collections import defaultdict,Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
from low import *
import geometry as geom
if not __debug__:raise RuntimeError('enable assertions')

def weighted(ss):
    ss.source(HERE/'weighted.py',HERE/'longroot.py')
    check((HERE/'longroot.log').read_text().splitlines()==['root 10 1 0 3','root 11 2 0 3'],'longroot')
    ss.run('longroot',HERE,'python3 -IBu longroot.py',HERE/'longroot.log')
    wanted={(n,h,j)for h,lo in [(11,52),(12,61)]for n in range(lo,70)for j in [0,1]}
    received={}
    for suffix in ('a','b','c'):
        path=HERE/f'weighted_{suffix}.log'
        for line in path.read_text().splitlines():
            if suffix=='a' and (line.startswith('MISS 53 11 0 ')or line.startswith('RESULT 53 11 0 ')):continue
            status,n,h,j,x,b,cnt=line.split()
            n,h,j,x,b,cnt=map(int,(n,h,j,x,b,cnt))
            assert status=='RESULT' and x>0 and b==0 and n*((n+1)//2)<=cnt<=46*n*((n+1)//2)
            assert (n,h,j) in wanted and (n,h,j)not in received
            received[n,h,j]=path
            ss.run('weighted',HERE,f'python3 -IBu weighted.py {n}:{n}:{h}:{j}',path)
    check(received.keys()==wanted,'weighted cases',sorted(wanted-received.keys()))
    for n,h,_ in sorted(wanted):
        for j in (1,2,3):ss.assign(n,h,j,'weighted')

def prices(ss):
    v=(HERE/'prices.log').read_text().strip()
    check(v=='Checked 392 4','prices',v)
    for f in (A/'tab4259.log',geom.F/'tab51.log'):
        g=geom.E/rel(f)
        assert f.read_bytes()==g.read_bytes()
        ss.source(f,g)
    ss.source(HERE/'prices.py')
    ss.run('prices',HERE,'python3 -IBu prices.py',HERE/'prices.log')

def high(ss):
    # The companion ledger is a separate deliverable, and is checked here only by scope.
    receipt=D/'highledger.log'
    final=receipt.read_text().splitlines()[-1]
    check(re.fullmatch(r'Covered [1-9][0-9]* triples \(n,k,h\), no missing\. Coverage of retained outputs only\.',final),'highledger',final)
    ss.extra.add(hfile(receipt))
    for a,b,H in ((70,149,11),(150,209,12),(210,257,13),(258,299,16)):
        for n in range(a,b+1):
            for h in range(H,n):
                for j in (1,2,3):ss.assign(n,h,j,'lg:high' if h<=n//2+1 else 'prop:pairs-pre')

def secondary(ss):
    ss.note(HERE/'README.md')
    ss.source(*(HERE/f for f in ('verify.py','geometry.py','low.py','replay_center.py','pack.py','smoke.py','splitramp.py','replay.py','portable.py')))
    for d in (geom.F,geom.O,geom.G):ss.source(d.parent/"pairs/medium-steps.log")
    for d in (geom.F,geom.G):ss.source(d.parent/"structure/boostwide.tab")
    # Geometry accelerator wrappers have C++ sources of the corresponding name.
    for f in sorted(ss.files):
        if f.suffix!='.py' or 'CDLL' not in f.read_text():continue
        if not (f.is_relative_to(geom.S) or f.is_relative_to(geom.O) or
                f.is_relative_to(geom.F) or f.is_relative_to(geom.E) or
                f.parent in (D.parent,A,I,D)):continue
        if f.stem.startswith(('wing','beam','span','pier','onion','accel_')):continue
        p=f.with_suffix('.cpp')
        if not p.is_file():raise ValueError(('native module',f))
        ss.source(p)
        ss.build.add((rel(f.parent),f'c++ -std=c++17 -O3 -fPIC -shared {p.name} -o lib{p.stem}.so'))
    # Recorded macOS runs also load these two optional accelerators.
    for d in (geom.S,geom.O,geom.F,D):
        ss.source(d/'sharp.cpp',d/'corr.cpp')
    for f in sorted(ss.files):
        if f.suffix!='.sh':continue
        for name in sorted(set(re.findall(r'([A-Za-z_0-9]+\.cpp)\b',f.read_text()))):
            ss.source(f.parent/name)
    for f in (A/'balcony-summary.md',A/'balcony.md',A/'shoal.md',A/'slots4.md',
              A/'four120.md',A/'onepair.md',Q/'registration.md',Q/'hullhit.md',
              geom.F/'cloud56.md',I/'masonry.md',I/'keystone.md',I/'lockcover.md'):
        ss.note(f)
    for name in ('bridge305','dual314','dual318','turn358','range262','span258','span270',
                 'span284','span288','span295','pier225','pier234','match241','match243','match245'):
        ss.note(A/(name+'.md'))
    for f in sorted(Q.glob('*/README.md')):
        if f.parent.name in largeledger.sources:ss.note(f)
    for f in sorted(A.glob('wing*.md')):
        if f.stem[4:].isdigit()and 305<=int(f.stem[4:])<=428:ss.note(f)

def pivots(ss):
    groups=defaultdict(list)
    for mode,n,h,c,p,src,f in ss.piv:
        groups[mode,n,h,src,f,c].append(p)
    for (mode,n,h,src,f,c),ports in sorted(groups.items()):
        for a,b in intervals(ports):yield (mode,n,h,c,a,b,src,f)
def ranges(ss):
    for n in range(22,300):
        for j in (1,2,3):
            for tag,values in groupby(range(4,n),lambda h:ss.cells[n,h,j]):
                q=list(values)
                yield n,j,q[0],q[-1],tag

def plan(ss):
    keyed=defaultdict(set)
    for tag,d,cmd,rec in ss.actions:keyed[tag,d,cmd].add(rec)
    for i,(tag,d,cmd)in enumerate(sorted(keyed),1):
        yield i,tag,d,cmd,'|'.join(sorted(keyed[tag,d,cmd]))
def writeout(write,ss):
    def keep(name,data):
        path=HERE/name
        if write:path.write_bytes(data)
        else:check(path.read_bytes()==data,'manifest mismatch',name)
    def tab(name,head,rows):
        s=io.StringIO(); w=csv.writer(s,delimiter='\t',lineterminator='\n')
        w.writerow(head.split());w.writerows(rows)
        keep(name,s.getvalue().encode())
    def hashes(name,s):
        names=sorted(set(s))
        data=''.join(sha(ROOT/f)+'  '+f+'\n' for f in names)
        keep(name,data.encode())
        print(name,len(names),hashlib.sha256(data.encode()).hexdigest())
    tab('pivots.tsv','mode n h c from to driver receipt',pivots(ss))
    tab('arm.tsv','case n outer arm version checks receipt',sorted(ss.arms))
    tab('axes.tsv','version n o arm_from arm_to groups receipt',sorted(ss.axis))
    tab('ranges.tsv','n case h_from h_to source',ranges(ss))
    tab('build.tsv','directory command',sorted(ss.build))
    tab('runs.tsv','id family directory command receipts',plan(ss))
    hashes('sources.sha256',map(rel,ss.files))
    hashes('notes.sha256',map(rel,ss.docs))
    hashes('receipts.sha256',ss.extra|{item[-1]for item in ss.actions})
    hashes('tables.sha256',map(lambda z:rel(HERE/z),['pivots.tsv','arm.tsv','axes.tsv','ranges.tsv','build.tsv','runs.tsv']))

def main(write=False):
    ss=Packet()
    for act in (ss.axes,ss.wing,ss.onion,ss.ramp,ss.centers,ss.upper,ss.short):
        act()
        print(act.__name__,len(ss.cells),flush=True)
    weighted(ss)
    prices(ss)
    drivers,stats=geom.middle(ss);geom.deps(ss,drivers)
    print('middle',len(drivers),stats['boxes'],flush=True)
    print('common',geom.common(ss)['boxes'],flush=True)
    direct=len(ss.cells)
    high(ss)
    check(not ss.needed(22,299),'uncovered',len(ss.needed(22,299)),sorted(ss.needed(22,299))[:10])
    secondary(ss)
    print('cells',len(ss.cells),'from local receipts',direct,'depending on lg:high and prop:pairs-pre',len(ss.cells)-direct)
    print('center records',len(ss.piv),'arm records',len(ss.arms),'axis tasks',len(ss.axis))
    print('source counts',sorted(Counter(ss.cells.values()).items()))
    writeout(write,ss)
    print('PASS n=22..299 k=4, conditional on companions lg:high and prop:pairs-pre for upper h at n>=70')
if __name__=='__main__':
    assert sys.argv[1:] in ([],['--write'])
    main('--write'in sys.argv)
