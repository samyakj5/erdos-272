"""Fast index, schedule and receipt audit. Optional fresh calculation on Linux."""
import argparse
from collections import Counter
from hashlib import sha256
import json,os,runpy,subprocess,sys
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
BASE=Path(__file__).resolve().parent
SEL=[5,6,7,8,9,*range(18,26),27,28,29,*range(31,57)]

def expected(tag):
    for n in range(42,150):
        top=7 if n<=50 else 8 if n<=59 else 10
        for k in range(7,top+1):
            if k==8 and n<=65 or k>=9 and n<=90: continue
            if (k>=9)!=(tag=='nine'): continue
            for h in range(k,top+1):
                for j in range(1,4):yield n,k,10*h+j

def records(src,tag):
    planned=src['agents/algebra/check42/'+tag+'plan.txt'].read_text().splitlines()
    prefix=src['index/'+tag+'-passed.log']
    logs=json.loads(src['index/'+tag+'-logs.json'].read_text())
    digests=json.loads(src['index/'+tag+'-hashes.json'].read_text())
    rows=prefix.read_text().splitlines()
    seen=Counter()
    assert len(rows)==len(planned)==len(logs)==len(digests)==(499 if tag=='core' else 296)
    boxes=0
    for i,(plan,row) in enumerate(zip(planned,rows,strict=True),1):
        flag,ix,n,k,cells,z=row.split()
        assert flag=='PASS' and ix==str(i) and int(z)>0
        fields=plan.split()
        if tag=='core':
            assert fields[:3]==[n,k,cells]
            path='agents/algebra/'+fields[3]
        else:
            assert fields[:4]==[ix,n,k,cells]
            assert fields[4] in ('structure','vault')
            path=('agents/structure/' if fields[4]=='structure' else 'independent/next279/vault/algebra/')+fields[5]
        assert src[path].is_file()
        jobs=cells.split(',')
        seen.update((int(n),int(k),int(t))for t in jobs)
        b=logs[ix].encode()
        assert sha256(b).hexdigest()==digests[ix]
        assert b.decode().splitlines()==[row,f'Recomputed 1 invocations covering {len(jobs)} choices']
        boxes+=int(z)
    assert seen==Counter(expected(tag)),tag
    print('Archived',tag,len(rows),'invocations',len(seen),'alternatives',boxes,'boxes counted by the driver')
    return rows,len(seen)

def audit(src):
    for line in src['SHA256SUMS'].read_text().splitlines():
        digest,name=line.split('  ')
        assert sha256(src[name].read_bytes()).hexdigest()==digest,name
    rows={tag:records(src,tag) for tag in ['core','nine']}
    prices=src['prices.txt'].read_text().splitlines()
    assert [int(x.split()[1]) for x in prices]==SEL
    assert all(x.startswith('PASS ') for x in prices)
    for x in prices:
        _,i,s,*r=x.split()
        prefix='agents/structure/' if 18<=int(i)<=24 else 'agents/algebra/'
        assert (prefix+s) in src,s
    assert 'CHECKED 55 0' in prices[SEL.index(27)] and 'CHECKED 47 0' in prices[SEL.index(28)]
    assert 'PASS 69 125 5 34 0' in prices[SEL.index(29)]
    return rows

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--fresh',type=Path,help="New destination for a full serial source replay")
    args=p.parse_args()
    src={name:BASE/name for name in [line.split('  ')[1] for line in (BASE/'SHA256SUMS').read_text().splitlines()]}
    src['SHA256SUMS']=BASE/'SHA256SUMS'
    rows=audit(src)
    # Read plan-only functions. Neither plan runs an arithmetic solver.
    check=BASE/'agents/algebra/check42'
    for tag in ('core','nine'):
        api=runpy.run_path(str(check/(tag+'play.py')))
        schedule=api['plan']()
        if tag=='nine':
            text=[' '.join([str(i),str(n),str(k),','.join(map(str,b)),
                           'structure' if d==api['S'] else 'vault',*cmd])
                  for i,n,k,b,d,cmd in schedule]
            assert text==(check/'nineplan.txt').read_text().splitlines()
        print(tag,'source plan',len(schedule))
    if args.fresh is None:return
    if sys.platform!='linux' or sys.maxsize<=2**32: raise RuntimeError('64-bit Linux required')
    import shutil
    out=args.fresh.resolve()
    out.mkdir(parents=True,exist_ok=False)
    for name,path in src.items():
        dest=out/name
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(path,dest)
        assert path.read_bytes()==dest.read_bytes()
    env={k:v for k,v in os.environ.items() if not k.startswith('PYTHON') and k!='SHOW_REPLAY'}
    env.update(PYTHONDONTWRITEBYTECODE='1',PYTHONNOUSERSITE='1',PYTHONSAFEPATH='1')
    # coreexec supplies explicit paths. The plain and structure jobs historically
    # use the ordinary script-directory import convention.
    env.pop('PYTHONSAFEPATH',None)
    def run(name,argv):
        log=out/(name+'.pending')
        with log.open('xb') as h:
            subprocess.run(argv,cwd=out/'agents/algebra',env=env,stdout=h,check=True)
        return log
    for tag in ('core','nine'):
        b=run(tag+'build',['bash','check42/'+tag+'build.sh'])
        b.rename(b.with_suffix('.log'))
    py=[sys.executable,'-Bu']
    pr=run('prices',[*py,'check42/priceplay.py','--rerun','--line',*map(str,SEL)])
    lines=pr.read_text().splitlines()
    assert lines[-1]==f'Regenerated {len(SEL)} tests'
    assert [s.split()[:3] for s in lines[:-1]]==[s.split()[:3] for s in src['prices.txt'].read_text().splitlines()]
    pr.rename(pr.with_suffix('.log'))
    for tag,(prior,cnt) in rows.items():
        fresh=run(tag,[*py,'check42/'+tag+'play.py','--rerun'])
        footer=f'Recomputed {len(prior)} invocations covering {cnt} choices'
        assert fresh.read_text().splitlines()==prior+[footer],tag
        fresh.rename(fresh.with_suffix('.log'))
    print('Both plans and all selected arithmetic checks reproduced')

if __name__=='__main__': main()
