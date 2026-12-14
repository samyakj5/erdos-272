"""Audit or rerun size-five pivot calculations and check the endpoint assignment."""
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import argparse
import ast
import subprocess
import sys

if not __debug__:
    raise SystemExit('Enable assertions')
home = Path(__file__).resolve().parent
sys.path.insert(0, str(home))
import checkstack5


def readmod(name,key):
    spec = spec_from_file_location(name,home/key)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def complementary():
    for n in range(25,37):
        yield 'smallFiveB',str(n),'sweep411.py' if n==36 else 'sweep429.py'
    for n in range(36,50):
        for p in range((n+1)//2):
            yield 'twinFiveB',f'{n}:5:{p}','soft437.py'
    for n in range(37,50):
        H = 7 if n==41 or n>=43 else 6
        for p in range((n+1)//2):
            yield 'plainFiveB',f'{n}:{H}:{p}','soft427.py'
    for n in (40,42):
        for p in range((n+1)//2):
            yield 'plainFiveC',f'{n}:7:{p}','soft427.py'


def entries(selected):
    for tag,task in selected:
        yield tag,task,'five' if tag=='freshFiveA' else 'willow5','verify.py'
    for tag,task,file in complementary():
        yield tag,task,'fiveb',file


def audit_complement(results):
    reader = readmod('fiveb_audit','fiveb/checklogs.py')
    totals = Counter()
    keys = set()
    for tag,task,_ in complementary():
        assert (tag,task) not in keys
        keys.add((tag,task))
        path = results/tag/(task+'.log')
        totals[tag] += (reader.small(path,int(task)) if tag=='smallFiveB' else
                        reader.audit(path,*map(int,task.split(':'))))
    assert Counter(t for t,_ in keys)==dict(smallFiveB=12,twinFiveB=301,plainFiveB=283,plainFiveC=41)
    assert totals==dict(smallFiveB=186,twinFiveB=37696,plainFiveB=48516,plainFiveC=9344)
    print('Complementary cases, small pivots and remaining trial counts',dict(totals))


def strata(p):
    spans=[(5,18,29),(6,30,30),(7,31,39),(8,40,49),(9,50,59)]
    log=[s for s in p.read_text().splitlines()if s.startswith('PASS ')]
    got=[]
    for l in log:
        _,n,H,d=l.split(' ',3)
        margin,count=ast.literal_eval(d.rsplit(' ',1)[0]);assert margin>0 and count>=0
        got.append((int(H),int(n)))
    assert got==[(H,n)for H,a,b in spans for n in range(a,b+1)]
    print('Penthouse',len(got),'boundary tests')
    def route(n,h,kind):
        if n<=30 and h!=5:raise ValueError('Small higher thresholds are verified separately')
        if h>=(7 if n<=33 else 8 if n<=42 else 9 if n<=52 else 10):
            return 'portico'
        if n>=50:
            if kind==0:return 'B/D'
            if h==9:return 'penthouse'
            return 'A'
        if kind==0:return 'willow/initial' if h==5 else 'L'
        if n<=35:return 'smallFiveB'
        if kind==1:
            assert h==5
            return 'twinFiveB'
        if n==36:return 'smallFiveB'
        if h>=(7 if n<=39 else 8):return 'penthouse'
        if n in (40,42):return 'plainFiveC'
        return 'plainFiveB'
    tally=Counter()
    for n in range(25,60):
        for h in ([5] if n<=30 else range(5,n)):
            # 0 = short or split. 1 = unsplit meeting of size 2 or 3.
            # 2 = all five-member intersections have size 1 or 4.
            for kind in ([0,1,2] if h==5 else [0,2]):
                tally[route(n,h,kind)]+=1
    print("Distinct (n,h,type) strata by method",dict(tally))
    assert tally == {'willow/initial':25,'smallFiveB':32,'L':42,'portico':2104,
                     'twinFiveB':14,'plainFiveB':30,'penthouse':17,'plainFiveC':6,'B/D':47,'A':50}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--tasks',action='store_true',help='list the tasks without running them')
    mode.add_argument('--run',type=Path,metavar='NEW',help='rebuild and rerun in a fresh directory')
    mode.add_argument('--audit',type=Path,metavar='NEW',help='audit a fresh run again')
    parser.add_argument('--penthouse',type=Path,help='receipt from the separate endpoint calculation')
    args = parser.parse_args()
    selected = checkstack5.selection(home/'fivestack.json')
    article = [sys.executable,'-IBu',home/'article/replay.py']
    execute = args.run is not None
    base = args.run or args.audit or home
    results = base/'results'
    if args.tasks:
        for tag,task,sub,script in entries(selected):
            print(tag,task,sub+'/'+script)
        subprocess.run(article+['--tasks'],check=True)
        return
    if execute:
        base.mkdir()
        for sub in ('five','willow5','fiveb'):
            subprocess.run(['sh','build.sh'],cwd=home/sub,check=True)
        for tag,task,sub,script in entries(selected):
            path = results/tag/(task+'.log')
            path.parent.mkdir(parents=True,exist_ok=True)
            print('Checking',tag,task,flush=True)
            with path.open('x') as out:
                subprocess.run([sys.executable,'-IBu',script,task],cwd=home/sub,stdout=out,check=True)
    checkstack5.audit(selected,results,readmod('willow5_audit','willow5/checklogs.py'),base==home)
    audit_complement(results)
    if execute:
        article.extend(['--run','--jobs','1'])
    subprocess.run(article+['--receipts',base/'article/receipts'],check=True)
    endpoint = args.penthouse or home/'results/mid56prepB/penthouse5.log'
    print('Using Penthouse endpoints from',endpoint.name)
    strata(endpoint)


if __name__=='__main__':
    main()
