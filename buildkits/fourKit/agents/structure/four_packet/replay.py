"""Run or verify a private fresh k=4 arithmetic replay. No network is used.

Invoke smoke.py build before run. Each job launches a fresh process.
The ordered task schedule is deterministic. The run action automatically
resumes validated logs under --out. Use a NEW EMPTY directory for a fresh run.
Use audit without a filter for full coverage of the arithmetic in this packet.
"""
import sys,os,argparse,ast,csv,hashlib,re,shlex,subprocess,time,traceback
from collections import Counter,defaultdict
from concurrent.futures import ThreadPoolExecutor,as_completed
from dataclasses import dataclass
from functools import cache
from pathlib import Path
H=Path(__file__).resolve().parent
R=H.parents[2]
sys.path[:0]=[str(H),str(H.parent)]
import pack,verify_axes,verify_twins,verify428,portable
if not __debug__:raise RuntimeError('assertions required')
if sys.version_info<(3,10):raise RuntimeError('requires Python 3.10 or newer')

def table(name):
    with (H/(name+'.tsv')).open(newline='') as f:yield from csv.DictReader(f,delimiter='\t')
@cache
def pivot_map():
    out=defaultdict(list)
    for r in table('pivots'):
        key=(r['driver'],int(r['n']),int(r['h']))
        out[key].extend((int(r['c']),p) for p in range(int(r['from']),int(r['to'])+1))
    for jobs in out.values():
        jobs.sort()
        assert len(set(jobs))==len(jobs)
    assert sum(map(len,out.values()))==334832
    return dict(out)
@cache
def axis_map(n,v):
    tool={393:verify_axes,396:verify_axes,401:verify_twins,403:verify_twins,428:verify428}[v]
    return tool,dict(tool.geometries(n))

@dataclass(frozen=True)
class Job:
    code: str
    family: str
    subdir: str
    argv: tuple
    estimate: float
    original: str
    def path(self,out,suffix='.log'):return out/(self.code+suffix)

def jobs():
    close=[r for r in table('runs') if r['family']=='close61']
    assert len(close)==1 and close[0]['directory']=='agents/structure'
    assert shlex.split(close[0]['command'])[2:]==['cover144.py','sweep123-61-41.log','--simple','--boost','--gap']
    seen=set()
    for row in table('runs'):
        f=row['family']
        if f=='close61':continue   # coupled with split61 below
        d=row['directory']
        id4='%05d'%int(row['id'])
        args=tuple(shlex.split(row['command'])[1:])
        assert args[0] in ('-Bu','-IBu') and args[1].endswith('.py')
        if f in portable.SMALL and int(args[-3])<60:
            assert d=='agents/structure' and args[1]==f+'.py'
            args=('-IBu','four_packet/portable.py','_below',*args[1:])
        paths=row['receipts'].split('|')
        first=paths[0]
        x=(R/first).read_text().splitlines()
        def new(seconds=0,suffix='',a=args,dr=d):
            name=id4+suffix
            assert name not in seen
            seen.add(name)
            return Job(name,f,dr,tuple(a),round(max(0.01,seconds),3),first)
        if f=='centers':
            name,n,h=args[-3:];n=int(n);h=int(h)
            piv=pivot_map()[name,n,h]
            cost=Counter()
            for path in paths:
                last=0.
                for line in (R/path).read_text().splitlines():
                    v=line.split()
                    if not v:continue
                    if v[0]=='centre' and list(map(int,v[1:3]))==[n,h]:
                        end=float(v[-1]);cost[int(v[3])]+=max(0.,end-last);last=end
                    if v[0]=='FIXED' and list(map(int,v[1:3]))==[n,h]:
                        cost[int(v[3])]+=float(v[7])
                    if v[:2]==[str(n),str(h)] and '(1,' in line:cost[int(v[2])]+=float(v[-1])
            cs=sorted({c for c,p in piv})
            if sum(cost.values())>120:
                for c in cs:yield new(cost[c],'-c%02d'%c,args+(str(c),str(c)))
            else:yield new(sum(cost.values()))
        elif f=='ramp':
            n,h,c,p,end=map(int,args[-1].split(':'))
            assert n==22 and h==4 and p==end
            old=duration=0.
            for line in x:
                if line.startswith('PIV '):
                    t=float(line.split()[-1])
                    if line.startswith(f'PIV 22 4 {c} {p} 1 '):duration=max(0.,t-old)
                    old=t
            if d=='independent/ramp5' and duration>800:
                count=2
                while count<16 and duration>count*750:count*=2
                # All binary prefixes of length log2(count), low bit first.
                for word in range(count,2*count):
                    yield new(duration/count,'-r%02d'%word,
                              ('-IBu','splitramp.py',args[-1],str(word)),str(H.relative_to(R)))
            else:yield new(duration)
        elif f.startswith('wing'):
            n,o,a,b=map(int,args[-4:])
            cost={int(t.split()[3]):float(t.split()[-1]) for t in x if t.startswith('PASS ')}
            duration=sum(cost[i] for i in range(a,b+1))
            if duration>180 and b>a:
                for i in range(a,b+1):yield new(cost[i],'-a%02d'%i,args[:-2]+(str(i),str(i)))
            else:yield new(duration)
        elif f.startswith('axes') or f=='onion':yield new(float(x[-1].split()[-1]))
        elif f=='common':yield new(sum(float(t.split()[8]) for t in x if t.startswith('PASS ')))
        elif f.startswith('empty'):yield new(sum(float(t.split()[-1]) for t in x if t.startswith('pivot ')))
        elif f.startswith(('fern','balcony','sweep','probe','ripple','railing')):
            n,k,hj=map(int,args[-3:]);h,j=divmod(hj,10)
            yield new(sum(float(t.split()[8]) for t in x if t.startswith(f'PASS {n} {n} 4 {h} {h} {j} ')))
        elif f=='split61':yield new(1500)
        elif f in ('upper','short','prices','quarks','longroot','weighted','odd','twinfoil','arched7'):yield new(15)
        else:raise ValueError(row)
def schedule():
    jobs4=sorted(jobs(),key=lambda j:(-j.estimate,j.code))
    assert len({j.code.split('-')[0] for j in jobs4})==sum(1 for r in table('runs'))-1
    assert sorted(j.code for j in jobs4 if portable.legacy(j))==portable.ids.split(',')
    return jobs4

def stats(s,boxes):
    z=ast.literal_eval(s)
    assert type(z)==dict and all(type(k)==str and type(v)==int and v>=0 for k,v in z.items())
    if boxes is not None:assert z.get('boxes',0)==boxes>=0 and sum(z.values())==2*boxes
    return z
def cells(line,n,h,j):
    m=re.fullmatch(f'PASS {n} {n} 4 {h} {h} {j} '+r'(\d+) [\d.]+ (\{.*\})',line)
    assert m,line
    b=int(m[1]);stats(m[2],b)
    return b

def check(job,log):
    f=job.family
    a=job.argv
    text=log.read_text()
    x=text.splitlines()
    assert x and 'Traceback (most recent call last)' not in text
    if f=='centers':
        name,n,h=a[2:5];n=int(n);h=int(h)
        lo,hi=map(int,a[5:]) if len(a)>5 else (0,n-1)
        needed=[(c,p)for c,p in pivot_map()[name,n,h]if lo<=c<=hi]
        assert len(x)==len(needed)+1 and needed
        nodes=0
        for line,(c,p) in zip(x,needed):
            m=re.fullmatch(f'CELL {name} {n} {h} {c} {p} 1 '+r'(\d+)',line)
            assert m and 0<=int(m[1])<=1000000
            nodes+=int(m[1])
        assert x[-1]==f'CENTERS {name} {n} {h} PASS {len(needed)} {nodes}'
    elif f=='ramp':
        if a[1]=='splitramp.py':
            n,h,c,p,_=map(int,a[2].split(':'))
            m=re.fullmatch(f'RAMP {n} {h} {c} {p} {a[3]} 1 '+r'(\d+)',text.strip())
            assert m and 0<int(m[1])<=1000000
        else:
            n,h,c,p,_=map(int,a[2].split(':'))
            m=re.fullmatch(f'PIV {n} {h} {c} {p} 1 '+r'(\d+) [\d.]+',x[0])
            assert m and 0<int(m[1])<=1000000
            assert len(x)==2 and x[-1]==f'FINISH {n} {h} {c} {p} {p} 1'
    elif f.startswith('axes'):
        task=tuple(map(int,a[-4:]));tool,mapping=axis_map(task[0],int(f[4:]))
        tool.records(log,task,mapping[task])
    elif f.startswith('wing'):
        n,o,l,r=map(int,a[-4:])
        x=[t for t in x if not t.startswith('part ')]
        assert len(x)==r-l+2
        for i,line in enumerate(x[:-1],l):
            m=re.fullmatch(f'PASS {n} {o} {i} '+r'(\{.*\}) None [\d.]+',line)
            assert m and stats(m[1],None)['checks']>0,line
        assert re.fullmatch(f'total {n} {o} {l} {r} 0 '+r'[\d.]+',x[-1])
    elif f.startswith('empty'):
        n=int(a[2]);k=(n+1)//2
        assert len(x)==3*k+1 and x[-1]==f'sparse {n} 0 PASS 0'
        for i in range(k):
            b=k-i;d=n+1-b;v=b*d
            start,trial,pivot=x[3*i:3*i+3]
            assert start==f'start {n} 0 {b}'
            ending=[0,1] if f=='empty391' else [3,b,d,v,1]
            terms=['trial',*map(str,[n,b,d,v,v,0,v,*ending])]
            assert trial.split()[:len(terms)]==terms and pivot.split()[:5]==['pivot',str(n),'0',str(b),'1']
    elif f=='common':
        n,end,hmax=map(int,a[-1].split(':'))
        assert n==end
        g=[t for t in x if t.startswith(('PASS ','FAIL '))]
        wanted=[(h,j) for h in range(4,hmax+1) for j in (1,2,3)]
        assert len(g)==len(wanted)
        cnt=sum(cells(line,n,h,j)for line,(h,j)in zip(g,wanted))
        assert any(re.fullmatch(f'common {n} {hmax} 0 {cnt} '+r'[\d.]+',line) for line in x)
    elif f.startswith(('fern','balcony','sweep','probe','ripple','railing')):
        n,k,hj=map(int,a[-3:]);h,j=divmod(hj,10)
        rec=[line for line in x if line.startswith(('PASS ','FAIL ','OPEN '))]
        assert len(rec)==1 and k==4
        cells(rec[0],n,h,j)
    elif f=='split61':
        # The first search deliberately reports unresolved leaves and continues
        # to a stricter test, which must read this same fresh prefix.
        m=re.fullmatch(r"FAIL 61 4 4 1 (\d+) \('leaves', (\d+)\) [\d.]+ (\{.*\})",x[-2])
        assert m
        b,k=map(int,m.groups()[:2]);assert 0<k<80
        assert stats(m[3],b)['unresolved']==k
        pend=[tuple(map(int,t.split()[1:7]))for t in x if t.startswith('leaf ')]
        assert len(pend)==len(set(pend))==k and all(len(t)==6 and t[0]==61 and t[-1]==1 for t in pend)
        last=re.fullmatch(f'PASS 61 61 4 4 4 1 {b} {k} '+r'[\d.]+ (\{.*\}) .+',x[-1])
        assert last
        tally=stats(last[1],None)
        assert sum(tally.values())==k and not tally.get('miss')
    elif f=='onion':
        n,p,w,cap=map(int,a[-4:])
        m=re.fullmatch(f'ONION {n} {p} {w} PASS '+r'(\d+) (-?\d+) (\d+) [\d.]+',x[-1])
        assert m and 0<int(m[1])<=4096 and 0<int(m[3])<=cap
    elif f=='twinfoil':
        assert "22 2 (170, 'passed', 28, 134605)" in x
    elif f=='weighted':
        n,last,h,j=map(int,a[-1].split(':'))
        m=re.fullmatch(f'RESULT {n} {h} {j} '+r'(\d+) 0 (\d+)',text.strip())
        assert m and n==last and int(m[1])>0 and n*((n+1)//2)<=int(m[2])<=46*n*((n+1)//2)
    elif f in ('upper','short','prices','quarks','longroot','odd','arched7'):
        assert x==(R/job.original).read_text().splitlines()
    else:raise ValueError(job)

def launch(job,out):
    log=job.path(out)
    if log.is_file():
        check(job,log)
        return 'RESUME'
    a=[sys.executable,*job.argv]
    side=['--side'] if sys.platform=='darwin' and '--simple' in a else []
    t0=time.monotonic()
    pending=job.path(out,'.pending')
    print('START',job.code,job.family,job.estimate,job.subdir,' '.join(a[1:]),flush=True)
    with pending.open('wb') as file:
        subprocess.run(a+side,cwd=R/job.subdir,stdout=file,stderr=subprocess.STDOUT,check=True)
        if job.family=='split61':
            file.flush()
            # The repair consumes exactly the generated leaves, before its own
            # success line is appended. The underlying file is unbuffered in the child.
            second=[sys.executable,'-Bu','cover144.py',str(pending),'--simple','--boost','--gap',*side]
            subprocess.run(second,cwd=R/job.subdir,stdout=file,stderr=subprocess.STDOUT,check=True)
    check(job,pending)
    os.replace(pending,log)
    print('DONE',job.code,job.family,round(time.monotonic()-t0,3),flush=True)
    return 'PASS'
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=['plan','run','audit'])
    p.add_argument('--out',type=Path)
    p.add_argument('--workers',type=int,default=1)
    p.add_argument('--part',help='zero based shard i/N for independent workers')
    p.add_argument('--ids',help='comma-separated exact job codes')
    p.add_argument('--family',help='select exact family, e.g. ramp')
    args=p.parse_args()
    assert 1<=args.workers<=256
    pack.members() # check signatures of all indexed inputs before work
    portable.compare()
    alljobs=schedule();group=alljobs
    if args.part:
        i,n=map(int,args.part.split('/'));assert 0<=i<n
        group=group[i::n]
    if args.family:group=[j for j in group if j.family==args.family]
    if args.ids:
        wanted=set(args.ids.split(','))
        group=[j for j in group if j.code in wanted]
        assert {j.code for j in group}==wanted
    assert group
    print('JOBS',len(group),'of',len(alljobs),'historical_hours',round(sum(j.estimate for j in group)/3600,2),flush=True)
    if args.action=='plan':
        for j in group:print(j.code,j.family,j.estimate,j.subdir,*j.argv)
        return
    assert args.out
    out=args.out.resolve()
    out.mkdir(exist_ok=True,parents=True)
    assert out not in (R,H)
    tally=Counter()
    if args.action=='run':
        with ThreadPoolExecutor(args.workers) as pool:
            waiting={pool.submit(launch,j,out):j for j in group}
            for done in as_completed(waiting):
                job=waiting[done]
                try:tally[done.result()]+=1
                except Exception as e:
                    print('REJECT',job.code,job.family,repr(e),flush=True)
                    traceback.print_exc()
                    tally['FAILED']+=1
    else:
        for j in group:
            try:check(j,j.path(out))
            except FileNotFoundError:tally['MISSING']+=1
            except Exception as exc:
                print('REJECT',j.code,j.family,repr(exc),flush=True)
                tally['FAILED']+=1
            else:tally['PASS']+=1
    print('TOTAL',dict(tally),'time',round(time.monotonic()-start,2),flush=True)
    if tally['FAILED'] or tally['MISSING']:raise SystemExit(1)
    assert tally['PASS']+tally['RESUME']==len(group)
    if len(group)==len(alljobs):
        print('COMPLETE all k4 local arithmetic. Separate companions required for high h at n>=70.')
    else:print('SUBSET only',len(group),'jobs')
if __name__=='__main__':
    start=time.monotonic();main()
