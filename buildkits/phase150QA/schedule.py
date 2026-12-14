"""Partition large-board interval comparisons, with an optional strict historical-count check."""
from pathlib import Path
from collections import Counter,defaultdict
from hashlib import sha256
import argparse,sys,re,subprocess,json,os

HERE=Path(__file__).resolve().parent
if not __debug__ or sys.version_info<(3,11):raise RuntimeError('Use Python 3.11+ with assertions enabled')
def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def jobs(kit):
    base=kit/'independent/assembled150'
    early=base/'review/band150'
    late=base/'algebra'
    sys.path.insert(0,str(early))
    import recheck
    rows=recheck.read()
    groups=defaultdict(list)
    for i,row in enumerate(rows):
        method,flags=recheck.normalize(row[0])
        groups[method,tuple(flags)].append(i)
    todo={}
    def add(tag,folder,args):
        assert tag not in todo
        todo[tag]=(folder,tuple(map(str,args)))
    def chunk(indices):
        add('L%04d'%indices[0],early,('recheck.py','--group',*indices))
    for method,indices in sorted(groups.items()):
        batch=[];subtotal=0
        for i in indices:
            if len(batch)>=35 or batch and subtotal+rows[i][-1]>48000:
                chunk(batch);batch=[];subtotal=0
            batch.append(i);subtotal+=rows[i][-1]
        if batch:chunk(batch)
    assert len(todo)==212
    assert sorted(int(i)for d,c in todo.values()for i in c[2:])==list(range(2896))
    def band(k,*args):add(k,late,args)
    for n in (270,271):band(f'prior{n}','checkband.py','prior',n,n,6,14)
    for n in range(272,280,2):
        for k,u in [(6,13),(14,14)]:band(f'prior{n}-{k}','checkband.py','prior',n,n+1,k,u)
    for n in range(258,270,2):
        band(f'low{n}','slices.py',n,n+1,6,10,15,550000)
        band(f'narrow{n}-11','checkband.py','narrow',n,n+1,11,12)
    for n in range(258,270):
        if n!=265:band(f'narrow{n}-13','checkband.py','narrow',n,n,13,14)
    band('bridge265','bridge.py',265,265,13,14,15,650000)
    for n in range(280,300,2):
        script='cert%d.py'%(280 if n<284 else 284 if n<290 else 290)
        plan=[(6,13),(14,14)] if n==280 else [(6,14)] if n==282 else [(7,13),(14,14)] if n<290 else [(7,10),(11,12),(13,13),(14,14)] if n<294 else [(7,14)]
        for k,u in plan:band(f'cert{n}-{k}',script,n,n+1,k,u)
    assert len(todo)==266
    work={k:(mode,int(u)) for k,mode,u in (s.split()for s in (HERE/'weights.tsv').read_text().splitlines())}
    assert work.keys()==todo.keys()
    assert Counter(a for a,b in work.values())=={'python':10,'boost':207,'side':49}
    assert Counter(cell for d,args in todo.values()if d==late for cell in required(args))==Counter(
        (n,k,h,j)for n in range(258,300)for k in range(6+int(n>=284),15)for h in range(k,16)for j in (1,2))
    return todo,work,rows,recheck

def required(args):
    off=2 if args[0]=='checkband.py' else 1
    a,b,k,t=map(int,args[off:off+4])
    return {(n,q,h,j)for n in range(a,b+1)for q in range(k,t+1)for h in range(q,16)for j in (1,2)}

def bins(todo,work,scope,size):
    tags=[k for k in todo if scope=='all' or work[k][0]!='python']
    assert 1<=size<=len(tags)
    weight=[0]*size; out=[[] for _ in weight]
    for k in sorted(tags,key=lambda x:(-work[x][1],x)):
        i=min(range(size),key=lambda j:(weight[j],j))
        out[i].append(k);weight[i]+=work[k][1]
    assert Counter(x for b in out for x in b)==Counter(tags)
    return out

def validate(key,args,lines,rows,recheck,strict=False):
    pos=0;boxes=0
    if key.startswith('L'):
        for i in map(int,args[2:]):
            source,a,b,k,h,u,j,c=rows[i]
            method,_=recheck.normalize(source)
            current=lines[pos];pos+=1
            if method in ('walk','corridor'):
                assert a==b and k==h==u==10 and j==1
                m=re.fullmatch(r'PASS (\d+) (\d+) .+ None',current)
                assert m and int(m[1])==a
                q=int(m[2])
                assert lines[pos].startswith(f'Sweep {a} {a} 0 {q} ');pos+=1
            else:
                m=re.fullmatch(r'Recomputed (\d+) (\w+) (?:Slender|Thin)\(N=(\d+), M=(\d+), K=(\d+), U=(\d+), H=(\d+), V=(\d+), through=False, branch=([12]), pair=(False|True)\) (\d+)',current)
                assert m and int(m[1])==i+1 and m[2]==method,(key,i,current)
                assert tuple(map(int,m.groups()[2:9]))==(a,b,k,k,h,u,min(2,j))
                assert (m[10]=='True')==(j==3)
                q=int(m[11])
            if strict:assert q==c,(key,i+1,q,c)
            boxes+=q
        assert pos==len(lines)
        return boxes
    lines=list(lines)
    summary=None
    if args[0].startswith('cert'):
        summary=lines.pop().split()
        assert summary[0]=='Verified'
    elif args[0]=='checkband.py':
        summary=lines.pop().split()
        assert summary[:-1]==['Checked',*args[1:],'15']
    trial=lines.pop().split()
    assert len(trial)==7 and trial[0]=='Trial' and trial[4:6]==['0','failures']
    a,b,x=map(int,trial[1:4])
    actual=Counter()
    for line in lines:
        m=re.fullmatch(r'Joint\(N=(\d+), M=(\d+), K=(\d+), U=(\d+), H=(\d+), V=(\d+), through=False, branch=([12])\) (\d+) None [\d.]+',line)
        assert m,(key,line)
        n,N,k,z,h,v,j,q=map(int,m.groups())
        assert n==a<=b==N and k==z<=h<=v<=15
        actual.update((r,k,s,j)for r in range(n,N+1)for s in range(h,v+1))
        boxes+=q
    assert boxes==x>0 and actual==Counter(required(args)),key
    if summary:assert int(summary[-1])==x
    return boxes

def verify_inputs(kit):
    for path in (kit/'SHA256SUMS',HERE/'SHA256SUMS'):
        for row in path.read_text().splitlines():
            expected,relative=row.split('  ',1)
            assert digest(path.parent/relative)==expected,relative

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=('plan','run','check'))
    p.add_argument('kit',type=Path)
    p.add_argument('--workers',type=int,default=16)
    p.add_argument('--scope',choices=('prior-native','all'),default='prior-native')
    p.add_argument('--mode',choices=('python','fast'),default='python')
    p.add_argument('--index',type=int)
    p.add_argument('--results',type=Path)
    p.add_argument('--strict',action='store_true')
    opt=p.parse_args()
    kit=opt.kit.resolve(strict=True)
    verify_inputs(kit)
    todo,work,rows,recheck=jobs(kit)
    parts=bins(todo,work,opt.scope,opt.workers)
    if opt.action=='plan':
        for i,tasks in enumerate(parts):
            print(i,len(tasks),sum(work[k][1]for k in tasks),*tasks)
        print('Disjoint groups',sum(map(len,parts)),'workers',len(parts))
        return
    if opt.results is None:p.error('Choose an output directory with --results')
    if opt.action=='run' and (opt.index is None or not 0<=opt.index<len(parts)):p.error('Use one zero-based --index')
    if opt.action=='check' and opt.index is not None:p.error('Check all workers together')
    out=opt.results.resolve()
    fingerprint=[digest(kit/'SHA256SUMS'),digest(HERE/'SHA256SUMS'),opt.mode,opt.scope,opt.workers]
    if opt.mode=='fast':
        assert sys.platform.startswith('linux')
        alg=kit/'independent/assembled150/algebra'
        for source in (HERE/'native').iterdir():
            if source.suffix in ('.cpp','.py'):assert digest(source)==digest(alg/source.name)
        fingerprint.append(digest(alg/'NATIVE.sha256'))
        for row in (alg/'NATIVE.sha256').read_text().splitlines():
            h,s=row.split('  ',1)
            assert digest(alg/s)==h,s
    run=opt.action=='run'
    if run:out.mkdir(parents=True,exist_ok=True)
    keys=parts[opt.index] if run else [k for part in parts for k in part]
    if not run:
        assert {x.stem for x in out.glob('*.json')}==set(keys)
        assert {x.stem for x in out.glob('*.log')}==set(keys)
    totals=Counter()
    for key in keys:
        cwd,args=todo[key]
        argv=list(args)
        if opt.mode=='fast':argv.append('--boost' if key.startswith('L') else '--side')
        log=out/(key+'.log'); receipt=out/(key+'.json')
        if run and not receipt.exists():
            # Exclusive creation also prevents a second worker claiming a running job.
            with log.open('xb') as f:
                print('Checking',key,flush=True)
                bootstrap='import sys,runpy;sys.argv=sys.argv[1:];sys.path.insert(0,".");runpy.run_path(sys.argv[0],run_name="__main__")'
                subprocess.run([sys.executable,'-IBu','-c',bootstrap,*argv],cwd=cwd,stdout=f,check=True)
        count=validate(key,args,log.read_text().splitlines(),rows,recheck,opt.strict)
        stamp=[key,argv,fingerprint,digest(log),count]
        if run and not receipt.exists():
            with receipt.open('x')as f:json.dump(stamp,f)
        assert json.loads(receipt.read_text())==stamp
        totals['early'if key.startswith('L')else 'late']+=count
    if not run and opt.strict:
        expected=(7257176,6009480) if opt.scope=='all'else (7100724,5453931)
        assert (totals['early'],totals['late'])==expected
    print('Validated',len(keys),'groups',dict(totals))
if __name__=='__main__':main()
