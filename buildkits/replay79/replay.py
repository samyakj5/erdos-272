"""Offline comparison audit for 60 through 79. Python 3.11 or later."""
from pathlib import Path
from collections import Counter,defaultdict
from functools import cache
from hashlib import sha256
from math import comb
import argparse,ast,csv,re,shutil,subprocess,sys

if not __debug__ or sys.version_info<(3,11):
    raise RuntimeError('Python 3.11+ with assertions enabled is required')

HERE=Path(__file__).resolve().parent
A='agents/algebra/check42/'
N='independent/review272/north/'
T='independent/next279/vault/algebra/'
TEN='board 61 large 3168 room 24509 margin 10685 c 7 p 30'
OLD={'coast','cover','grain','ray','rim','sum','expanse'}

@cache
def grid(g,a,b,gap):
    # Count grid intervals of the indicated lengths covering a central pair.
    left=(g-1-gap)//2
    return sum(1 for length in range(a,min(g,b)+1)
               for i in range(g-length+1) if i<=left and i+length>left+gap)

@cache
def base(n,k,j):
    L=k+int(j!=1)
    regular=sum(grid(1+(n-1)//d,L,n,0) for d in range(2,n))
    short=max(sum(grid(1+(n-1)//d,3,k-1,u//d)
                  for d in range(2,u+1) if u%d==0) for u in range(1,n))
    return comb(n,2)+(n+3)//4-regular,n-1+short

def target(r):
    n,k,h,j=r.key
    room,p=base(n,k,j)
    if j==3:p=n
    if j==2:p=min(n,1+k*(k-1)) if h==k else min(h,(n-1)//(k-1))
    return 4*(room-p)-(n+1)**2-int(n%2==1 and (r.worker in OLD or r.profile=='north80'))

class Row:
    def __init__(self,d):
        self.key=n,k,h,j=tuple(int(d[x])for x in 'nkhj')
        self.label=f'{n}:{1000*k+10*h+j}'
        self.worker=w=d['worker']
        self.profile=p=d['profile']
        self.status=s=d['status']
        self.boxes=b=int(d['boxes'])
        self.target=c=int(d['target'])
        self.interval=None
        self.prefix=' '.join(str(x) for x in (*self.key,w))
        if s=='PART':
            l,t=self.interval=int(d['lo']),int(d['hi'])
            self.label+=f':{l}:{t}'
            self.prefix=f'PART {self.prefix} {l} {t} '
            assert (n,k,j)==(61,6,1) and 0<=l<=t<=61
            if h==6:
                assert w in ('azure','bloom','reef','coral') and p==w+'80'
            else:
                assert h in (7,8) and w=='north'
                assert (l==0 and t==8 and p=='local') or (l>=9 and p=='north80')
        else:
            assert d['lo']==d['hi']=='-'
            if s=='direct-margin':
                assert (n,k,h,j,w,p,b,c)==(61,6,10,1,'ten','ten',0,10685)
                assert c==24509-4*36*(n+35)>0
                return
            assert s=='checked4' and ((w=='cover')==(self.key==(61,5,5,1)))
            assert w in OLD|{'cape','joint','halves','cove','stem','petal','support','patch','sand','zipper','strata'}
            if w=='ray':assert p in ('direct80','cape80')
            elif w=='cover':assert (p,c,b)==('strict61',1143,117691)
            elif w in ('joint','halves','cove'):assert p=='local'
            else:assert p==w+'80'
            self.prefix='PASS '+self.prefix+' '
        assert b>0 and c==target(self),(d,target(self))

    def verify(self,line,fresh=False):
        if self.worker=='ten':
            assert line==TEN
            return
        assert line.startswith(self.prefix)
        box,raw=line[len(self.prefix):].split(' ',1)
        assert int(box)==self.boxes,self.label
        if fresh:
            elapsed,raw=raw.split(' ',1)
            assert float(elapsed)>=0
        node=ast.parse(raw,mode='eval').body
        d=ast.literal_eval(node)
        assert isinstance(d,dict) and len(node.keys)==len(d)
        assert all(type(k)==str and type(x)==int and x>=0 for k,x in d.items())
        assert d.pop('boxes')==self.boxes
        assert d.pop('checked4')==self.target
        assert sum(d.values())==self.boxes
        if self.worker=='sand':assert d['trace']==88
        if self.worker=='patch':assert (d['trace'],d['split'],d['descent'])==(1953,19776,163479)

    def arguments(self):
        n,k,h,j=self.key
        w=self.worker
        if w=='ten':return ['ten.py']
        if self.interval:
            l,t=self.interval
            if w=='north':
                return ['-X','faulthandler','../../'+N+'check.py',f'{n}:{h}:{l}:{t}']
            return ['check42/'+w+'part.py',f'{n}:{l}:{t}']
        budget='250000' if w=='cover' else '1600000'
        return ['check42/low80.py','--worker',w,'--budget',budget,str(n),str(1000*k+10*h+j)]

    def receipt(self,text):
        lines=text.splitlines()
        if self.worker=='ten':
            line,=[x for x in lines if x.startswith('board 61 ')]
        else:
            assert not any(x.startswith(('MISS ','OPEN ')) for x in lines)
            line,=[x for x in lines if x.startswith(('PART ','PASS '))]
            if self.interval:
                assert lines[-1]==line
            else:
                assert lines[-2]==line
                assert lines[-1]==f'Sweep {self.key[0]} {self.worker} 1 1 {self.boxes} []'
        if self.worker=='sand':sand(lines)
        self.verify(line,True)
        return line

def sand(lines):
    traces=[x.split()for x in lines if x.startswith('TRACECOVER ')]
    assert len(traces)==88
    for _,n,o,a,z,e,q,reserve,goal,cap in traces:
        assert n=='62' and 0<=int(o)<=3 and reserve=='69' and int(goal)>=int(cap)

def strict(source,tree,r,selected):
    """Validate the explicit 5051 result against the exact command and inventories."""
    def data(name):
        return source('strict/'+name).read_bytes()
    def digest(name):
        return sha256(data(name)).hexdigest()
    def inventory(name,total):
        rows={}
        for line in data(name).decode().splitlines():
            h,path=line.split('  ')
            assert re.fullmatch('[0-9a-f]{64}',h)
            assert path not in rows and '..' not in Path(path).parts and not Path(path).is_absolute()
            rows[path]=h
        assert len(rows)==total
        return rows
    assert digest('receipt.sha256')=='581348c429bc207d699a6087c7e7bbc9b6840e679b544d94a7d30362f2cbf03b'
    receipt=inventory('receipt.sha256',7)
    for name in ('command.txt','sources.sha256','kernels.sha256'):
        assert digest(name)==receipt[name]
    assert receipt['61:5051.err']==sha256(b'').hexdigest()
    assert digest('stdout.txt')==receipt['61:5051.log']
    assert data('command.txt').decode().split()==['python3','-IBu',*r.arguments()]
    scripts=inventory('sources.sha256',160)
    kernels=inventory('kernels.sha256',5)
    assert set(kernels)=={'appendix/agents/structure/phasefast.so'}|{
        'appendix/'+T+'lib'+name+'.so' for name in ('reactor','atlas','flank','contour')}
    assert len(tree)==127
    for name,f in tree.items():
        original=scripts['appendix/'+name]
        current=sha256(f.read_bytes()).hexdigest()
        if name=='agents/structure/speed70.py':
            # The package removes one Darwin-only absolute library default.
            assert original=='1b90dc135a43817c5d18a60ddf6a111127bafd7778bbbe5238408802baaa5faa'
            assert current=='a3e0c6c847e8b6b8fe53e6b9d05a702a9ea3592bb552707d34e20875917c5c20'
        else:assert original==current,name
    output=data('stdout.txt').decode()
    assert len(output.splitlines())==2
    words=r.receipt(output).split(' ',8)
    assert selected==' '.join(words[:7]+words[8:])
    old=data('history.txt').decode().splitlines()
    assert len(old)==1 and old[0].startswith(r.prefix)
    box,stats=old[0][len(r.prefix):].split(' ',1)
    assert int(box)==r.boxes
    counters=ast.literal_eval(words[8])
    assert counters.pop('checked4')==1143
    assert ast.literal_eval(stats)==counters and 'checked4' not in stats
    assert base(61,5,1)==(1316,69) and 4*(1316-69)-62**2==1144

def check(files=None):
    def source(path):return HERE/path if files is None else files[path]
    def table(path):
        return csv.DictReader(source(path).read_text().splitlines(),delimiter='\t')
    profiles=defaultdict(dict)
    seen=set()
    for r in table('catalog.tsv'):
        path=r['location']
        assert '..' not in Path(path).parts and path not in seen
        seen.add(path)
        f=source(path)
        assert sha256(f.read_bytes()).hexdigest()==r['sha256'],path
        if path.startswith('support/'):
            assert r['profiles']=='support'
            profiles['support'][path.removeprefix('support/')]=f
            continue
        assert path.startswith('sources/')
        name=path.split('/',2)[2]
        assert name and not Path(name).is_absolute()
        for p in r['profiles'].split(','):
            assert re.fullmatch('[a-z0-9]+',p) and name not in profiles[p]
            profiles[p][name]=f
    plan=[Row(d)for d in table('plan.tsv')]
    for row,line in zip(plan,source('records.txt').read_text().splitlines(),strict=True):
        row.verify(line)
        if row.worker=='cover':strict(source,profiles[row.profile],row,line)
        args=row.arguments()
        if row.worker=='north':
            assert N+'check.py' in profiles[row.profile]
            assert profiles[row.profile][N+'scalar61.py'].read_bytes()==profiles['support']['scalar61.py'].read_bytes()
        elif row.worker!='ten':
            tree=profiles[row.profile]
            assert 'agents/algebra/'+args[0] in tree
            if not row.interval:
                assert A+row.worker+('61.py' if row.worker=='joint' else '80.py') in tree
    sand(source('sand.txt').read_text().splitlines())
    for p,tree in profiles.items():
        if p!='support':
            assert tree[T+'figprice.py'].read_bytes()==profiles['support']['figprice.py'].read_bytes()
    old=profiles['local'][A+'j23plan.txt'].read_text().splitlines()
    assert sorted(line.split() for line in old if line.strip() and not line.startswith('#'))==sorted(
        [*map(str,r.key),r.worker,str(r.boxes)]for r in plan if r.key[3]!=1)
    assert len(plan)==len({r.label for r in plan})==684
    assert {r.profile for r in plan}-{'ten'}==set(profiles)-{'support'}
    domain={(n,k,h,j)for n in range(60,80) for k in (5,6) for h in range(k,11)for j in (1,2,3)}
    assert {r.key for r in plan}==domain
    assert Counter(r.status for r in plan)=={'checked4':656,'PART':27,'direct-margin':1}
    for h,parts,total in ((6,11,976799),(7,8,566397),(8,8,447777)):
        band=[r for r in plan if r.key==(61,6,h,1)]
        assert len(band)==parts and sum(r.boxes for r in band)==total
        assert [o for l,t in sorted(r.interval for r in band)for o in range(l,t+1)]==list(range(62))
    assert sum(r.boxes for r in plan)==11071785
    assert sum(r.boxes for r in plan if r.key[3]!=1)==1968893
    assert sum(r.boxes for r in plan if r.key[3]==1 and not r.interval)==7111919
    print('Recorded 660 comparisons, 11071785 boxes and the separate margin 10685.')
    print('61:5051 strict replacement verified, checked4=1143, 117691 boxes.')
    return plan,profiles

PYTHON=[sys.executable,'-IBu']
CXX=['c++','-std=c++17','-O3','-fsanitize=undefined','-fno-sanitize-recover=all']
SHARED=['-fPIC','-shared']

def build(tree,files,compiled):
    for name,src in files.items():
        dst=tree/name
        dst.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(src,dst)
    if tree.name=='support':return
    def library(subdir,name):
        d=tree/subdir
        c=name=='phasefast'
        dst=d/('phasefast.so' if c else 'lib'+name+'.so')
        key=(name,tuple(sorted((f.name,sha256(f.read_bytes()).digest()) for f in d.iterdir()
                                if f.suffix in ('.c','.cpp','.hpp','.h'))))
        if key in compiled:
            shutil.copyfile(compiled[key],dst)
            return
        compiler=['cc',*CXX[2:]] if c else CXX
        subprocess.run([*compiler,*SHARED,'-I.',name+('.c' if c else '.cpp'),'-o',dst.name],
                       check=True,cwd=d)
        compiled[key]=dst
    for name in ('reactor','atlas','flank','contour'):library(T,name)
    library('agents/structure','phasefast')
    if A+'gridcap.cpp' in files:library(A,'gridcap')

def auxiliary(d):
    subprocess.run([*PYTHON,'proofprices.py'],cwd=d,check=True)
    for name in ('connected','fieldshapes','scalar61'):
        subprocess.run([*CXX,name+'.cpp','-o',name],cwd=d,check=True)
    for name,script in (('connected','audit.py'),('fieldshapes','certify.py')):
        with (d/(name+'.txt')).open('x') as out:
            subprocess.run(['./'+name],cwd=d,stdout=out,check=True)
        subprocess.run([*PYTHON,script],cwd=d,check=True)
    for h in ('7','8'):
        with (d/f'scalar{h}.log').open('x') as out:
            subprocess.run(['./scalar61',h],cwd=d,stdout=out,check=True)
    subprocess.run([*PYTHON,'scalar61.py','scalar7.log','scalar8.log'],cwd=d,check=True)

def job(out,r):
    return out/'logs'/(r.label.replace(':','-')+'.log')

def run(out,rows,profiles,all_rows):
    assert sys.platform=='linux' and sys.maxsize>2**32
    out.mkdir()
    (out/'logs').mkdir()
    compiled={}
    trees={('support' if r.worker=='ten' else r.profile) for r in rows}
    if all_rows:trees.add('support')
    for profile in sorted(trees):
        build(out/profile,profiles[profile],compiled)
    if all_rows:auxiliary(out/'support')
    for i,r in enumerate(rows,1):
        print(i,len(rows),r.label,r.worker,flush=True)
        cwd=out/'support' if r.worker=='ten' else out/r.profile/'agents/algebra'
        dst=job(out,r)
        pending=dst.with_suffix('.pending')
        with pending.open('x') as f:
            subprocess.run([*PYTHON,*r.arguments()],cwd=cwd,stdout=f,check=True)
        r.receipt(pending.read_text())
        pending.rename(dst)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('mode',choices=['check','run','audit'])
    parser.add_argument('folder',type=Path,nargs='?')
    parser.add_argument('labels',nargs='*')
    opts=parser.parse_args()
    rows,profiles=check()
    if opts.mode=='check':
        assert opts.folder is None
        return
    assert opts.folder is not None
    out=opts.folder.resolve()
    if opts.labels:
        assert len(set(opts.labels))==len(opts.labels)
        rows=[r for r in rows if r.label in opts.labels]
        assert len(rows)==len(opts.labels)
    if opts.mode=='run':
        run(out,rows,profiles,not opts.labels)
    for r in rows:r.receipt(job(out,r).read_text())
    print('Checked',len(rows),'fresh output files with',sum(r.boxes for r in rows),'boxes.')
    if not opts.labels:
        print('Matched all 660 comparisons including the margin calculation.')

if __name__=='__main__':main()
