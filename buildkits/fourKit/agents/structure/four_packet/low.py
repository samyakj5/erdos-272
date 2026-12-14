"""Read-only k=4 geometry checker. Requires the original work tree and Python >=3.10."""
from pathlib import Path
from functools import cache
from collections import defaultdict,Counter
from ast import literal_eval
from itertools import groupby
from hashlib import sha256
from math import comb
import csv,re,sys
HERE=Path(__file__).resolve().parent
A=HERE.parent
ROOT=HERE.parents[2]
I=ROOT/'independent'
D=ROOT/'agents/algebra/check42'
Q=ROOT/'agents/pairs/gap22/quad'
R=I/'evidence/evo01/results'
sys.path[:0]=list(map(str,(A,Q,I)))
import verify_axes,verify_twins,verify428
import largeledger
if not __debug__:
    raise RuntimeError('assertions must be enabled')
def rel(f):return f.resolve().relative_to(ROOT).as_posix()
def check(test,*msg):
    if not test:raise ValueError(' '.join(map(str,msg)))
def sha(f):return sha256(f.read_bytes()).hexdigest()
def target(n):return comb(n,2)+(n+3)//4
def seq(x):return ' '.join(map(str,x))
def hfile(f):
    assert f.is_file(),f
    return rel(f)
def intervals(values):
    for _,g in groupby(enumerate(sorted(set(values))),lambda i:i[1]-i[0]):
        v=[x for _,x in g]
        yield v[0],v[-1]

class Packet:
    def __init__(self):
        self.extra=set(); self.docs=set(); self.files=set(); self.build=set(); self.actions=set()
        self.arms=[]; self.axis=[]; self.piv=[];self.cells={};self.proofs=defaultdict(set)
    def source(self,*ff):
        for f in ff:
            if f in self.files:continue
            hfile(f);self.files.add(f)
            if f.suffix in ('.cpp','.hpp','.h','.cc'):
                for local in re.findall(r'^\s*#\s*include\s*"([^"]+)"',f.read_text(),re.M):
                    self.source(f.parent/local)
    def build_native(self,dir,script):
        self.source(dir/script)
        self.build.add((rel(dir),'sh '+script))
    def run(self,tag,dir,cmd,log):
        self.actions.add((tag,rel(dir),cmd,hfile(log)))
    def note(self,*ff):
        for f in ff:
            hfile(f); self.docs.add(f)
    def assign(self,n,h,j,name):
        check(22<=n<=299 and 4<=h<n and j in (1,2,3),n,h,j)
        self.cells.setdefault((n,h,j),name)
    def axes(self):
        self.source(A/'verify_axes.py',A/'verify_twins.py',A/'verify428.py')
        def board(v,n,tag,which):
            script=f'axes{v}.py'; d=R/tag
            self.extra.add(hfile(d/'ended.log'))
            result=which.verify(R,n) if which==verify_axes else which.verify(R,n,subdir=tag,script=script)
            nt,ng,nc,ns=result
            assert 0<nt<=ng<=nc,(n,result)
            self.source(*(A/f'{st}{v}.{ex}' for st,ex in [('axes','py'),('block','py'),('wing','py'),('wing','cpp')]))
            self.build_native(A,f'make{v}.sh')
            self.note(A/f'wing{v}.md')
            for task,rows in which.geometries(n):
                file=d/(':'.join(map(str,task))+'.log')
                self.run(f'axes{v}',A,'python3 -IBu '+script+' '+seq(task),file)
                self.axis.append((v,*task,len(rows),hfile(file)))
            if ns:
                u=391 if v==396 else 398
                self.source(A/f'sparse{u}.py',A/f'wing{u}.py',A/f'wing{u}.cpp')
                self.build_native(A,f'make{u}.sh')
                self.run(f'empty{u}',A,f'python3 -IBu sparse{u}.py {n} 0',A/f'sparse{u}_{n}.log')
            return f'axes{v}'
        for n in range(23,30):
            name=board(393 if n>=27 else 396,n,'axesA3' if n>=27 else 'axesB3' if n<=24 else 'axesC3',verify_axes)
            for j in (2,3):self.assign(n,4,j,name)
        for n in range(23,33):
            if n<=25:v,tag=401,'twins401D4'
            elif n<=29:v,tag=403,'full403'+('A'if n==29 else 'C'if n==26 else 'B')
            else:v,tag=428,'twins428A4'
            assert board(v,n,tag,verify428 if n>=30 else verify_twins)==f'axes{v}'
            if v==403:self.proofs[n,4].update(('twins','partial4'))
            else:self.proofs[n,4].add('twins')
    def wing(self):
        used=set()
        for branch,map0,local,boards in (
            (1,{'wingG':305,'patchJ':312,'wingL':314,'wingS':318,'wingB2':328,'wingD2':334,
                'wingJ2':338,'wingR2':340,'wingT2':342},
                [('test312a.log',312),('j1_43_364.log',364)],range(33,58)),
            (2,{'wingI':311,'wingM':315,'wingT':319,'wingC2':329,'wingE2':335,'wingF2':339,
                'wingK2':339,'wingS2':341,'wingU2':345,'wingV3':390},
                [('test315a.log',315),('j23_31o10.log',390)],[*range(30,54),55])):
            geom={n:need(n,branch) for n in boards}
            logs=[]
            for tag,v in map0.items():
                folder=R/tag
                if not folder.exists():continue
                launcher=folder/'launch.sh'
                if launcher.is_file():assert set(re.findall(r'range(\d+)\.py',launcher.read_text()))=={str(v)},tag
                logs.extend((f,v)for f in sorted(folder.glob('*.log')) if f.stem.split(':')[0].isdigit())
            logs.extend((A/f,v)for f,v in local if (A/f).is_file())
            for f,v in logs:
                lines=[z for z in f.read_text().splitlines() if not z.startswith('part ')]
                if not lines:continue
                m=re.fullmatch(r'total (\d+) (\d+) (\d+) (\d+) (\d+) [\d.]+',lines[-1])
                if not m:continue
                n,o,a,b,bad=map(int,m.groups())
                if n not in geom:continue
                if not any((o,i) in geom[n] for i in range(a,b+1)):continue
                check(1<=a<=b and len(lines)==b-a+2 and bad==sum(x.startswith('FAIL ') for x in lines[:-1]),f)
                winners=[]
                for i,line in enumerate(lines[:-1],a):
                    if line.startswith(f'FAIL {n} {o} {i} '):continue
                    m=re.fullmatch(f'PASS {n} {o} {i} '+r'(\{.*\}) None [\d.]+',line)
                    check(m,'geometry',f,line)
                    fields=literal_eval(m[1])
                    assert fields['checks']>0 and all(type(x)==int and x>=0 for x in fields.values())
                    if (o,i) in geom[n]:
                        geom[n].remove((o,i));winners.append(i)
                        self.arms.append((branch,n,o,i,v,fields['checks'],hfile(f)))
                for x,y in intervals(winners):
                    used.add(v)
                    self.run(f'wing{v}',A,f'python3 -IBu range{v}.py {n} {o} {x} {y}',f)
            for n,left in geom.items():
                check(not left,'missing geometry',n,branch,len(left),sorted(left)[:4])
                for j in ((1,)if branch==1 else(2,3)):self.assign(n,4,j,'wing')
        for v in used:
            self.build_native(A,f'make{v}.sh')
            self.source(A/f'range{v}.py',A/f'wing{v}.py',A/f'wing{v}.cpp')
        for v in (245,262,264,290,295):self.build_native(A,f'make{v}.sh')
        for f in ('span262','pier262','span264','span290','span295','beam245'):
            self.source(A/(f+'.py'),A/(f+'.cpp'))
        self.source(A/'match262.py',A/'match311.py',A/'range295.py')
    def onion(self):
        self.source(D/'arched7.py')
        check((D/'arched7.log').read_text().strip()=='PASS at n 24 crooked shapes 100944 minimum 11','arched7')
        self.run('arched7',D,'python3 -IBu arched7.py',D/'arched7.log')
        self.source(I/'twinfoil.py',D/'onion.cpp',D/'onion.py',D/'onionrun.py')
        self.build_native(D,'makeonion.sh')
        check("22 2 (170, 'passed', 28, 134605)" in (I/'twinfoil.log').read_text().splitlines(),'twinfoil')
        self.run('twinfoil',I,'python3 -IBu twinfoil.py',I/'twinfoil.log')
        self.note(I/'onion4.md',I/'twinfoil.md',D/'arched.md')
        for n,w,tag,P in ((22,160,'onionE2',range(9)),(22,133,'onionG3',range(9,11)),(23,56,'onionA2',range(12))):
            for p in P:
                done=False
                for f in sorted((R/tag).glob(f'{n}:{p}:{w}*.log')):
                    lines=f.read_text().splitlines()
                    if not lines:continue
                    m=re.fullmatch(f'ONION {n} {p} {w} PASS '+r'(\d+) (-?\d+) (\d+) [\d.]+',lines[-1])
                    if not m:continue
                    cap=int(f.stem.split(':')[-1]) if f.stem.count(':')==3 else 100000000
                    assert 0<int(m[1])<=4096 and 0<int(m[3])<=cap<=10**9
                    self.run('onion',D,f'python3 -IBu onionrun.py {n} {p} {w} {cap}',f)
                    done=True; break
                check(done,'onion',n,p,w)
        self.proofs[22,4].add('twins')
        for h in range(4,6):
            for j in (2,3):self.assign(22,h,j,'onion')
        self.assign(23,5,2,'onion')
    def ramp(self):
        pivots={}
        targets={(c,p)for c in range(11)for p in range(22)}
        folders=[(I/f'ramp{v}',(R/tag).glob('22:*.log'))for tag,v in
                  (('rampW3',5),('rampX3',5),('rampY4',6),('rampZ4',6))]
        folders.extend([(I/'ramp6',[I/'ramp6/a911.log']),(Q/'auditramp4',[Q/'auditramp4/pivot.log'])])
        for root,files in folders:
            for f in sorted(files):
                for line in f.read_text().splitlines():
                    m=re.fullmatch(r'PIV 22 4 (\d+) (\d+) 1 (\d+) [\d.]+',line)
                    if not m:continue
                    c,p,nodes=map(int,m.groups())
                    assert (c,p)in targets and 0<nodes<=10**6
                    pivots.setdefault((c,p),(root,f))
        assert set(pivots)==targets,targets-pivots.keys()
        for (c,p),(root,f)in pivots.items():
            self.source(root/'stairs.cpp',root/'check.py',root/'ranges.py')
            self.build_native(root,'build.sh')
            self.run('ramp',root,f'python3 -IBu ranges.py 22:4:{c}:{p}:{p}',f)
        self.proofs[22,4].add('partial4')
    def centers(self):
        self.source(Q/'largeledger.py',Q/'ledger.py')
        for src in largeledger.sources:
            dr=Q/src
            self.source(dr/'stairs.cpp',dr/'check.py')
            if (dr/'probe.py').is_file():self.source(dr/'probe.py')
        found=largeledger.records()
        for tag,boards in largeledger.targets().items():
            for n,h in sorted(boards):
                if (tag=='partial4' and (23<=n<=25 or 30<=n<=32)) or tag!='partial4':pass
                else:raise ValueError((tag,n,h))
                need=sorted(largeledger.part(n,h))
                check(len(need)==n*((n+1)//2) and all(cell in found[tag]for cell in need),tag,n,h,'unfilled')
                for key in need:
                    src,z=found[tag][key]
                    f=R/z[8:] if z.startswith('results/')else Q/z
                    self.piv.append((tag,*key,src,hfile(f)))
                self.proofs[n,h].add(tag)
                if tag in {'j2','j3'}:self.assign(n,h,int(tag[-1]),'centers')
        for src,n,h,f in sorted({(r[-2],r[1],r[2],r[-1])for r in self.piv}):
            self.build_native(Q/src,'build.sh')
            self.run('centers',HERE,f'python3 -IBu replay_center.py {src} {n} {h}',ROOT/f)
        for (n,h),done in self.proofs.items():
            need={'short4','partial4','twins'} if h==4 else {'short','overlap'}
            if need<=done:self.assign(n,h,1,'+'.join(sorted(need)))
    def upper(self):
        self.source(*(HERE/(p+'.py')for p in ('upper','quarks','odd','odd_extra','short')))
        log=HERE/'uniform.log'
        seen=set()
        for line in log.read_text().splitlines():
            if not line.startswith('CLOSED '):continue
            status,n,h,r,ct,c,p=line.split()
            n,h,r,ct,c,p=map(int,(n,h,r,ct,c,p))
            assert r>0 and 0<=ct<=n*((n+1)//2) and c==p==-1 and n not in seen
            assert h==7+sum(n>=b for b in (24,28,34,41,52,61))
            for a in range(h,n):
                for j in (1,2,3):self.assign(n,a,j,'upper')
            seen.add(n)
        assert seen==set(range(22,70)),sorted(set(range(22,70))-seen)
        self.run('upper',HERE,'python3 -IBu upper.py',log)
        self.run('quarks',HERE,'python3 -IBu quarks.py',HERE/'exceptions.log')
        cases=((22,26,6),(26,34,7),(34,43,8),(43,53,9),(53,59,10))
        opt=' '.join(':'.join(map(str,tr))for tr in cases)
        hlog=HERE/'uniformodd.log'
        self.run('odd',HERE,'python3 -IBu odd.py '+opt,hlog)
        todo={(n,h)for a,b,h in cases for n in range(a,b+1)}
        for line in hlog.read_text().splitlines():
            if line.startswith('table '):continue
            status,n,h,x,y,ct=line.split()
            n,h,x,y,ct=map(int,(n,h,x,y,ct))
            assert status=='odd' and (n,h)in todo and y>0 and 0<=ct<=n*((n+1)//2)
            assert (x<=0)==((n,h)in {(26,6),(34,7),(43,8),(53,9)})
            todo.remove((n,h))
            for a in range(h,n):
                self.assign(n,a,2,'odd')
                if x>0:self.assign(n,a,3,'odd')
        assert not todo
    def short(self):
        log=HERE/'short.log'
        self.run('short',HERE,'python3 -IBu short.py',log)
        lines=log.read_text().splitlines()
        assert lines[0]=='Fee 21'and len(lines)==119
        for n,line in enumerate(lines[1:],182):
            f=line.split()
            H=11 if n<=209 else 12 if n<=257 else 15
            expected=[10]*(n in {182,183,184,185,187})+[11]*(n<=194)
            check(f==['PASS',str(n),str(H),*map(str,expected)],n)
            for h in range(4,H+1):
                for j in (1,2,3):self.assign(n,h,j,'short')
    def needed(self,lo,hi):
        return {(n,h,j)for n in range(lo,hi+1)for h in range(4,n)for j in (1,2,3)}-self.cells.keys()

@cache
def other(n,p,j):
    v=0
    for d in range(2,(n-1)//3+1):
        # One occupied residue class per step. Enumerate lengths >=5 via the final term.
        long=[0]*d;short=[0]*d
        for i in range(p+1):
            last=i+((n-1-i)//d)*d
            long[i%d]+=max(0,(last-max(p,i+4*d))//d+1)
            short[i%d]+=int(p<=i+3*d<n)
        v+=max(x+(y if j==1 else min(y,2))for x,y in zip(long,short))
    return v
def need(n,j):
    t=target(n)-(12*n-52 if j==1 else 13*n-59)
    assert t>=max(other(n,p,j)for p in range(n)),(n,j,'ordinary family may be empty')
    return {(o,a)for o in range(n-2)for a in range(1,(n+1-o)//2+1)
            if a*(n+1-o-a)+max(other(n,p,j)for p in range(a-1,a+o))>t}

if __name__=='__main__':
    m=Packet()
    for step in (m.axes,m.wing,m.onion,m.ramp,m.centers,m.upper):
        print('Checking',step.__name__,flush=True)
        step()
        print('Collected',len(m.cells),'cells',len(m.actions),'recipes',len(m.piv),'center records',flush=True)
    for n in range(22,70):
        todo=sorted(m.needed(n,n))
        if todo:print(n,*[str(h)+str(j)for _,h,j in todo])
