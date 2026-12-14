"""Exact replay of large h for 70 <= n <= 149.

Each worker reads previously recorded intermediate inputs and regenerates a
named output. With all rows checked, every use of an earlier file has a
corresponding regeneration. Jobs have no side effects on those files.
"""
import argparse,itertools,os,subprocess,sys,time
from pathlib import Path
from collections import Counter, namedtuple
if not __debug__:raise RuntimeError('Assertions are mandatory.')
here=Path(__file__).resolve().parent
S=here.parent.parent/'structure'
I=S.parent.parent/'independent'
V=I/'vault119'
Job=namedtuple('Job','cwd cmd src dst err status')
def jobs():
    def py(cmd,dst,err=None,cwd=S):
        return Job(cwd,[sys.executable,'-IBu',*cmd.split()],None,cwd/dst,cwd/err if err else None,0)
    def go(name,src,dst,left=False,cwd=S):
        return Job(cwd,['go','run',str(S/(name+'.go'))],cwd/src if src else None,cwd/dst,None,int(left))
    for m in ('boost','boost119','stage119','tail119'):
        yield go(m,None,m+'.tab')
    yield py('prelim79.py','prelim79.log')
    yield py('over79.py 70,79,11,41,210','over79.in','over79.err')
    yield py('orbit79.py 70,79,23,41,240','attic79.in','attic79.err')
    yield go('pivot79','attic79.in','attic79.res',True)
    yield py('garden79.py attic79.in attic79.res 70 79 6 2','hi79.in','hi79.err')
    yield go('lanes79','hi79.in','hi79.res',True)
    yield py('dry79.py hi79.res','heron79.in','heron79.log')
    yield py('canal79.py 70 79 11 22 8 3','canal79.in','canal79.log')
    yield go('lanes79','canal79.in','canal79.res',True)
    yield py('summit79.py canal79.res','summit79.in','summit79.log')
    yield go('cliff79','summit79.in','summit79.res',True)
    yield py('selectgust.py summit79.in summit79.res','summit79a.in')
    yield go('cliff79','summit79a.in','summit79a.res')
    yield py('prelim119.py','prelim119.log')
    yield py('over119.py 80,119,11,61,310','over119.in','over119.err')
    yield py('orbit119.py 80,119,23,61,250','attic119.in','attic119.err')
    yield go('pivot119','attic119.in','attic119.res')
    yield py('../../agents/structure/orbit119.py 80,119,11,22,250','in1','err1',V)
    yield go('pivot119','in1','out1',True,V)
    yield py('refine.py in1 out1 100 119 2 2','in2','err2',V)
    yield go('pivot119','in2','out2',True,V)
    yield py('garden119.py ../../independent/vault119/in2 ../../independent/vault119/out2 113 113 3 1',here/'hi113.in',here/'hi113.err')
    yield go('lanes119',here/'hi113.in',here/'hi113.res')
    for d,e in ((112,'garden119.py @2 100 112 3 1'),(99,'launch119.py @1 96 99 6 2'),
                (95,'garden119.py @1 90 95 6 2'),(89,'garden119.py @1 80 89 6 2')):
        for i in (1,2):e=e.replace('@'+str(i),f'../../independent/vault119/in{i} ../../independent/vault119/out{i}')
        yield py(e,f'hi{d}.in',f'hi{d}.err')
        yield go('lanes119',f'hi{d}.in',f'hi{d}.res',d!=112)
    yield py('river119.py hi99.res hi95.res','r90.in','r90.err')
    yield go('shore119','r90.in','s90.res')
    for d in (80,81,84):
        yield py(f'river119.py a{d}.res',f'a{d}.in',f'a{d}.err')
        yield go('shore119',f'a{d}.in',f's{d}.res',True)
    yield py('fix119.py s84.res s80.res','fixA.in','fixA.log')
    yield go('fixed119','fixA.in','fixA.res',True)
    yield py('redo119.py A','clearA.in')
    yield go('clear119','clearA.in','clearA.res',True)
    yield py('fade119.py A','lateA.in')
    yield go('late119','lateA.in','lateA.res')
    yield py('fix119.py s81.res','fixB.in','fixB.log')
    yield go('clear119','fixB.in','clearB.res',True)
    yield py('fade119.py B','lateB.in')
    yield go('late119','lateB.in','lateB.res')
    yield py('pre149.py','pre149.log')
    yield py('gate149.py 120,149,11,18,140 120,149,19,30,600','gate149.in','gate149.log')
    yield go('pivot','gate149.in','gate149.res')
def plan():
    alljobs=list(jobs())
    assert len({J.dst for J in alljobs})==len(alljobs)
    for i,J in enumerate(alljobs,1):
        for p in (J.src,J.dst,J.err,J.cwd/J.cmd[2]):
            if p is not None:assert p.is_file(),(i,str(p))
    # Exactly the extra projections created by shell filters, outside jobs().
    lines=(S/'hi89.res').read_bytes().splitlines(True)
    for d,ns in ((80,(80,89)),(81,(81,82,83)),(84,(84,85,86,87,88))):
        assert b''.join(s for s in lines if s.startswith(b'fail ')and int(s.split()[1])in ns)==(S/f'a{d}.res').read_bytes()
    assert (S/'fixB.in').read_bytes()==(S/'clearB.in').read_bytes()
    return alljobs
def compare(data,path):
    old=path.read_bytes()
    if data==old:return
    for i,(a,b)in enumerate(itertools.zip_longest(old.splitlines(),data.splitlines()),1):
        if a!=b:raise AssertionError((path.name,i,a,b))
    raise AssertionError((path.name,'trailing newlines'))
def run(i,J):
    t=time.monotonic()
    env=dict(os.environ,CGO_ENABLED='0',GOMAXPROCS='1',PYTHONDONTWRITEBYTECODE='1')
    for k in ('PYTHONPATH','PYTHONHOME','PYTHONOPTIMIZE'):env.pop(k,None)
    cp=subprocess.run(J.cmd,cwd=J.cwd,env=env,input=J.src.read_bytes()if J.src else b'',capture_output=True)
    assert cp.returncode==J.status,(i,J.dst.name,cp.returncode,cp.stderr[-700:])
    compare(cp.stdout,J.dst)
    if J.err:compare(cp.stderr,J.err)
    print('PASS',i,J.dst.name,round(time.monotonic()-t,2),flush=True)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--line',type=int,nargs='+')
    p.add_argument('--rerun',action='store_true')
    p.add_argument('--keep-going',action='store_true')
    p.add_argument('--read',nargs='+')
    p.add_argument('--commands',action='store_true')
    a=p.parse_args();rows=plan()
    assert int(bool(a.rerun))+int(bool(a.read))+int(bool(a.commands))<=1
    ids=a.line or list(range(1,len(rows)+1))
    assert 1<=min(ids)<=max(ids)<=len(rows)
    if a.read:
        done=set()
        for f in a.read:
            for s in Path(f).read_text().splitlines():
                if s.startswith('PASS '):
                    _,ii,filename,elapsed=s.split()
                    i=int(ii);assert i in ids and filename==rows[i-1].dst.name and float(elapsed)>=0
                    done.add(i)
        assert done==set(ids),sorted(set(ids)-done)
    if a.rerun:
        failed=[]
        for i in ids:
            if not a.keep_going:run(i,rows[i-1]);continue
            try:run(i,rows[i-1])
            except Exception as exc:
                failed.append(i)
                print('FAILED',i,str(exc)[:300],flush=True)
        if failed:raise ValueError(failed)
    if a.commands:
        for i in ids:
            J=rows[i-1]
            print(i,('structure'if J.cwd==S else 'vault119'if J.cwd==V else 'vault'),J.dst.name,
                  Path(J.cmd[2]).name,*J.cmd[3:],(' <'+J.src.name if J.src else ''),J.status)
        return
    print('Checked'if a.read else'Regenerated'if a.rerun else'Scheduled',len(ids),'stages.')
if __name__=='__main__':main()
