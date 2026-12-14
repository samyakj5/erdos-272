"""Inspect source identities, repeat the four direct ranges, or regenerate all stages."""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
ROOT=Path(__file__).resolve().parent
PROGRAM='agents/algebra/check42/highplay.py'
MEDIUM='agents/pairs/medium-steps.log'
FILTERS={80:{80,89},81:{81,82,83},84:{84,85,86,87,88}}
def read_manifest(name):
    answer={}
    for line in (ROOT/name).read_text('ascii').splitlines():
        digest,key=line.split('  ',1)
        assert len(bytes.fromhex(digest))==32
        assert key not in answer and not Path(key).is_absolute() and '..' not in Path(key).parts
        answer[key]=digest
    return answer

def require(data,key,digests):
    actual=sha256(data).hexdigest()
    if actual!=digests[key]:
        raise ValueError(f'{key} gave {actual}, expected {digests[key]}')

def stages(root):
    funcs=runpy.run_path(str(root/PROGRAM))
    rows=list(funcs['jobs']())
    assert len(rows)==56
    return rows

def layout(sources,expected):
    planned={MEDIUM,*[f'agents/structure/a{x}.res' for x in FILTERS],'agents/structure/clearB.in'}
    for task in stages(ROOT):
        script=(task.cwd/task.cmd[2]).resolve().relative_to(ROOT).as_posix()
        assert script in sources,script
        for dest in (task.dst,task.err):
            if dest is not None:
                key=dest.relative_to(ROOT).as_posix()
                assert key not in planned
                planned.add(key)
    assert planned==set(expected) and len(planned)==83
    print('Verified source inventory and 56-stage schedule.')

def environment():
    env=os.environ.copy()
    for k in ('PYTHONPATH','PYTHONHOME','PYTHONOPTIMIZE','GOFLAGS'):
        env.pop(k,None)
    env.update(GOPROXY='off',GOSUMDB='off',GOWORK='off',GOTOOLCHAIN='local',
               CGO_ENABLED='0',GOMAXPROCS='1',GOENV='off',GO111MODULE='off',
               PYTHONDONTWRITEBYTECODE='1')
    return env

def prices():
    # No case-solver data are used in these local price checks.
    s=ROOT/'agents/structure'
    a=ROOT/'agents/algebra'
    p=ROOT/'agents/pairs'
    source='import sys;sys.path.insert(0,".");import strong;strong.Q[12]=78;strong.verify_prices()'
    subprocess.run([sys.executable,'-IB','-c',source],cwd=p,env=environment(),check=True)
    for path,ending in (
        (a/'audit_prices.py','all price checks passed'),
        (a/'active.py','all active-label prices passed'),
        (a/'prices3.py','all higher prices verified'),
        (s/'audit99.py','Size 12 at price 99 passed'),
        (s/'audit120.py','Size 13 at price 120 passed')):
        # Executing in an explicit local search path also works in isolated mode.
        worker='import runpy,sys;sys.path.insert(0,".");runpy.run_path(sys.argv[1],run_name="__main__")'
        cp=subprocess.run([sys.executable,'-IB','-c',worker,path.name],
                          cwd=path.parent,env=environment(),check=True,
                          stdout=subprocess.PIPE,text=True)
        assert cp.stdout.splitlines()[-1]==ending,path.name
        print(ending,flush=True)

def links(root,arithmetic,cells):
    hp=runpy.run_path(str(root/PROGRAM))
    assert len(hp['plan']())==56
    check=runpy.run_path(str(root/'agents/structure/ledger79.py'))
    assert len(check['verify79']())==280
    arithmetic['linkage'](root,cells)

def replay(work,sources,expected,arithmetic,cells):
    if work.exists():
        raise ValueError('Choose a new work directory')
    work.mkdir(parents=True)
    for key in sources:
        if key.endswith(('.go','.py')):
            dest=work/key
            dest.parent.mkdir(exist_ok=True,parents=True)
            shutil.copyfile(ROOT/key,dest)
    pending=dict(expected)
    def save(path,data):
        key=path.relative_to(work).as_posix()
        require(data,key,pending)
        pending.pop(key)
        with path.open('xb') as f:
            f.write(data)
    env=environment()
    print('Regenerating the prerequisite step table.',flush=True)
    medium=subprocess.run(['go','run','medium-steps.go'],cwd=work/'agents/pairs',
                          env=env,stdout=subprocess.PIPE,check=True)
    save(work/MEDIUM,medium.stdout)
    s=work/'agents/structure'
    for i,job in enumerate(stages(work),1):
        if job.dst.name=='a80.in':
            lines=(s/'hi89.res').read_bytes().splitlines(keepends=True)
            for bucket,boards in FILTERS.items():
                save(s/f'a{bucket}.res',b''.join(t for t in lines
                         if t.startswith(b'fail ') and int(t.split()[1])in boards))
        if job.dst.name=='lateB.in':
            save(s/'clearB.in',(s/'fixB.in').read_bytes())
        stdin=job.src.read_bytes() if job.src else b''
        cp=subprocess.run(job.cmd,cwd=job.cwd,env=env,input=stdin,capture_output=True)
        if cp.returncode!=job.status:
            raise RuntimeError((i,job.dst.name,cp.returncode,cp.stderr[-900:]))
        save(job.dst,cp.stdout)
        if job.err is not None:
            save(job.err,cp.stderr)
        print('Matched',i,job.dst.name,flush=True)
    assert not pending,sorted(pending)
    links(work,arithmetic,cells)
    print('Matched all 83 generated files and completed the linkage checks.')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    group=parser.add_mutually_exclusive_group()
    group.add_argument('--full',action='store_true',help='run all price checks and stages')
    group.add_argument('--prices',action='store_true',help='also run local price checks')
    group.add_argument('--plan',action='store_true',help='print the 56 stages')
    parser.add_argument('--keep',type=Path,help='new output directory for --full')
    args=parser.parse_args()
    if args.keep is not None and not args.full:
        parser.error('--keep needs --full')
    sources=read_manifest('SHA256SUMS')
    for key in sources:
        require((ROOT/key).read_bytes(),key,sources)
    expected=read_manifest('EXPECTED.sha256')
    layout(sources,expected)
    arithmetic=runpy.run_path(str(ROOT/'arithmetic.py'))
    cells=arithmetic['direct']()
    if args.plan:
        for i,job in enumerate(stages(ROOT),1):
            print(i,Path(job.cmd[2]).name,*job.cmd[3:],
                  ('< '+job.src.name)if job.src else '', '>',job.dst.name,'status',job.status)
    if args.prices or args.full:
        prices()
    if args.full:
        if args.keep is not None:
            replay(args.keep.resolve(),sources,expected,arithmetic,cells)
        else:
            with TemporaryDirectory() as temp:
                replay(Path(temp).resolve()/'work',sources,expected,arithmetic,cells)

if __name__=='__main__':
    main()
