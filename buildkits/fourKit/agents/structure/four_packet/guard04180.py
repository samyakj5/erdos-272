"""Private, single-case v3 overlay. Invoke with -IBu from agents/structure/four_packet.
Run the guarded driver only for job 04180, with the original witness implementation.
All main writes use link(2) and refuse an existing destination.
"""
from pathlib import Path
import argparse, ast, hashlib, json, os, subprocess, sys, time

if not __debug__ or not sys.flags.isolated or not sys.dont_write_bytecode:
    raise SystemExit('Use python3 -IBu guard04180.py ...')
SELF=Path(__file__).resolve()
CODE='04180'
ORIG='7374b6910c9e419b6ea5f096ffa566f9bf35479b476e6a5b791b095c46c9b8ae'
GUARD='0189fd0216228870e73d14b29d3c62a0d2d7470db536b1d16a7b6b38b27721d4'
ARGV=('-IBu','range390.py','31','10','1','11')
EXPECTED={
 'sources.sha256':'b684e4d6d59ad51f427b5d1a116267ca3889439448645f673db4bcdec03562f3',
 'tables.sha256':'608a5cc883ae23d46d9db43ee671ae1d9e11102666afce9d7825efc5b41c0c3a',
 'receipts.sha256':'011e4e870c5da8725f294eccdb3fddc41a1999b67717808ffd07253001cdc001',
 'notes.sha256':'ed8100b88a963f961cc0df92bf480dbd79f0f473ea1472884bb9c62ad6643db5',
 'replay.py':'d591a614b6435b9ee4ff8240e53c5343e8c3d021253068fcf7b96ac0b24662b1',
 'pack.py':'e8b5e13b5638d361280dbcdb13771bd9f1231b006bbf9e1b9b540fc128a6efca',
 'runs.tsv':'75a3fb04719527ff699da25614a66d23773eef726cd1d7325ed7c0209c7974b7',
}
def sha(data):return hashlib.sha256(data).hexdigest()
def digest(path):
    assert path.is_file() and not path.is_symlink(),str(path)
    return sha(path.read_bytes())
def guarded(S):
    src=S/'range390.py'
    data=src.read_bytes()
    assert sha(data)==ORIG
    new=data.replace(b'if o<11 and 3*o<n:',b'if o<11 and 3*o+1<n:')
    assert sha(new)==GUARD
    return compile(new,str(src),'exec')
def child():
    S=Path.cwd().resolve()
    code=guarded(S)
    sys.argv=list(ARGV[1:])
    exec(code,{'__name__':'__main__','__file__':str(S/'range390.py')})
def canonical(path):
    return [{**ast.literal_eval(line[line.index('{'):line.rindex('}')+1])}
            for line in path.read_text().splitlines() if line.startswith('PASS ')]
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('action',choices=['plan','run','install','audit'])
    p.add_argument('--main',type=Path,required=True)
    p.add_argument('--stage',type=Path,required=True)
    p.add_argument('--avoid',type=Path,action='append',default=[])
    p.add_argument('--guard',type=int,default=48)
    p.add_argument('--install-after-run',action='store_true')
    p.add_argument('--schedulers-idle',action='store_true',help='Only once all dispatchers have stopped')
    a=p.parse_args()
    assert a.guard>=24 and (not a.install_after_run or a.action=='run')
    H=Path.cwd().resolve()
    S=H.parent
    assert H.name=='four_packet' and S.name=='structure'
    for name,expected in EXPECTED.items():assert digest(H/name)==expected,name
    guarded(S)
    sys.path.insert(0,str(H))
    import replay
    assert replay.H==H
    replay.pack.members()
    replay.portable.compare()
    rows=replay.schedule()
    assert len(rows)==9814
    i,job=next((i,j)for i,j in enumerate(rows)if j.code==CODE)
    assert i+1==875 and job.family=='wing390' and job.argv==ARGV
    assert job.subdir=='agents/structure' and job.original=='agents/structure/j23_31o10.log'
    old=S/'j23_31o10.log'
    replay.check(job,old)
    assert len(canonical(old))==11
    root=a.main.resolve(strict=True)
    assert root.is_dir() and not a.main.is_symlink() and root!=H and root!=S
    assert not a.stage.is_symlink()
    stage=a.stage.resolve()
    assert stage!=root and root not in stage.parents and stage not in root.parents
    assert stage.parent.stat().st_dev==root.stat().st_dev
    peers=[x.resolve(strict=True)for x in a.avoid]
    assert all(x.is_dir() and x not in (stage,root)for x in peers)
    log=job.path(stage)
    target=job.path(root)
    pending=job.path(stage,'.pending')
    metadata=stage/(CODE+'.json')
    binfile=S/('wing390.bc' if sys.platform=='darwin' else 'libwing390.so')
    def provenance():
        return dict(code=CODE,job_argv=list(ARGV),overlay=digest(SELF),driver=ORIG,
                    guarded_driver=GUARD,observation=digest(old),binary=digest(binfile),
                    input_checksums=EXPECTED,python=sys.version,python_path=sys.executable)
    def ready():
        names=set(os.listdir(root))
        claimed={CODE+'.pending',CODE+'.log'}
        if names&claimed:raise SystemExit('STOP main already owns 04180, including possible failed .pending')
        for peer in peers:
            if claimed.intersection(os.listdir(peer)):raise SystemExit('STOP peer already owns 04180: '+str(peer))
        gap=0
        for row in reversed(rows[:i]):
            if row.code+'.pending' in names:break
            if row.code+'.log' not in names:gap+=1
        print('04180 wing390 rank',i+1,'preceding untouched jobs since nearest pending',gap,flush=True)
        if a.schedulers_idle:
            if any(x.endswith('.pending') for x in names):
                raise SystemExit('STOP idle option requires no .pending in main')
        elif gap<a.guard:raise SystemExit('STOP too close to main dispatcher')
    def verify(path):
        assert path.is_file() and not path.is_symlink()
        replay.check(job,path)
        # The guarded path must agree on all eleven complete counter dictionaries.
        assert canonical(path)==canonical(old), 'Counters differ from original. Preserve for review.'
        assert len(path.read_text().splitlines())==12
    def proof():
        assert stage.is_dir() and not stage.is_symlink() and not metadata.is_symlink()
        verify(log)
        meta=json.loads(metadata.read_text())
        assert meta['result']==digest(log) and meta['returncode']==0
        assert meta['inputs']==provenance()
        print('VERIFIED',CODE,'11/11 arms, identical counters, sha256',meta['result'],flush=True)
    if a.action=='plan':
        print(json.dumps(provenance(),sort_keys=True))
        ready()
        print('STAGED' if stage.exists() else 'READY for exclusive new stage')
        return
    if a.action=='run':
        inputs=provenance()
        ready()
        stage.mkdir(exist_ok=False)
        t=time.monotonic()
        with pending.open('xb') as output:
            cp=subprocess.run([sys.executable,'-IBu',str(SELF),'_child'],cwd=S,stdout=output,stderr=subprocess.STDOUT)
            output.flush()
            os.fsync(output.fileno())
        cp.check_returncode()
        verify(pending)
        assert inputs==provenance()
        os.link(pending,log)
        with metadata.open('x')as f:
            json.dump(dict(inputs=inputs,result=digest(log),returncode=0,seconds=time.monotonic()-t),f,indent=2,sort_keys=True)
            f.flush()
            os.fsync(f.fileno())
        pending.unlink()
    proof()
    if a.action=='run' and not a.install_after_run:return
    if a.action!='audit':
        ready()
        if os.path.lexists(job.path(root,'.pending')):raise SystemExit('STOP new main .pending')
        # link(2) never replaces any existing destination, even if the check races.
        os.link(log,target,follow_symlinks=False)
    if os.path.lexists(job.path(root,'.pending')):raise SystemExit('CHECK concurrent .pending. Preserve both files.')
    assert not target.is_symlink() and log.samefile(target)
    verify(target)
    print('LINKED AND AUDITED',target,'one job only, full edition3 audit still required')
if __name__=='__main__':
    if sys.argv[1:]==['_child']:child()
    else:main()
