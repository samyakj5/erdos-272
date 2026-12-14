"""Single-host third-edition replay with a guarded arm run and strict receipt checks.

Run in the packet directory with assertion-enabled Python 3.11 or later and -IBu.
The run action needs a clean writable source tree. The audit action rechecks that run.
"""
import argparse
import ast
import hashlib
import os
from pathlib import Path
import subprocess
import sys

if not (__debug__ and sys.flags.isolated and sys.dont_write_bytecode and sys.version_info >= (3,11)):
    raise SystemExit('Use Python 3.11 or later with -IBu')
H = Path(__file__).resolve().parent
ROOT = H.parents[2]
TARGET = H / 'fresh4'
GUARD = H / 'guard04180-stage'
LOGS = H / 'fresh4-traces'
PINS = {
    'sources.sha256':'b684e4d6d59ad51f427b5d1a116267ca3889439448645f673db4bcdec03562f3',
    'notes.sha256':'ed8100b88a963f961cc0df92bf480dbd79f0f473ea1472884bb9c62ad6643db5',
    'receipts.sha256':'011e4e870c5da8725f294eccdb3fddc41a1999b67717808ffd07253001cdc001',
    'tables.sha256':'608a5cc883ae23d46d9db43ee671ae1d9e11102666afce9d7825efc5b41c0c3a',
    'supplement.sha256':'caea331568d52c603cb35ae69534247be9d51d62aefa96c53f9562fbb783740c',
    'review4.sha256':'5a44bbdd45d66629b9c740318c361c20e23ea1fb42755e2caece77c7f8cee38e',
    'checkgrid70.py':'a153b4671f0459113008be2805f76edbb2bd7cb0e6c725bf6d9869aefc2146e9',
    'guard04180.py':'784f467d5bc3cc924e46a8f87adec9b57c35508e10c3406c960978939d3f2bca',
    'strict4.py':'2900121b4f5347693d4f10e54590eb383c34eabcbea0fd23e98abc133746ea2c',
}
def digest(path):
    assert path.resolve(strict=True)==path and path.is_file(),path
    return hashlib.sha256(path.read_bytes()).hexdigest()

def pins():
    for name,tag in PINS.items():
        assert digest(H/name)==tag,name
        if name.endswith('.sha256'):
            base=H if name in ('supplement.sha256','review4.sha256') else ROOT
            for line in (H/name).read_text().splitlines():
                wanted,item=line.split('  ',1)
                assert digest(base/item)==wanted,item

def command(*args,save=None):
    print('Running',*args,flush=True)
    cmd=[sys.executable,'-IBu',*map(str,args)]
    if save is None:
        subprocess.run(cmd,cwd=H,check=True)
    else:
        with save.open('xb') as stream:
            subprocess.run(cmd,cwd=H,stdout=stream,check=True)

def grid_command(*args,complete):
    import checkgrid70 as grid
    print('Running',*args,flush=True)
    stdout=subprocess.run([sys.executable,'-IBu',*args],cwd=H,stdout=subprocess.PIPE,check=True).stdout
    sys.stdout.buffer.write(stdout)
    sys.stdout.flush()
    lines=stdout.decode('ascii').splitlines()
    expected=grid.checkpoints(grid.domain(*grid.records(H)))
    if complete:
        grid.validate_audit(lines,expected)
    else:
        start,=[i for i,row in enumerate(lines) if row.startswith('checked 200 ')]
        grid.validate_grid(lines[start:start+7],expected)

def guarded(action,*extra):
    command('guard04180.py',action,'--main',TARGET.name,'--stage',GUARD.name,*extra)

def objects():
    return ''.join(digest(p)+'  '+p.relative_to(ROOT).as_posix()+'\n'
                   for p in sorted(ROOT.rglob('*')) if p.suffix in {'.so','.bc','.dll','.dylib','.pyd','.o'})

def run(workers):
    assert not any(os.path.lexists(p) for p in [TARGET,GUARD,LOGS]),'use a clean source tree'
    assert not objects(),'unexpected compiled objects'
    LOGS.mkdir()
    command('smoke.py','build',min(6,workers),save=LOGS/'build.out')
    command('smoke.py','imports',min(4,workers),save=LOGS/'imports.out')
    before=objects()
    assert before
    (LOGS/'objects.sha256').write_text(before)
    command('edition3.py','plan',save=LOGS/'plan.out')
    command('audit_routes4.py',LOGS/'plan.out')
    TARGET.mkdir()
    guarded('run','--schedulers-idle','--install-after-run')
    guarded('audit')
    assert {p.name for p in TARGET.iterdir()}=={'04180.log'}
    command('edition3.py','run','--workers',workers,'--out',TARGET.name,save=LOGS/'progress.out')

def traces(jobs,strict,fastfern,portable):
    plan=strict.read(LOGS/'plan.out')
    assert len(plan)==9815 and plan[0].startswith('JOBS 9814 of 9814 ')
    ranks={str(i):c for c,(i,j)in jobs.items()}
    def launch(i,j,source):
        args=j.argv
        if portable.legacy(j) or fastfern.applicable(j):
            args=(*args[:-3],'--fast84','--fast104',*args[-3:])
        return j.subdir,args
    for c,(i,j) in jobs.items():
        d,args=launch(i,j,None)
        assert plan[i]==' '.join((c,j.family,str(j.estimate),d,*args)),c
    lines=strict.read(LOGS/'progress.out')
    assert lines[0]==plan[0] and lines[-1].startswith('COMPLETE all k4 local arithmetic.')
    assert lines[-2].startswith('TOTAL ') and ast.literal_eval(lines[-2][6:].split(' time ')[0])=={'PASS':9813,'RESUME':1}
    started=set()
    done=set()
    size=0
    for record in strict.chunks(lines[1:-2]):
        size+=len(record)
        for tag,c in strict.decode(record,'edition3',jobs,ranks,launch):
            assert c!='04180' and tag in {'START','DONE'}
            if tag=='START':
                assert c not in started,c
                started.add(c)
            else:
                assert c in started and c not in done,c
                done.add(c)
    assert size==sum(len(line)+1 for line in lines[1:-2]),'unrecognized trace lines'
    assert started==done==jobs.keys()-{'04180'}

def audit(new):
    import strict4 as strict
    import replay,fastfern,portable
    assert digest(LOGS/'objects.sha256')==hashlib.sha256(objects().encode()).hexdigest()
    guarded('audit')
    jobs={j.code:(i,j) for i,j in enumerate(replay.schedule(),1)}
    assert len(jobs)==9814
    traces(jobs,strict,fastfern,portable)
    before=strict.inventory(TARGET,jobs,True)
    assert len({x[:2]for x in before.values()})==9814
    assert set(GUARD.iterdir())=={GUARD/'04180.json',GUARD/'04180.log'}
    rows=[]
    for c,(i,j) in jobs.items():
        p=TARGET/(c+'.log')
        assert before[c][2]==(2 if c=='04180' else 1),c
        report=strict.read(p)
        try:
            replay.check(j,p)
            strict.compare(j,report,replay.R)
            if j.family=='split61':
                assert Path(report[-1].split()[-1])==TARGET/(c+'.pending')
        except Exception as exc:
            raise RuntimeError('Review receipt '+c+' '+j.family) from exc
        rows.append(f'{i}\t{c}\t{j.family}\t{digest(p)}\n')
    index=''.join(rows)
    report=LOGS/'audit.out'
    if new:
        command('edition3.py','audit','--out',TARGET.name,save=report)
    else:
        grid_command('edition3.py','audit','--out',TARGET.name,complete=True)
    strict.audittext(report,True)
    command('checkgrid70.py',report)
    pins()
    assert before==strict.inventory(TARGET,jobs,True),'changed during audit'
    assert digest(LOGS/'objects.sha256')==hashlib.sha256(objects().encode()).hexdigest()
    output=LOGS/'index.tsv'
    if new:
        with output.open('x') as f:f.write(index)
    assert digest(output)==hashlib.sha256(index.encode()).hexdigest()
    print('PASS guarded third-edition local arithmetic, 9814 receipts, index SHA256',digest(output))
    print('The two high-h companion proofs are separate obligations.')

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('action',choices=['fast','run','audit'])
    ap.add_argument('--workers',type=int,default=1)
    a=ap.parse_args()
    assert 1<=a.workers<=64 and H==Path.cwd()
    pins()
    sys.path.insert(0,str(H))
    import guard04180
    guard04180.guarded(H.parent)
    if a.action=='fast':
        grid_command('review4.py',complete=False)
        return
    if a.action=='run':
        grid_command('review4.py',complete=False)
        run(a.workers)
    audit(a.action=='run')

if __name__=='__main__':
    main()
