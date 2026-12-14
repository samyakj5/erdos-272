"""Offline verification driver. Each named solver starts in a clean interpreter."""
from collections import Counter
from pathlib import Path
import argparse,os,re,subprocess,sys
if not __debug__ or sys.version_info<(3,11):raise RuntimeError('Python 3.11+ and assertions required')
R=Path(__file__).resolve().parent
D=R/'independent/assembled150'
A=D/'algebra'
S=D/'structure'
P=D/'pairs'
B=D/'review/band150'
H=R/'proof/large/high'
W=R/'proof/large/minima/window'
U=W.parent/'scalar'
K=R/'agents/structure/four_packet'
GO=dict(os.environ,GOPROXY='off',GOSUMDB='off',GOTOOLCHAIN='local',GO111MODULE='off',CGO_ENABLED='0',GOMAXPROCS='1')
# Several historical modules assume the script's directory is importable.
BOOT='import runpy,sys,pathlib;sys.argv=sys.argv[1:];sys.path.insert(0,str(pathlib.Path(sys.argv[0]).parent));runpy.run_path(sys.argv[0],run_name="__main__")'

def launch(path,*args,live=False,err=False):
    cmd=['go','run','-p','1',path.name] if path.suffix=='.go' else [sys.executable,'-IBu','-c',BOOT,str(path),*map(str,args)]
    print('Running',path.relative_to(R),*args,flush=True)
    r=subprocess.run(cmd,check=True,cwd=path.parent,env=GO,stdout=None if live else subprocess.PIPE,
                     stderr=subprocess.PIPE if err else None)
    if live:return
    if err:
        assert not r.stdout,(path.name,'unexpected residual targets',r.stdout[:100])
        return r.stderr
    return r.stdout

def same(output,log):
    assert output==log.read_bytes(),('receipt changed',log.name)
    print('Matched',log.name,flush=True)

def tables():
    launch(R/'gaps.py',live=True)
    same(launch(H/'window.go'),H/'window.log')
    same(launch(H/'prices.py',D),H/'prices.log')
    for name in ['nextcheck','strong']:
        same(launch(P/(name+'.py')),P/(name+'.log'))
    for directory,names in [(A,'audit_prices active prices3 audit63 auditTail10 exact5'),
                            (S,'price97 audit97 audit99 audit120 auditTail auditTail11')]:
        for name in names.split():
            # Counters and sets in diagnostic lines can be displayed in different orders.
            # The mathematical tests are inside the verifier, with assertions enabled.
            launch(directory/(name+'.py'),live=True)

def high():
    for name in ['descents','short']:
        same(launch(H/(name+'.py'),D),H/(name+'.log'))

def contacts():
    same(launch(B/'structural.py'),B/'structural.log')

def special():
    for job,record,params in [
        ('block11','block11','150,162,11,11,20 163,163,11,11,6 164,168,11,11,20'),
        ('dualcost','dual12','199,209,12,12,25'),
        ('split13','split13','210,257,13,13,400'),
        ('split14','split14','210,239,14,16,400 240,257,14,15,400')]:
        same(launch(S/(job+'.py'),*params.split(),err=True),S/(record+'.log'))
    for name,a,b in [('eleven',169,186),('twelve',210,257)]:
        rows=launch(S/(name+'.py'),a,b).decode().splitlines()
        assert [int(re.fullmatch(r'Passed (\d+) \d+ \{.*\}',s)[1])for s in rows]==list(range(a,b+1))
        assert rows==(S/(name+'.log')).read_text().splitlines(),name
        print(*rows,sep='\n',flush=True)

def small():
    same(launch(U/'scalar.py'),U/'scalar.log')
    assert launch(W/'fourhigh.py').strip()==b'PASS 256 triples, 1536 tests, 2556 geometry calls'
    same(launch(K/'short.py'),K/'short.log')
    same(launch(W/'highwindow.py'),W/'highwindow.log')
    launch(W/'audit.py',live=True)
    for name in ['sixhigh','lowfive']:
        same(launch(A/(name+'.py')),A/(name+'.log'))

def early():
    launch(B/'recheck.py','--all',live=True)

def late_jobs():
    for n in [270,271]:
        yield 'checkband','prior',n,n,6,14
    for n in [272,274,276,278]:
        for k,l in [(6,13),(14,14)]:
            yield 'checkband','prior',n,n+1,k,l
    for n in range(258,270,2):
        yield 'slices',n,n+1,6,10,15,550000
        yield 'checkband','narrow',n,n+1,11,12
    for n in range(258,270):
        if n!=265:yield 'checkband','narrow',n,n,13,14
    yield 'bridge',265,265,13,14,15,650000
    for n in [280,284,290]:yield ('cert'+str(n),)

def late():
    # Some original main blocks print unresolved trials but do not set a nonzero
    # exit status. Parse every fresh result independently of that exit status.
    sys.path.insert(0,str(D/'review'))
    import cover
    counts=Counter()
    boxes=0
    for name,*args in late_jobs():
        lines=launch(A/(name+'.py'),*args).decode().splitlines()
        print(*lines,sep='\n',flush=True)
        if name.startswith('cert'):
            summary=lines.pop().split()
            assert summary[0]=='Verified'
        elif name=='checkband':
            summary=lines.pop().split()
            assert summary==['Checked',*map(str,args),'15',summary[-1]]
        else:summary=None
        group=[]
        subtotal=0
        for line in lines:
            group.append(line)
            if line.startswith('Trial '):
                seen,num=cover.inspect(group)
                counts.update(seen)
                subtotal+=num
                group=[]
        assert not group and subtotal>0
        if summary:assert int(summary[-1])==subtotal
        boxes+=subtotal
    wanted=Counter((n,k,h,r) for n in range(258,300) for k in range(6+int(n>=284),15)
                   for h in range(k,16) for r in (1,2))
    assert counts==wanted and len(wanted)==4216
    print('Successful fresh trials',len(wanted),'choices',boxes,'boxes')

def audit():
    same(launch(H/'replay.py',D),H/'replay.log')

def original_table():
    same(launch(P/'medium-steps.go'),P/'medium-steps.log')

if __name__=='__main__':
    main=[tables,high,contacts,special,small,early,late]
    methods={f.__name__:f for f in [*main,audit,original_table]}
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mode',choices=['all',*methods])
    opt=parser.parse_args()
    launch(R/'check.py',live=True)
    for stage in main if opt.mode=='all' else (methods[opt.mode],):
        stage()
        print('Completed',stage.__name__,flush=True)
