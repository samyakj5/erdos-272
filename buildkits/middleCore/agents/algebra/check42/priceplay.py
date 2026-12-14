"""Direct local price and shape tests and separate accelerator regressions."""
import os,sys,subprocess,time,argparse
from pathlib import Path
if not __debug__:raise RuntimeError('Enable assertions.')
here=Path(__file__).resolve().parent
A=here.parent
S=A.parent/'structure'
I=A.parent.parent/'independent'
F=I/'next279'/'algebra'
side=['--side'] if sys.platform=='darwin' else []
flags=['--simple','--boost','--gap',*side]
def jobs():
    for name in ('audit_prices','active','prices3','audit63','audit48','audit17','figaudit','arm_verify','arm2_verify'):
        yield A,'plain',[name+'.py']
    for name in ('exact5','auditTail10','auditTail11','auditTail','audit97','audit99','audit120','price97',
                 'price9','permit9','repeat9','price80','priceArch','priceArch3','discount8'):
        yield S,'isolated',[name+'.py']
    for name in ('check60/shapes.py','check60/threshold.py --simple','check42/castle12.py 22 76',
                 'check42/castle11.py 22 68','check42/castle69.py 69','check42/primaryplain.py --simple'):
        yield A,'isolated',name.split()
    for n in (42,60,70,80,120):
        d='check'+str(n)
        yield A,d,[d+'/arithmetic.py','--simple',*side]
    for d,name in [('check80','check80/billcheck'),('check120','check120/extras'),('check120','check120/elmaudit'),
                   ('check80','tapestry'),('check80','quill'),('check80','plum'),('check80','sycamore')]:
        yield A,d,[name+'.py',*flags]
    for n in (42,60,70,80,120):
        d='check'+str(n)
        count='900' if n==120 else'450'
        yield A,d,[d+'/reactor.py',count]
        yield A,d,[d+'/atlas.py','--simple','--boost',*side,'--audit',count]
        if n!=120:yield A,d,[d+'/flank.py','--simple','--boost',*side,'--audit']
def execute(row,i):
    cwd,mode,cmd=row
    t=time.monotonic()
    env={k:v for k,v in os.environ.items() if k not in ('PYTHONPATH','PYTHONHOME','PYTHONOPTIMIZE')}
    if mode.startswith('check'):
        env['PYTHONPATH']=os.pathsep.join(map(str,(A/mode,A,F)))
        if mode=='check42':cmd=['check42/coreexec.py',*cmd]
    args=[sys.executable,('-IBu'if mode=='isolated' else'-Bu'),*cmd]
    cp=subprocess.run(args,cwd=cwd,env=env,capture_output=True,text=True)
    if cp.returncode:
        print('FAIL',i,cmd,cp.stdout[-240:],cp.stderr[-640:],flush=True)
        return False
    lines=cp.stdout.splitlines()
    if i in (3,4):assert 'all higher prices verified' in lines
    if i==25:assert lines[-1]=='Checked 20 tables'
    if i==26:assert lines[-1]=='checked 12997 failures 0'
    if i in (27,28):
        first,last=(22,76)if i==27 else (22,68)
        assert {int(s.split()[1]) for s in lines if s.startswith('PASS ')and int(s.split()[2])>0}==set(range(first,last+1))
        assert lines[-1].split()[:3]==['CHECKED',str(last-first+1),'0']
    if i==29:assert lines[-1].split()[:6]==['PASS','69','125','5','34','0']
    if i==30:assert [s for s in lines if s.startswith('Checked')]==['Checked 1526 failures 0','Checked 2753 failures 0']
    print('PASS',i,row[2][0],round(time.monotonic()-t,3),lines[-1][:85]if lines else'',flush=True)
    return True
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--line',nargs='+',type=int)
    p.add_argument('--rerun',action='store_true')
    p.add_argument('--read',nargs='+')
    a=p.parse_args()
    assert not a.rerun or not a.read
    rows=list(jobs())
    assert len(rows)==56
    ids=a.line or list(range(1,len(rows)+1))
    assert 1<=min(ids)<=max(ids)<=len(rows)
    for i in ids:
        d,mode,c=rows[i-1];assert(d/c[0]).is_file()
    if a.rerun:
        bad=[i for i in ids if not execute(rows[i-1],i)]
        if bad:raise ValueError(bad)
    elif a.read:
        got=set()
        for f in a.read:
            for s in Path(f).read_text().splitlines():
                if not s.startswith('PASS '):continue
                _,ii,worker,seconds,*_=s.split()
                i=int(ii)
                assert i in ids and rows[i-1][2][0]==worker and float(seconds)>=0
                got.add(i)
        assert got==set(ids),sorted(set(ids)-got)
    else:
        for i in ids:
            d,mode,c=rows[i-1]
            print(i,d.name,mode,*c)
        return
    print('Regenerated'if a.rerun else'Checked',len(ids),'tests')
if __name__=='__main__':main()
