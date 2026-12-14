"""Regenerate the size-seven and size-eight boxes, without old results."""
import os,sys,argparse,ast,subprocess,re
from collections import Counter
from pathlib import Path
if not __debug__:raise RuntimeError('Enable assertions')
here=Path(__file__).resolve().parent
alg=here.parent
def required():
    for n in range(42,150):
        for k in ([7] if n<=65 else [7,8]):
            for h in range(k,1+(7 if n<=50 else 8 if n<=59 else 10)):
                for j in range(1,4):yield (n,k,h*10+j)
def plan():
    rows=[]
    for i,s in enumerate((here/'coreplan.txt').read_text().splitlines(),1):
        n,k,bits,*cmd=s.split()
        n,k=int(n),int(k)
        cells=[int(v)for v in bits.split(',')]
        folder=next(x for x in (120,80,70,60,42)if x<=n)
        assert re.fullmatch(r'check'+str(folder)+r'/[A-Za-z0-9_]+\.py',cmd[0]),cmd[0]
        assert (alg/cmd[0]).is_file(),cmd
        assert all(x.isdigit()or x in ('--simple','--boost','--gap','--spectrum','--spruce') for x in cmd[1:]),cmd
        assert '--simple' in cmd
        rows.append((i,n,k,cells,cmd))
    assert Counter((n,k,c)for i,n,k,cells,cmd in rows for c in cells)==Counter(required())
    return rows
def validate(row,src,exitcode):
    i,n,k,cells,cmd=row
    got=set(); count=0
    sub=cmd[0]=='check120/certlow.py'
    assert exitcode==0 or (sub and exitcode==2),(i,exitcode,src[-400:])
    for ln in src.splitlines():
        if ln.startswith('PASS Thin('):
            m=re.fullmatch(r"PASS Thin\(N=(\d+), M=(\d+), K=(\d+), U=(\d+), H=(\d+), V=(\d+), through=False, branch=([12]), pair=(True|False)\) Counter\((\{.*\})\) None",ln)
            assert m,ln
            a,b,c,d,h,v,j=map(int,m.groups()[:7])
            assert c==d and h==v
            if m[8]=='True':assert j==2;j=3
            boxes=ast.literal_eval(m[9])['boxes']
        elif ln.startswith('PASS '):
            a,b,c,h,v,j,boxes=map(int,ln.split()[1:8])
        else:continue
        assert n==a==b and k==c and k<=h<=v<=10 and 1<=j<=3 and boxes>=0,ln
        count+=boxes
        got.update(range(10*h+j,10*v+j+1,10))
    assert got>=set(cells),(row,sorted(got),src[-400:])
    return count
def run(row,loadonly=False):
    i,n,k,cells,cmd=row
    subfolder=Path(cmd[0]).parent
    env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1',
             PYTHONPATH=os.pathsep.join(map(str,(subfolder,'.','../../independent/next279/algebra'))))
    launch=cmd[:]
    if sys.platform=='darwin':launch.insert(1,'--side')
    launch=['check42/coreexec.py',*launch,*(['--load-only']if loadonly else [])]
    p=subprocess.run([sys.executable,'-Bu',*launch],cwd=alg,text=True,env=env,stdout=subprocess.PIPE)
    if loadonly:
        assert p.returncode==0 and p.stdout.endswith('Loaded\n'),(row,p.stdout)
        print('Loaded',cmd[0],flush=True)
        return
    if os.environ.get('SHOW_REPLAY'):
        print(p.stdout,flush=True)
    count=validate(row,p.stdout,p.returncode)
    print('PASS',i,n,k,','.join(map(str,cells)),count,flush=True)
def audit(rows,files):
    done=set()
    lookup={i:(n,k,cells)for i,n,k,cells,_ in rows}
    for f in files:
        for s in Path(f).read_text().splitlines():
            if not s.startswith('PASS '):continue
            tag,ii,nn,kk,target,boxes=s.split()
            i,n,k=map(int,(ii,nn,kk))
            assert lookup[i]==(n,k,[int(x)for x in target.split(',')]) and int(boxes)>=0
            done.add(i)
    missing=set(lookup)-done
    assert not missing,sorted(missing)
    print('All required rows replayed',len(done))
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--first',type=int,default=42)
    p.add_argument('--last',type=int,default=149)
    p.add_argument('--line',type=int,nargs='+')
    g=p.add_mutually_exclusive_group()
    g.add_argument('--rerun',action='store_true')
    g.add_argument('--load',action='store_true')
    g.add_argument('--read',nargs='+')
    a=p.parse_args()
    assert 42<=a.first<=a.last<=149
    allrows=plan()
    if a.line: assert min(a.line)>=1 and max(a.line)<=len(allrows)
    rows=[r for r in allrows if a.first<=r[1]<=a.last and (not a.line or r[0]in a.line)]
    assert rows
    if a.read:audit(rows,a.read)
    if a.load or a.rerun:
        names=set()
        for row in rows:
            if a.load and row[4][0] in names:continue
            names.add(row[4][0])
            run(row,a.load)
    mode='Loaded'if a.load else 'Recomputed'if a.rerun else 'Audited'if a.read else 'Scheduled'
    print(mode,len(rows),'invocations covering',sum(len(row[3])for row in rows),'choices')
if __name__=='__main__':main()
