"""Enumerate and replay the 531 size-nine and size-ten leaves for 91 <= n <= 149.
No old transcripts are needed.  Run only on clean source inputs.
"""
from pathlib import Path
from collections import Counter
import os,argparse,ast,re,subprocess,sys
if not __debug__:raise RuntimeError('Assertions are mandatory')
here=Path(__file__).resolve().parent
alg=here.parent
S=alg.parent/'structure'
T=alg.parent.parent/'independent'/'next279'/'vault'/'algebra'
def select(n):
    if n<=119:
        if n<=96 or n in (98,117,118,119):return 'beam80'
        if n in (97,111):return 'arch2'
        if n in (100,102):return 'arch3'
        if n in (105,107):return 'arch4'
        if n in (101,103,106,109,113,115):return 'arch10'
        assert n in (99,104,108,110,112,114,116)
        return 'arches'
    if n==121:return 'beam2'
    if n==122:return 'alpine9'
    if n in (123,127,133):return 'crest9'
    if n in (124,125,128,130,134,135,136,137,139,141):return 'ridge9'
    if n in (129,131):return 'bluff9'
    return 'lodge9'
def ten(n):
    if n<=119:return 'walk80'
    if n==145:return 'stride'
    if n<=132 or n in (134,135,136,144):return 'corridor'
    return 'walk'
def jobs():
    for n in range(91,150):
        flags=['--boost']+(['--simple']if n<=119 else [])
        mixed=['--simple','--boost','--gap']
        yield n,9,[91],S,[select(n)+'.py',*flags,str(n)]
        yield n,9,[92,93],S,['second80.py'if n<=119 else 'b29.py',*flags,str(n)]
        yield n,10,[101,102,103],S,[ten(n)+'.py',*flags,str(n)]
        if n<=119:
            yield n,9,[101,102,103],T,['tall80.py',*mixed,str(n),'9','101','102','103']
        else:
            yield n,9,[101],T,['apex9.py'if n==121 else 'tower.py',*mixed,str(n)]
            for j in (2,3):yield n,9,[100+j],T,['crest.py',*mixed,str(n),str(n),str(j)]
def plan():
    out=[]
    for i,(n,k,b,path,cmd)in enumerate(jobs(),1):
        assert (path/cmd[0]).is_file(),cmd
        out.append((i,n,k,b,path,cmd))
    got=Counter((n,k,j)for i,n,k,b,path,cmd in out for j in b)
    assert got==Counter((n,k,10*h+j)for n in range(91,150)for k in (9,10)for h in range(k,11)for j in (1,2,3))
    return out
def validate(row,src,exitcode):
    i,n,k,b,path,cmd=row
    assert exitcode==0 and 'FAIL ' not in src,(row,exitcode,src[-450:])
    lines=src.splitlines()
    pp=[s for s in lines if s.startswith('PASS ')]
    assert len(pp)==(1 if path==S else len(b)),(row,src[-450:])
    sweep=[s for s in lines if s.startswith('Sweep ')]
    assert len(sweep)==1 and lines[-1]==sweep[0],src[-450:]
    terminal=list(map(int,sweep[0].split()[1:(5 if path==S else 8)]))
    if path==S:
        result=re.fullmatch(r'PASS (\d+) (\d+) \S+ (\{.*\}) None',pp[0])
        assert result and int(result[1])==n and int(result[2])>0,pp[0]
        count=int(result[2])
        assert ast.literal_eval(result[3])['boxes']==count and terminal==[n,n,0,count],sweep
        return count
    count=0;got=set()
    for s in pp:
        a,z,c,h,r,j,boxes=map(int,s.split()[1:8])
        assert (n,n,k,10,10)==(a,z,c,h,r)and 1<=j<=3 and boxes>0,s
        assert ast.literal_eval(s[s.index('{'):])['boxes']==boxes,s
        count+=boxes;got.add(100+j)
    assert got==set(b)and terminal==[n,n,k,10,len(b),len(b),0],(row,got,sweep)
    return count
def run(row,load):
    i,n,k,b,path,cmd=row
    cmd=cmd[:]
    if sys.platform=='darwin':cmd.insert(1,'--side')
    if load:
        argv=['-IBu','-c',"import sys,runpy;sys.path.insert(0,'.');sys.argv=sys.argv[1:];runpy.run_path(sys.argv[0],run_name='_import_only');print('Loaded')",*cmd]
    else:argv=['-Bu',*cmd]
    env={x:v for x,v in os.environ.items()if x not in ('PYTHONHOME','PYTHONPATH','PYTHONOPTIMIZE')}
    cp=subprocess.run([sys.executable,*argv],cwd=path,text=True,env=env,stdout=subprocess.PIPE)
    if load:
        assert cp.returncode==0 and cp.stdout.endswith('Loaded\n'),(cmd,cp.stdout)
        print('Loaded',cmd[0],flush=True)
        return
    if os.environ.get('SHOW_REPLAY'):print(cp.stdout,flush=True)
    count=validate(row,cp.stdout,cp.returncode)
    print('PASS',i,n,k,','.join(map(str,b)),count,flush=True)
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--first',type=int,default=91)
    p.add_argument('--last',type=int,default=149)
    p.add_argument('--line',type=int,nargs='+')
    g=p.add_mutually_exclusive_group()
    g.add_argument('--rerun',action='store_true')
    g.add_argument('--load',action='store_true')
    g.add_argument('--commands',action='store_true')
    g.add_argument('--read',nargs='+')
    a=p.parse_args()
    assert 91<=a.first<=a.last<=149
    allrows=plan()
    if a.line:assert 1<=min(a.line)<=max(a.line)<=len(allrows)
    rows=[r for r in allrows if a.first<=r[1]<=a.last and(not a.line or r[0]in a.line)]
    assert rows
    if a.commands:
        for i,n,k,b,path,cmd in rows:
            print(i,n,k,','.join(map(str,b)),'structure'if path==S else'vault',*cmd)
        return
    if a.read:
        expect={i:(n,k,','.join(map(str,b)))for i,n,k,b,path,cmd in rows}
        seen=set()
        for f in a.read:
            for s in Path(f).read_text().splitlines():
                if not s.startswith('PASS '):continue
                _,ii,nn,kk,c,bb=s.split()
                i=int(ii)
                assert expect[i]==(int(nn),int(kk),c)and int(bb)>0,s
                seen.add(i)
        assert seen==set(expect),sorted(set(expect)-seen)
    if a.rerun or a.load:
        visited=set()
        for r in rows:
            if a.load and r[-1][0] in visited:continue
            visited.add(r[-1][0])
            run(r,a.load)
    mode='Loaded'if a.load else 'Recomputed'if a.rerun else 'Audited'if a.read else'Scheduled'
    print(mode,len(rows),'invocations covering',sum(len(r[3])for r in rows),'choices')
if __name__=='__main__':main()
