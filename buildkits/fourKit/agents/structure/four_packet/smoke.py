"""Compile and import the selected programs in a fresh extracted packet.

This tests dependencies, not the mathematical result. Use one stage per invocation.
Run from an isolated extract only. Compiler products land next to their sources.
"""
import csv,sys,shlex,subprocess
from pathlib import Path
here=Path(__file__).resolve().parent
root=here.parents[2]
mac=sys.platform=='darwin'
if not __debug__:raise RuntimeError('assertions required')
def table(tag):
    with (here/(tag+'.tsv')).open(newline='') as f: yield from csv.DictReader(f,delimiter='\t')
def build():
    yield str(here.relative_to(root)),[sys.executable,"-IBu","splitramp.py","build"]
    bc=['/opt/homebrew/opt/llvm/bin/clang++','-O3','-std=c++17','-ffreestanding','-nostdinc','-fno-exceptions','-fno-stack-protector','-fno-math-errno','-emit-llvm','-c']
    for row in table('build'):
        d=row['directory']
        a=shlex.split(row['command'])
        if mac and a[0]=='c++':
            name=Path(a[-3])
            assert name.suffix=='.cpp' and a[-2]=='-o'
            a=bc+[str(name),'-o',str(name.with_suffix('.bc'))]
        yield d,a
    if mac:
        for d in ('agents/algebra/check42','independent/side42b','independent/next279/fjord/algebra','independent/next279/shoal/algebra'):
            for name in ('corr','sharp'):
                yield d,bc+[name+'.cpp','-o',name+'.bc']
def imports():
    seen=set()
    for row in table('runs'):
        d=row['directory']
        _,_,name,*args=shlex.split(row['command'])
        if (d,name)in seen:continue
        seen.add((d,name))
        if mac and '--simple' in args:args.insert(0,'--side')
        if name=='ranges.py':name,args='check.py',[]
        prefix='import sys,runpy;sys.path.insert(0,".");'
        if d=='agents/structure' and name.startswith(('balcony','sweep144')) and int(args[-3])<60:
            prefix+='sys.path.insert(0,"four_packet");import portable;sys.meta_path.insert(0,portable.Select());'
        yield d,[sys.executable,'-IB','-c',prefix+'sys.argv=sys.argv[1:];runpy.run_path(sys.argv[0])',name,*args]
    for d in sorted({row['driver'] for row in table('pivots')}):
        f='agents/pairs/gap22/quad/'+d
        yield f,[sys.executable,'-IB','-c','import sys;sys.path.insert(0,".");import check;assert callable(check.task)','check.py']
def main(stage,workers=1):
    failed=[]
    from concurrent.futures import ThreadPoolExecutor
    import os
    tasks=list( {'build':build,'imports':imports}[stage]())
    def work(index):
        count=index+1
        d,a=tasks[index]
        desc=(count,d,a[-1]if stage=='build'else a[4])
        p=subprocess.run(a,cwd=root/d)
        print('PASS'if p.returncode==0 else 'FAIL',*desc,flush=True)
        if p.returncode!=0:failed.append(desc)
    assert 1<=workers<=64
    count=len(tasks)
    with ThreadPoolExecutor(workers) as pool:
        list(pool.map(work,range(count)))
    print('SUMMARY',stage,count,'failed',len(failed),failed)
    if failed:raise SystemExit(1)
if __name__=='__main__':main(sys.argv[1],*map(int,sys.argv[2:]))
