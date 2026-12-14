"""Optional reviewer checks for the third four-point packet.

The default checks recorded outputs, source coverage and several independently
implemented small finite calculations. --fresh additionally builds and runs
the complete arithmetic in a new or resumed directory. --audit checks a
completed directory. See REVIEW4.md for the companion hypotheses.
"""
from pathlib import Path
import argparse,hashlib,subprocess,sys,tempfile

if not __debug__:raise RuntimeError('enable assertions')
if sys.version_info<(3,10):raise RuntimeError('use Python 3.10+')
base=Path(__file__).resolve().parent

def action(*args,record=None):
    print('Running',' '.join(map(str,args)),flush=True)
    command=[sys.executable,'-IBu',*map(str,args)]
    subprocess.run(command,cwd=base,check=True,stdout=record)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    opt=p.add_mutually_exclusive_group()
    opt.add_argument('--fresh',type=Path,metavar='DIR',help='build and run the full arithmetic, resuming validated outputs if the directory exists')
    opt.add_argument('--audit',type=Path,metavar='DIR',help='require every result of a completed arithmetic run')
    p.add_argument('--workers',type=int,default=1,help='parallel jobs in a full run')
    p.add_argument('--pure',metavar='A:B',help='also compare Python-only traces on the common procedure for 70 <= A <= B <= 181')
    a=p.parse_args()
    assert 1<=a.workers<=64
    for line in (base/'review4.sha256').read_text().splitlines():
        digest,name=line.split('  ',1)
        assert Path(name).name==name
        assert hashlib.sha256((base/name).read_bytes()).hexdigest()==digest,name
    if a.pure:
        lo,hi=map(int,a.pure.split(':'));assert 70<=lo<=hi<=181
    action('verify.py')
    with tempfile.TemporaryDirectory()as directory:
        plan=Path(directory)/'schedule.txt'
        with plan.open('w')as output:action('edition3.py','plan',record=output)
        action('audit_routes4.py',plan)
    action('audit_small4.py')
    action('audit_onion4.py')
    action('grid70audit.py')
    if a.pure:
        for n in range(lo,hi+1):action('common_python4.py',n,n)
    print('PASS retained records, index coverage, shape and registration checks, and supplemental integer inequalities.')
    root=a.fresh or a.audit
    if root is None:
        print('The full arithmetic has not been rerun by this command.')
    else:
        root=root.resolve()
        if a.fresh:
            action('smoke.py','build',min(a.workers,6))
            action('smoke.py','imports',min(a.workers,4))
            action('edition3.py','run','--workers',a.workers,'--out',root)
        action('edition3.py','audit','--out',root)
        print('PASS full set of indexed arithmetic results.')
    print('For n >= 70 the result still uses lg:high and prop:pairs-pre.')
if __name__=='__main__':main()
