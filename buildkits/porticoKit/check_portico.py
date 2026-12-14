"""Expand the three small-board lists. With --rerun, regenerate every record from source."""
import argparse, ast, subprocess, sys
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions required")
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--rerun',action='store_true')
a=p.parse_args()
here=Path(__file__).resolve().parent
base=here/'mid56'/'agents'/'algebra'
def read(lines,source):
    records={}
    counts={'fullcastle':54,'portico5':16,'penthouse5':42}
    assert lines[-1].split()[:2]==['Verified' if source=='penthouse5' else 'CHECKED',str(counts[source])]
    for line in lines:
        assert not line.startswith('FAIL')
        if not line.startswith('PASS '):continue
        _,n,h,t=line.split(' ',3)
        n,h=int(n),int(h)
        item=t.rsplit(' ',1)[0]
        if source=='penthouse5':
            gap,extra=ast.literal_eval(item)
            assert gap>0 and extra>=0
            key=n,h,'ALL'
        else:
            mode,*values=item.split()
            numbers=list(map(int,values))
            assert mode in ('ALL','MIN5')
            if source=='fullcastle':
                assert len(numbers)==4 and numbers[int(mode=='MIN5')]>0
                assert all(0<=u<n for u in numbers[2:])
            else:assert len(numbers)==2 and numbers[0]>=0 and numbers[1]>0
            key=n,h,mode
        assert key not in records
        records[key]=item
    assert len(records)==counts[source]
    return records

def table(source):
    rows=read((here/'portico'/(source+'.log')).read_text().splitlines(),source)
    if a.rerun:
        more=subprocess.check_output([sys.executable,'-IBu','check42/'+source+'.py'],cwd=base,text=True)
        assert read(more.splitlines(),source)==rows
    print(source,len(rows),'recomputed' if a.rerun else 'recorded')
    return set(rows)
dense=table('fullcastle')
extra=table('portico5')
all5=table('penthouse5')
assert dense=={(n,h,'ALL' if n<=last else 'MIN5')
       for h,lb,last,ub in [(6,18,24,26),(7,25,31,34),(8,32,39,42),(9,40,48,52),(10,49,58,59)]
       for n in range(lb,ub+1)}
assert extra=={(n,h,mode)
       for h,all_rows,minimum in [(6,[],[27]),(7,[32,33],[35]),(8,[40,41,42],[43,44]),
                                  (9,[49,50,51,52],[53,54]),(10,[59],[])]
       for mode,ns in [('ALL',all_rows),('MIN5',minimum)] for n in ns}
assert all5=={(n,h,'ALL')for h,lo,hi in [(5,18,29),(6,30,30),(7,31,39),(8,40,49),(9,50,59)]
               for n in range(lo,hi+1)}
print('PASS correct domains and positive margins at the asserted thresholds.')
