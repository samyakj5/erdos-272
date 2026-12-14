"""Re-evaluate the n=120..181 coverage wrapper without native bound accelerators."""
from pathlib import Path
from collections import Counter
import sys,ast
if not __debug__:raise RuntimeError('enable assertions')
here=Path(__file__).resolve().parent
alg=here.parents[2]/'independent/next279/shoal/algebra'
assert len(sys.argv) in (1,3)
lo,hi=(120,181) if len(sys.argv)==1 else map(int,sys.argv[1:])
assert 70<=lo<=hi<=181
sys.path.insert(0,str(alg))
sys.argv[1:]=['--simple','--gap']
import probe44 as v
v.verifier.estimate=v.gates
total=Counter();tasks=0;changed=0
for n in range(lo,hi+1):
    was={}
    for line in (here/f'recheck{n}.log').read_text().splitlines():
        if line.startswith('PASS '):
            a=line.split()
            k=tuple(map(int,(a[4],a[6])))
            assert k not in was
            was[k]=ast.literal_eval(line[line.index('{'):])
    now=Counter();same=0;count=0
    for h in range(4,11+int(n>=150)):
        for j in (1,2,3):
            B=v.march.Slender(n,n,4,4,h,h,False,min(2,j),j==3)
            s,f=v.verifier.prove(B,maxboxes=60000)
            assert f is None,(B,f)
            if dict(s)==was.pop((h,j)):same+=1
            count+=1;now.update(s)
    assert not was
    print('PASS',n,count,'same',same,dict(now),flush=True)
    tasks+=count;changed+=count-same;total+=now
assert 'reactor' not in sys.modules and 'accel_corr' not in sys.modules and 'accel_sharp' not in sys.modules
print('PASS all',lo,hi,'runs',tasks,'different box paths',changed,dict(total))
