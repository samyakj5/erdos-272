"""Repeat exactly the two preliminary high-h descents on boards 150 through 299."""
import sys
from pathlib import Path
if not __debug__:raise RuntimeError("Assertions required")
base=Path(sys.argv[1] if len(sys.argv)>1 else ".").resolve()
sys.path.insert(0,str(base/"pairs"))
import medium,below
def run(test,cases):
    seen=set()
    for n,h in cases:
        assert (n,h) not in seen
        assert test(n,h),(n,h)
        seen.add((n,h))
    return seen
mediumcases=((n,h) for n in range(150,300) for h in range((41,35,32,30,29,28)[(n-150)//25],n//2+2))
bands=[(150,159,32,40),(160,169,30,40),(170,179,26,40),(180,199,25,34),
       (200,209,23,31),(210,219,22,31),(220,226,21,31),
       (227,247,20,31),(248,299,19,29)]
belowcases=((n,h) for a,b,t,u in bands for n in range(a,b+1) for h in range(t,u+1))
left=run(medium.works,mediumcases)
right=run(below.improved,belowcases)
press={(n,h) for a,b,t,u in bands for n in range(a,min(b,209)+1) for h in range(16,t)}
short={(n,h) for a,b,t,u in bands for n in range(max(a,210),b+1) for h in range(16,t)}
allcases={(n,h) for n in range(150,300) for h in range(16,n//2+2)}
assert left|right|press|short == allcases
assert len(press)==650 and len(short)==335
assert not (left|right)&(press|short)
print('medium',len(left),'below',len(right),'overlap',len(left&right))
print('pressure',len(press),'short',len(short),'all',len(allcases))
