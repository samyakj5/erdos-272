from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import three79 as t
assert __debug__
lo,hi,h1,h2,t.depth,t.width_step=map(int,sys.argv[1:])
assert 70<=lo<=hi<=79 and 11<=h1<=h2<=22 and t.depth>=1 and t.width_step>=1
for n in range(hi,lo-1,-1):
    for h in range(h2,h1-1,-1):
        t.todo={(0,t.m(n)):set(range(3,7))}
        for p in t.stages:
            t.trial(n,h,112,p)
