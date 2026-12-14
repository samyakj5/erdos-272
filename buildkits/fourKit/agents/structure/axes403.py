"""Run all unsuppressed support positions for the specified exterior count and optional arms."""
from pathlib import Path
import sys,time
sys.path.insert(0,str(Path(__file__).resolve().parent))
from block403 import geometry,short,job
def rows(n,o,lo=1,hi=99):
 assert __debug__ and 23<=n<=29 and 0<=o<=n-3
 t=n-o+1
 for A in range(min(t//2,hi),lo-1,-1):
  T=t-A
  for L in range(o//2 if A==T else o,-1,-1):
   if A*T-short(A,T)>max(0,geometry(n,L+A-1)):
    yield n,o,A,L
def tasks(n,width=6):
 assert width>=1
 for o in range(n-2):
  d={}
  for _,_,A,L in rows(n,o):d[A]=d.get(A,0)+1
  start=finish=count=0
  for A in sorted(d):
   if start==0:start=A
   count+=d[A];finish=A
   if count>=width:
    yield n,o,start,finish
    start=finish=count=0
  if start:yield n,o,start,finish
if __name__=='__main__':
 if sys.argv[1]=='--tasks':
  for n in map(int,sys.argv[2:]):
   for item in tasks(n):print(*item)
 else:
  args=tuple(map(int,sys.argv[1:]));t=time.monotonic();k=bad=0
  for row in rows(*args):
    k+=1;bad+=int(not job(*row))
  print('total',*args,'PASS'if not bad else 'FAIL',k,bad,round(time.monotonic()-t,2))
  if bad:raise SystemExit(1)
