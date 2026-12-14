"""Collect successful pivots from deterministic checker receipts.

This verifies the parameter coverage of logs. It does not independently prove
the per-pivot upper bounds. Recompile the indicated sources to replay those.
"""
from pathlib import Path
import hashlib,sys
from collections import Counter,defaultdict

D=Path(__file__).resolve().parent
R=D.parents[3]/'independent/evidence/evo01/results'
init={
 'floor':'879b0ac4bb1aa4734df405c3c917c0725cfdf38f',
 'level':'d908cb82441c9c1db19d9f3aa7f412cf282fa4ac',
 'pulse':'ed29aed361069fa1c91ea5f931c3e1aece3b9b18',
 'trip':'37a8e791b21a79908f62fc24e20b92cb24f15090',
 'harbor2':'4f641515f80fab31a8def9669499a7fc17686aab',
 'cruise':'8e4e7a392baf019acb85b466bf54ad680b730f91',
}
def digest(p):
 return hashlib.sha1(p.read_bytes()).hexdigest()
def target(n,h):
 return 22<=n<=52 and 5<=h<=10 and (
    h<=6 if n<24 else h<=7 if n<28 else h<=8 if n<34 else
    h<=9 if n<=40 else True if n<=50 else h in (6,9,10) if n==51 else h==10)
def cell(n,h,c,p):
 assert 0<=p<n and 0<=c<(n+1)//2
 return n,h,c,p
def part(n,h,u=0,v=1):
 assert 0<=u<v
 return {cell(n,h,c,p) for c in range(u,(n+1)//2,v)for p in range(n)}

def collect(base,paths,keep,skip=()):
 for path in paths:
    if not path.exists():continue
    unfinished=defaultdict(set)
    centres=defaultdict(list)
    for s in path.read_text().splitlines():
       a=s.split()
       if not a:continue
       t=a[0]
       if t=='OPEN':
          n,h,c,p=map(int,a[1:5])
          unfinished[n,h].add(cell(n,h,c,p))
       if t=='centre':
          n,h,c=map(int,a[1:4])
          centres[n,h].append(c)
       if t in ('FAIL','CLEAR'):
          n,h,i,j,z=map(int,a[1:6])
          if (n,h)in skip:continue
          assert (t=='CLEAR')==(z==0)
          assert centres[n,h]==list(range(i,(n+1)//2,j)),(path,n,h,centres)
          omit=unfinished[n,h]
          if len(omit)!=z:
             print('capped unresolved list, ignoring',path)
             continue
          full=part(n,h,i,j)
          assert omit<=full
          for k in full-omit:keep[k]=base
       if t=='FIXED':
          assert a[5]=='1'
          keep[cell(*map(int,a[1:5]))]=base
       if base=='trip' and t.isnumeric()and a[4]=='(1,':
          keep[cell(*map(int,a[:4]))]=base

def account(name,pairs,keep):
  req=set()
  for n,h in pairs:req|=part(n,h)
  open=req-keep.keys()
  left=Counter(k[:2] for k in open)
  done=sorted(set(pairs)-left.keys())
  print(name,'receipts',len(req)-len(open),'/',len(req),'pivots',len(done),'/',len(pairs),'parameter pairs')
  for n in sorted(set(n for n,h in pairs)):
     print(n,' '.join(str(h) for m,h in done if m==n)or'-')
  print('source counts',dict(sorted(Counter(keep[k]for k in req if k in keep).items())))
  if open:print('missing',dict(sorted(left.items())))
  return int(bool(open))

def main():
 if not __debug__:raise ValueError('Assertion checks required')
 for tag,sha in init.items():
    assert digest(D/tag/'stairs.cpp')==sha
    assert digest(D/tag/'check.py')==('30a78076d9e40ec0bf185665f4c9af08d5677a48'if tag=='cruise'else'7577e0c6652efbac49fc95ca9dfb041948d82997')
 assert R.is_dir(),R
 todo=[(n,h)for n in range(22,53)for h in range(5,11)if target(n,h)]
 status=0
 if '--overlap' not in sys.argv:
    short={}
    collect('floor',(R/'stairsQ2').glob('*.log'),short,skip={(23,5)})
    collect('level',(D/'level').glob('n*h*.log'),short)
    collect('cruise',[D/'cruise'/p for p in ('whole.log','high.log','all0.log','all1.log')],short)
    status|=account('short',todo,short)
 if '--short'not in sys.argv:
    both={}
    collect('pulse',(R/'pulseE3').glob('*.log'),both)
    collect('trip',[D/'trip'/p for p in ('test.log','e3.log')],both)
    for remote in ('tripM3','tripO3','tripQ3'):
       collect('trip',(R/remote).glob('*.log'),both)
    collect('harbor2',(D/'harbor2').glob('t[0-9]*.log'),both)
    status|=account('overlap',[(n,h)for n,h in todo if n<24],both)
 return status
if __name__=='__main__':raise SystemExit(main())
