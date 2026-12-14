"""Check the enumeration and recorded arithmetic of the simultaneous size-five runs.
Executed after the independent calculation. An exit code alone does not establish a proof.
"""
import ast,re,sys,json,hashlib
from pathlib import Path
from math import comb
from collections import Counter
if not __debug__:raise RuntimeError("Keep assertions enabled")
def charge(n,h,X):
 if h==5:
    assert len(X)==10
    a,b,c,_,_,_,u,v,w,y=X
    assert a==u+v and b==w+y
    return (max(a+2*(n-1),b+2*(n-2))+c)//2
 assert h in (6,7)and len(X)==6
 return (max(X[:2])+X[2])//2
def audit(f,n,h,p):
 lines=f.read_text().splitlines()
 assert len(lines)>=2
 match=re.fullmatch(r'base (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\(.*\))',lines[0])
 assert match,f
 N,H,P,R,B,slack=map(int,match.groups()[:6])
 assert (N,H,P)==(n,h,p) and B==comb(n,2)+(n+3)//4 and slack==B-R>=0,f
 X=ast.literal_eval(match[7]);assert all(isinstance(z,int)and z>=0 for z in X)
 assert charge(n,h,X)==R,f
 match=re.fullmatch(rf'PASS {n} {h} {p} (\{{.*\}}) [0-9.]+',lines[-1]);assert match,f
 st=ast.literal_eval(match[1]);assert set(st)<={'trials','step','cert','outer2','outer3','trace','split'}
 assert all(type(v)==int and v>=0 for v in st.values())
 trials=st.get('trials',0)
 assert len(lines)==2+trials//100
 for j,line in enumerate(lines[1:-1],1):
    tag,N,H,P,a,A,t,T,S,q,z0,z,nxt,rest=line.split(maxsplit=13)
    assert tag=='trial' and tuple(map(int,[N,H,P]))==(n,h,p)
    a,A,t,T,S,q,z0,z,nxt=map(int,(a,A,t,T,S,q,z0,z,nxt))
    assert 1<=a<=A<=p+1 and 1<=t<=T<=n-p and 0<=z0<=z<=q==A*T-S
    vals,stat=rest.split(') ',1)
    X=ast.literal_eval(vals+')')
    assert nxt==B+1-charge(n,h,X),f
    assert ast.literal_eval(stat.rsplit(' ',1)[0])['trials']==100*j
 return trials


def small(f,n):
  lines=f.read_text().splitlines();p=(n-1)//2; q=0; slack=0
  for s in lines[:-1]:
    L=s.split()
    assert tuple(map(int,L[1:3]))==(n,p),s
    if L[0]=='pivot':
        assert L[3]=='PASS' and L[4:-1]==(['15','0'] if n==36 else [str(n)]) and slack>0
        p-=1;q=slack=0
    else:
        assert L[0]=='test' and p>=0
        if q==0:q=14+(n==36)
        else:assert q==14 and n>=34 and slack<=0;q=15
        cut=6 if n==36 else 0
        assert L[3:8]==[str(q),'0',str(n),'cut',str(cut)]
        target=q*(comb(n,2)+(n+3)//4+1)-(comb(n,3)-(n-1)**2//4+(q-cut)*n)
        joint=int(L[L.index('joint')+1]);slack=target-joint
        assert int(L[L.index('target')+1])==target and int(L[L.index('slack')+1])==slack
  assert p==-1 and lines[-1].split()[:-1]==['final',str(n),'PASS']+([] if n==36 else [str(n)])+['[]']
  return (n+1)//2
