"""Check the enumeration and recorded arithmetic of the simultaneous size-five runs.
Executed after the independent calculation. An exit code alone does not establish a proof.
"""
import ast,re,sys,json,hashlib
from pathlib import Path
from math import comb
from collections import Counter
if not __debug__:raise RuntimeError("Keep assertions enabled")
def charge(n,h,X):
 a,b,c,d,e,f=X[0],X[1],X[2],X[3],X[4],X[11]
 short=max(2*(n+2)+b,2*(n+1)+c,2*(n-2)+e,10+d)
 if h==17:return (a+max(2*(n+2)+b,2*(n+1)+c))//2
 if h==18:return (a+f)//2
 return (a+max(short,f if h==13 else 0))//2
def audit(f,n,h,p):
 lines=f.read_text().splitlines()
 assert len(lines)>=2
 if lines[0].startswith('CRT '):
    _,N,H,P,T,U=lines.pop(0).split()
    assert (int(N),int(H),int(P))==(n,h,p) and 0<int(U)<=int(T)
    assert ast.literal_eval(lines[0].split(' ',7)[7])[0]<=int(U)
 match=re.fullmatch(r'base (\d+) (\d+) (\d+) (\d+) (\d+) (\d+) (\(.*\))',lines[0])
 assert match,f
 N,H,P,R,B,slack=map(int,match.groups()[:6])
 assert (N,H,P)==(n,h,p) and B==comb(n,2)+(n+3)//4 and slack==B-R>=0,f
 X=ast.literal_eval(match[7]);assert len(X)==12 and all(isinstance(z,int)and z>=0 for z in X)
 assert charge(n,h,X)==R,f
 match=re.fullmatch(rf'PASS {n} {h} {p} (\{{.*\}}) [0-9.]+',lines[-1]);assert match,f
 st=ast.literal_eval(match[1]);assert set(st)<={'trials','step','cert','remix','area','outer2','outer3','trace','split','fir','prune','graph','jump'}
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
    assert len(X)==12 and nxt==B+1-charge(n,h,X),f
    assert ast.literal_eval(stat.rsplit(' ',1)[0])['trials']==100*j
 return trials
