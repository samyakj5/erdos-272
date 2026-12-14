from math import isqrt
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'pairs'))
from strong import m,bnd,eligible,one_label
def separator(n,A,d):
 if 4*d>n+1 or A<=2*d*(n+1-2*d):return n
 q=A-d*(n+1)+d*d
 assert q>0
 return min(n,n+1-2*d-isqrt(4*q-1))
def slots(n,k,D):
 L=k-1
 total=0
 for d in range(1,(n-1)//(L-1)+1):
    B=bnd(n,d)
    v=(B-2)//(L-2)
    a=min(2,v)
    j=(B-1)//(L-1)
    excess=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
    W=L-1 if d==1 else d*(L-4)+2
    s=separator(n,m(n)-D,d)
    e=min(s,eligible(n,D,W))
    e2=min(s,eligible(n,D,d*(2*L-6)+2)) if a==2 else 0
    stars=excess
    if d>=2:
        stars+=max(2*a,a*(d-1))
        stars=max(stars,3*a)+d*(v-a)
    total+=e+e2+stars
 return total
if __name__=='__main__':
 for n,k,Ds in [(150,15,[1800,2200,2600,3000,3500,4000]),(180,15,[3000,4000,5000]),(150,14,[2500,3500,4500]),(200,15,[4000,5200,7000])]:
  for D in Ds:
    print(n,k,D,one_label(n,k,D),slots(n,k,D))
