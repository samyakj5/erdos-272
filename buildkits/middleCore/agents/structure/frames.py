from circuits import *
from jumps import J,K,L
def opts(s):
 P=pts(s)
 return min(P),max(P),P[1]-P[0]
A={s:opts(s)for s in aps()if 3<=s.bit_count()<=12}
def frame(p,z,md=6,h=13):
 return [s for s,(x,y,d) in A.items() if x<=p<=y and (x-z)%__import__('math').gcd(md,d)==0 and s.bit_count()<=h]
base={**{f'j{i}':J(i) for i in range(1,6)},**{f'k{i}':K(i)for i in range(1,4)},'l':L()}
def check(md=6):
 from collections import Counter
 stat=Counter()
 for p in range(1,8):
  for z in range(md):
   V=frame(p,z,md)
   R=gen(V)
   diff=len(R)-sum(H<=set(V) for H in base.values())
   if diff:stat[p,z%6,diff]+=1
 print(stat)
if __name__=='__main__':check(6);check(12)
