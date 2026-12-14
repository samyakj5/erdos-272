from itertools import combinations
from functools import lru_cache
n=13
def block(it):return sum(1<<(i-1) for i in it)
def seq(x,d,t):return block(range(x,x+t*d,d))
def pts(S):return [i+1 for i in range(n) if S>>i&1]
def name(S):return ''.join(str(i) if i<10 else chr(87+i) for i in pts(S))
@lru_cache(None)
def ap(S):
 if S.bit_count()<=2:return True
 x,y,*_=pts(S)
 return seq(x,y-x,S.bit_count())==S
def atoms(i):
 if i<=8:
  d=1 if i<8 else 2
  j=i if i<8 else 1
  return seq(j,d,7),[seq(j,d,6),seq(j+d,d,6),seq(j,2*d,4),seq(j,3*d,3)]
 i-=8
 return seq(i,1,11),[seq(i,2,6),seq(i,5,3)]
def ext(H,T):
 V=((1<<n)-1)^H
 X=V
 while True:
  yield X|T
  if not X: break
  X=(X-1)&V
def prep(active,good=None,extra=lambda S:True):
 if good is None: good=active
 required=[atoms(i)[0] for i in good]
 groups={}
 for i in active:
  H,L=atoms(i)
  for j,T in enumerate(L+[H]):
   groups[i,j]=[S for S in ext(H,T) if all(ap(S&G) for G in required) and extra(S)]
 return groups
def arc(G):
 change=True
 while change:
  change=False
  for i,A in G.items():
   for j,B in G.items():
    if i==j: continue
    if not A or not B:return False
    R=[a for a in A if any(a==b or a&b and ap(a&b) for b in B)]
    if not R: return False
    if len(R)<len(A):
     G[i]=A=R
     change=True
 return True
def test(I,more=False):
 G=prep(I)
 ok=arc(G)
 print(I,ok,[len(z) for z in G.values()] if ok else '')
 if ok and more:
  for i,A in G.items(): print(i,*map(name,A))
if __name__=='__main__':
 for I in [[1,2,3,4],[2,3,4,5],[1,3,5,7],[1,2,6,7],[1,2,3,4,5],[2,3,4,5,6],[1,2,3,4,5,6],[1,2,3,4,5,6,7],[1,2,3,8],[1,3,5,8],[1,2,3,9],[1,2,9,10],[1,8,9,11]]: test(I)
def path(G):
 if not arc(G): return {}
 vals=sorted(set().union(*G.values()))
 groups=list(G)
 def bm(A):return sum(1<<vals.index(a) for a in A)
 g=[bm(G[i])for i in groups]
 nbs=[bm([b for b in vals if a==b or a&b and ap(a&b)]) for a in vals]
 change=True
 while change:
  change=False
  for i,x in enumerate(nbs):
   if not x:continue
   for j in range(i,len(vals)):
    if not(x>>j&1):continue
    if not all(x&nbs[j]&z for z in g):
     nbs[i]&=~(1<<j); nbs[j]&=~(1<<i)
     change=True
 f={k:[a for a in v if nbs[vals.index(a)]]for k,v in G.items()}
 return f if all(f.values()) else {}
