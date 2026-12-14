from patterns import *
def ok(a,b):return a==b or a&b and ap(a&b)
def candidates(I,G,minsize=2):
 hs=[atoms(i)[0] for i in I]
 groups=sorted(G.values(),key=len)
 return [s for s in range(1,1<<n) if s.bit_count()>=minsize and all(ap(s&H) for H in hs) and all(any(ok(s,a) for a in group) for group in groups)]
def upper(A,key):
 out=[]
 for s in sorted(A,key=key):
  for g in out:
   if all(not ok(s,x) for x in g):
    g.append(s);break
  else:out.append([s])
 return len(out)
def check(I):
 G=path(prep(I))
 A=candidates(I,G)
 count=lambda s:sum(1 for t in A if ok(s,t))
 print(I,len(A),sum(1 for s in A if ap(s)),[upper(A,key)for key in [lambda s:s.bit_count(),lambda s:-s.bit_count(),lambda s:-count(s)]])
if __name__=='__main__':
 for I in [[1,2,3,4],[2,3,4,5],[1,2,6,7],[1,2,3,4,5],[1,2,3,8],[1,2,3,9],[1,2,4,5],[2,4,6,10]]:check(I)
