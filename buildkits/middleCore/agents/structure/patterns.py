from localtraces import *
def mirror(I):return tuple(sorted(8-i if i<8 else i if i==8 else 20-i for i in I))
def hsupport(G):
 if not G:return False
 for (i,j),A in G.items():
  if j==len(atoms(i)[1]) and not(any(map(ap,A)) or len(A)>1):return False
 return True
def survive(k,sub=None):
 out={}
 for I in combinations(range(1,12),k):
  if I>mirror(I): continue
  if sub and any(min(J,mirror(J)) not in sub for J in combinations(I,k-1)):continue
  G=path(prep(I))
  if hsupport(G):out[I]=G
 return out
def info(G):
 return ' '.join(str(i)+':'+','.join(str(sum(map(ap,G[i,j])))+'/'+str(len(G[i,j])) for j in range(len(atoms(i)[1])+1))for i in sorted({i for i,j in G}))
if __name__=='__main__':
 V=None
 for k in range(4,8):
  V=survive(k,V)
  print(k,len(V))
  if not V:break
  for I,G in V.items():
   print(I,info(G))
