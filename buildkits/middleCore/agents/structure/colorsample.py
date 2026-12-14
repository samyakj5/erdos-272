from color import *
def chrom(A):
 n=len(A)
 bs=[sum(1<<j for j,b in enumerate(A) if ok(a,b)) for a in A]
 order=sorted(range(n),key=lambda i:-bs[i].bit_count())
 blocks=[]
 for i in order:
  for j,S in enumerate(blocks):
   if not S&bs[i]:
    blocks[j]|=1<<i
    break
  else:blocks.append(1<<i)
 return len(blocks)
def sample(I,filt=lambda s:s.bit_count()>=3 and (s.bit_count()<9 or not ap(s))):
 G=path(prep(I,extra=filt))
 print("Pattern",I,len(G))
 if not G:return
 A=list(filter(filt,candidates(I,G,3)))
 g=min(G,key=lambda k:len(G[k]))
 print(len(A),'single',g,[name(a) for a in G[g]])
 for a in G[g]:
  H=path({i:[b for b in G[i] if ok(a,b)] for i in G})
  if not H:continue
  H[g]=[a]
  AA=[s for s in A if all(any(ok(s,z) for z in v) for v in H.values())]
  print(name(a),len(AA),chrom(AA))
if __name__=='__main__':
 for I in [(1,2,3,4),(2,3,4,5),(1,2,3,8),(3,4,5,8)]:sample(I)
