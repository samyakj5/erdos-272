from modes import *
def ref(I):
 return tuple(sorted(8-i if i<8 else i if i==8 else 20-i for i in I))
def run(keys,m=3):
 for x in keys:
  H=mandatory[x]
  W=present(H,m);V=set(W)
  G0=[{},*(prep([i],extra=lambda s:s in V)for i in range(1,12))]
  succ=[0,0,0]; fails=[]
  for I in combinations(range(1,12),3):
   if x in ('l','k2','j3') and I>ref(I):continue
   if x[0]=='k' and int(x[1])+8 in I:continue
   if x=='l' and 8 in I:continue
   Hs=[atoms(i)[0] for i in I]
   valid=lambda s:all(ap(s&h)for h in Hs)
   if not all(valid(s) for s in H):continue
   G={k:list(filter(valid,v)) for i in I for k,v in G0[i].items()}
   if not all(G.values()): continue
   succ[0]+=1
   G=path(G)
   if not hsupport(G):continue
   succ[1]+=1
   groups=sorted(G.values(),key=len)
   AA=[s for s in W if valid(s) and all(any(ok(s,t) for t in g)for g in groups)]
   if len(AA)<=82:continue
   succ[2]+=1
   k=chrom(AA)
   if k>82:fails.append((I,len(AA),k))
  print(x,len(W),succ,len(fails),fails[:8])
if __name__=='__main__':run(['j1','j2','j3','k1','k2','l'])
