"""Mixed slot simultaneity when any repeated label pair must contain c in both cores."""
from functools import lru_cache
from phaseband4 import limits,candidate,grid
from rootmasks import scan

@lru_cache(800)
def pairs(n,L,h,d,A,B,z,e):
 w=A+B-1;o=n-w
 b=1+(n-1)//d
 assert b<=2*L and b<h+L-3 and b>=h-1
 E=limits(A,B,z,e);G=limits(B,A,z,e)
 board=(1<<n)-1
 top=(1<<w)-1
 residues=[(grid(n,d)<<r)&board for r in range(d)]
 cores=[]
 for start in range(n-(L-1)*d):
    for m in range(L,2+(n-start-1)//d):
       core=grid(m*d,d)<<start
       clear=core|(core<<d)|(core>>d)
       cores.append((start,start+(m-1)*d,m,board&~clear,core))
 out=[]
 for a in range(o+1):
    ext=board^(top<<a)
    large=[0]*d
    short=[0]*n
    begin=[0]*n
    end=[0]*n
    for u,v,m,ok,mask in cores:
       raw=candidate(A,B,z,E,G,u-a,d,m)
       ms=(((raw&top)<<a)|(ext if raw>>w else 0))&ok
       if m>=h-1:large[u%d]|=ms
       else:
          for c in range(u,v+1,d):short[c]|=ms
          begin[u]|=ms
          end[v]|=ms
    for c in range(n):
       own=c%d
       prim=large[own]|short[c]
       first=prim
       for r,ms in enumerate(large):
          if r!=own:first|=ms
       first&=~(1<<c)
       repeated=begin[c]&end[c]
       assert not repeated&residues[own]
       mid=0
       if d%2==0:
          if c+d<n and (begin[c]&end[c+d])>>(c+d//2)&1:mid+=1
          if c>=d and (begin[c-d]&end[c])>>(c-d//2)&1:mid+=1
       same=max((repeated&v).bit_count()for v in residues)
       roots=sum(bool(v)for v in large)+int(bool(prim)and not large[own])
       best=max((x.bit_count()for r,x in enumerate(large)if r!=own),default=0)
       out.append((first.bit_count(),prim.bit_count(),best,repeated.bit_count(),same,mid,roots))
 return tuple(out)

@lru_cache(8000)
def combined(n,L,H,h,A,B,z,e,steps,high):
 bills=[0]*((n+2-A-B)*n)
 for d,p in high:
    if p>0:
       for i,x in enumerate(scan(n,L,d,A,B,z,e)):
          if x<p:bills[i]+=p-x
 for d,p,x,y in steps:
    if p<=0:continue
    for i,(union,own,other,reps,same,mid,r) in enumerate(pairs(n,L,h,d,A,B,z,e)):
       first=min(x,union)
       second=min(y,reps+mid)
       single=max(min(first,other),min(first,own)+second)
       top=single
       if r>=2:
          # Star on two core residues, or triangle on two such residues.
          top=max(top,first+2+min(second,same+mid))
       if r>=3:
          top=max(top,first+3+min(second,2+mid))
          top=max(top,first+min(H,r-1)+min(second,max(1,mid)))
       if p>top:bills[i]+=p-top
 return min(bills)
