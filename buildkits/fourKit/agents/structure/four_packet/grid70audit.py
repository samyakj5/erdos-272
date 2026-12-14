"""Supplement to the four-point packet.

Run with python3 -IBu grid70audit.py inside agents/structure/four_packet
using the same interpreter as replay.py. This checks the additional
constraints for a very long union of registered ordinary intervals.
Both the original and added constraints are evaluated with integers.
"""
import sys,csv,hashlib
from math import gcd
from pathlib import Path
from functools import cache
if not __debug__:raise RuntimeError("Enable assertions")
here=Path(__file__).resolve().parent
root=here.parents[2]
D=root/'independent/next279/fjord/algebra'
G=root/'independent/evo01/independent/next279/fjord/algebra'
for name in ('multigrid70.py','multigrid64.py','jetpay61.py','jetpay63.py','lattice58.py','toll.py','plus.py'):
    assert (G/name).read_bytes()==(D/name).read_bytes(),name
sys.path.insert(0,str(D))
import multigrid70 as M
# Return the proposed prices as well as the already certified integers.
# The frozen module itself remains untouched.
src=(D/'multigrid70.py').read_bytes()
assert hashlib.sha256(src).hexdigest()=='6b0624d50e518fe5522e7c2c2383ba4eccf5a36fc96c1a249764db3eaed7f6b9'
target='    return -2*t*sum'
assert src.decode().count(target)==1
code=src.decode().replace(target,'    return tuple(val),(-2*t*sum').replace(',b,e\n@cache\ndef slab',',b,e)\n@cache\ndef slab')
table=vars(M).copy()
exec(compile(code,'multigrid70+prices','exec'),table)
assert M.PREC==100000
@cache
def extras(n,L,h,t):
    # Only the full divisor set can have a registered ordinary interval.
    # For z >= n-g the prefix bounds on the two extra arms no longer bind.
    top=(n-1)//(L-1)
    rows=[]
    for g in range(1,n):
        divs=[j for j in range(1,g+1) if g%j==0]
        b=g-1
        for j in divs:
            count=sum(1 for p in range(2,g//j+1)
                      if g%(j*p)==0 and all(p%a for a in range(2,p)))
            if not count:continue
            r=min(2*t,(n-1-g)//(g//j))
            K=[sum(gcd(a,j)==1 for a in range(1,i+1)) for i in range(t+1)]
            b-=count*r-min(K[i]+K[r-i] for i in range(max(0,r-t),min(r,t)+1))
        for z in range(n-g,n-1-b):
            score=b+z
            m=max([0]+[i for i in range(g+1,n+1) if M.bar(n,g,t)[i]>=n-2-score])
            if m==0:continue
            total=[0]*top;short=[0]*top
            for u in divs:
                d=g//u
                if d>top:continue
                width=m if d==1 else (n-1)//d+1
                for s in range(max(3 if d==1 else L,u+1),width+1):
                    v=min(s-u,width+1-s)
                    total[d-1]+=v
                    if d>1 and s<h:short[d-1]+=v
            if any(total):rows.append((tuple(total),tuple(short),score))
    return rows

def trials():
    prices={}
    assert (root/'independent/evo01/agents/structure/tab4259.log').read_bytes()==(here.parent/'tab4259.log').read_bytes()
    for path in [here.parent/'tab4259.log',D/'tab51.log']:
        for line in path.read_text().splitlines():
            n,t,K,*v=map(int,line.split())
            assert len(v)==11 and v[0]==0
            prices[n,t,K]=tuple(v)
    with (here/'runs.tsv').open() as file:
        for g in csv.DictReader(file,delimiter='\t'):
            if g['family'][:5] not in ('fern7','fern8','fern9'):continue
            n,_,hj=map(int,g['command'].split()[-3:])
            h,j=divmod(hj,10);L=4 if j==1 else 5
            cases={1:[(3,7),(4,7),(4,6)],2:[(5,9)],3:[(4,7)]}[j]
            for K,Y in cases:
                U=n-2 if K==3 else M.delta(n,1,prices[n,1,K][:h+1])
                for t in (1,2):
                    V=M.delta(n,t,prices[n,t,h][:4])
                    for i in (L,h):
                        for u in (n-2,U):
                            yield n,i,h,t,u,V,h,Y

def verify(args):
    n,L,h,t,u,v,X,Y=args
    P,(w,c,b,e)=table['lp'](*args,n*n//5,0)
    assert len(P)==3*((n-1)//(L-1))-1 and min(P)>=0
    count=0;gap=10**10
    for side in (0,1):
        for a,f,z in extras(n,L if not side else h,h,1 if not side else t):
            D=len(a)
            if not side:
                value=sum((x-y)*P[i] for i,(x,y) in enumerate(zip(a,f)))
                value+=sum(y*P[D-1+i] for i,y in enumerate(f) if i)
                value-=sum(P[2*D-1+i] for i,x in enumerate(a) if x)
                slack=b+M.PREC*max(0,u-n+2+z)-value
            else:
                assert not any(f)
                slack=e+M.PREC*max(0,v-n+2+z)-t*sum(x*y for x,y in zip(a,P))
            assert slack>=0,(args,slack,side,a,f,z)
            count+=1;gap=min(gap,slack)
    return count,gap
def main():
    tasks=sorted(set(trials()))
    assert len(tasks)==1380
    count=0;low=10**10
    for i,X in enumerate(tasks,1):
        y,z=verify(X);count+=y;low=min(low,z)
        if i%200==0:print('checked',i,count,low,flush=True)
    print("PASS",len(tasks),"price vectors",count,"supplemental inequalities, minimum slack",low)
if __name__=='__main__':main()
