"""Independent geometry and case audit of an exported plan for size four.

This reader uses the printed job plan and TSV files. It imports none of
the code constructing the original ranges. It checks scope and arithmetic
thresholds, not the success of the native searches in those ranges.
"""
from pathlib import Path
import sys,csv
from collections import Counter,defaultdict
from functools import cache
from itertools import chain
from math import comb

if not __debug__:raise RuntimeError("assertions required")
H=Path(__file__).resolve().parent
def records(name):
    with open(H/(name+'.tsv'))as s:yield from csv.DictReader(s,delimiter='\t')
def target(n):return comb(n,2)+(n+3)//4
@cache
def hull(n,p):
    # Count each nonunit AP once by explicit step, residue and endpoints.
    total=long=odd=0
    for step in range(2,n):
        raw=[]
        for a in range(step):
            line=range(a,n,step)
            lengths=Counter()
            for i,x in enumerate(line):
                if x>p:break
                for j in range(i+3,len(line)):
                    if line[j]>=p:lengths[j+1-i]+=1
            raw.append((sum(lengths.values()),lengths[4]))
        total+=max(t for t,u in raw)
        long+=max(t-u for t,u in raw)
        odd+=max(t-u+min(u,2)for t,u in raw)
    return total,long,odd

def axisclaims(n,version):
    small=version in (393,396)
    def room(p):
        all4,at5,four2=hull(n,p)
        return target(n)-(max(13*n-68+at5,11*n-52+four2)if small else 12*n-64+all4)
    minimum=4 if small else 3
    required=set()
    for l in range(n):
        for r in range(l+minimum-1,n):
            o=n-1-(r-l)
            for p in range(l,r+1):
                # Reflection sends (A,T,l) to (T,A,n-1-r).
                if (p-l,l)>(r-p,n-1-r):continue
                possible=sum(y-x+1>=minimum for x in range(l,p+1)for y in range(p,r+1))
                if possible>max(0,room(p)):
                    required.add((o,p-l+1,l))
    return required,min(map(room,range(n)))<0

def wingclaims(n,case):
    def room(p):
        all4,_,four2=hull(n,p)
        return target(n)-(12*n-52+all4 if case==1 else 13*n-59+four2)
    assert min(map(room,range(n)))>=0
    required=set()
    for l in range(n):
        for r in range(l+2,n):
            for p in range(l,r+1):
                if (p-l,l)>(r-p,n-1-r):continue
                if (p-l+1)*(r-p+1)>room(p):required.add((n-1-r+l,p-l+1))
    return required

def whole(n,h):
    return {(c,p)for c in range(n)for p in range(n)if c<=n-1-c}
def main(plan):
    data=plan.read_text().splitlines()
    assert data[0].startswith('JOBS 9814 of 9814 ') and len(data)==9815
    ranges={}
    for r in records('ranges'):
        n,j,a,b=map(int,(r['n'],r['case'],r['h_from'],r['h_to']))
        assert a<=b
        for h in range(a,b+1):
            assert (n,h,j)not in ranges
            ranges[n,h,j]=r['source']
    assert set(ranges)=={(n,h,j)for n in range(22,300)for h in range(4,n)for j in (1,2,3)}
    byid=set()
    axes=Counter();arms=Counter();empty=set();ramp=defaultdict(list)
    centers=defaultdict(Counter);grid=set();weighted=set();other=Counter()
    common=set();odd=set();onion=set()
    for line in data[1:]:
        i,f,w,d,opt,*argv=line.split()
        assert i not in byid and opt in ('-IBu','-Bu')
        byid.add(i)
        if f.startswith('axes'):
            assert argv[0]==f+'.py'
            axes[(int(f[4:]),*map(int,argv[-4:]))]+=1
        elif f.startswith('wing'):
            assert argv[0]=='range'+f[4:]+'.py'
            n,o,a,b=map(int,argv[-4:])
            for A in range(a,b+1):arms[int(f[4:]),n,o,A]+=1
        elif f.startswith('empty'):
            assert argv[0]=='sparse'+f[5:]+'.py' and argv[-1]=='0'
            empty.add((int(f[5:]),int(argv[1])))
        elif f=='ramp':
            n,h,c,p,p1=map(int,argv[1].split(':'))
            assert n==22 and h==4 and p==p1
            assert argv[0]in ('ranges.py','splitramp.py')
            ramp[c,p].append(1 if argv[0]=='ranges.py'else int(argv[2]))
        elif f=='centers':
            driver=argv[1];n,h=map(int,argv[2:4]);assert argv[0]=='replay_center.py'
            lo,hi=map(int,argv[4:]) if len(argv)==6 else (0,n-1)
            for c in range(lo,hi+1):centers[driver,n,h][c]+=1
        elif f=='onion':onion.add(tuple(map(int,argv[1:4])))
        elif f=='weighted':
            n,n1,h,mode=map(int,argv[1].split(':'))
            assert n==n1
            weighted.add((n,h,mode))
        elif f=='common':
            n,n1,hmax=map(int,argv[1].split(':'))
            assert n==n1
            for h in range(4,hmax+1):common.add((n,h))
        elif f=='odd':
            for t in argv[1:]:
                a,b,h=map(int,t.split(':'))
                odd.update((n,h)for n in range(a,b+1))
        elif f.startswith(('balcony','sweep','fern','ripple','railing','probe','split61')):
            n,k,hj=map(int,argv[-3:])
            assert k==4 and '--simple'in argv and '--gap'in argv
            h,j=divmod(hj,10)
            grid.add((n,h,j,'cover144' if f=='split61'else f))
        else:other[f]+=1
    assert all(other[x]==1 for x in ('twinfoil','upper','short','quarks','longroot','arched7','prices'))
    assert set(ramp)==whole(22,4)
    for words in ramp.values():
        assert sorted(words)==list(range(len(words),2*len(words))) and len(words)in(1,2,4,8,16)
    assert onion=={(22,p,160 if p<9 else 133)for p in range(11)}|{(23,p,56)for p in range(12)}
    print('RAMP',len(ramp),'pivots,',sum(map(len,ramp.values())),'tasks. ONION',len(onion))
    drivers={'j2':'dock2 lock2 tiller port52','j3':'arch vault arch52',
             'short':'level floor cruise','short4':'dune4 join4 lake4',
             'partial4':'spur4 jetty4 stern4','overlap':'harbor2 pulse trip coast spark vault1 wake'}
    places=defaultdict(set)
    for r in records('pivots'):
        n,h,c,lo,hi=map(int,(r['n'],r['h'],r['c'],r['from'],r['to']))
        v=r['driver'];cat=r['mode']
        assert v in drivers[cat].split() and centers[v,n,h][c]==1
        for p in range(lo,hi+1):
            assert (c,p) not in places[n,h,cat]
            places[n,h,cat].add((c,p))
    for (n,h,j),s in places.items():assert s==whole(n,h),(n,h,j,len(s))
    print('CENTERS',len(places),'mode boards',sum(map(len,places.values())),'placements')
    agroups=0
    axrows=defaultdict(list)
    for r in records('axes'):
        v,n,o,u,w,count=map(int,(r['version'],r['n'],r['o'],r['arm_from'],r['arm_to'],r['groups']))
        assert axes[v,n,o,u,w]==1
        axrows[n,v].append((o,u,w,count))
    for n,v in axrows:
        pending,needzero=axisclaims(n,v)
        original=len(pending)
        for o,u,w,count in axrows[n,v]:
            hit={z for z in pending if z[0]==o and u<=z[1]<=w}
            assert len(hit)==count,(v,n,o,u,w,count,len(hit))
            pending-=hit
        assert not pending and (not needzero or (391 if v in (393,396) else 398,n) in empty)
        agroups+=original
    print('AXES',sum(axes.values()),'groups',agroups,'uncollapsed placements')
    first={305,312,314,318,328,334,338,340,342,364}
    second={311,315,319,329,335,339,341,345,390}
    wing=defaultdict(set)
    for r in records('arm'):
        j,n,o,A,v=map(int,(r['case'],r['n'],r['outer'],r['arm'],r['version']))
        assert j in (1,2) and v in (first if j==1 else second)
        assert arms[v,n,o,A]==1 and (o,A) not in wing[n,j]
        wing[n,j].add((o,A))
    for key,x in wing.items():
        needed=wingclaims(*key)
        assert needed==x,(key,len(needed-x),len(x-needed))
    print('WING',sum(map(len,wing.values())),'arms across',len(wing),'board cases')
    assert common=={(n,h)for n in range(70,182)for h in range(4,12 if n>=150 else 11)}
    assert weighted=={(n,h,i)for h,lo in ((11,52),(12,61))for n in range(lo,70)for i in (0,1)}
    for key,method in ranges.items():
        n,h,j=key
        if method=='prop:pairs-pre':ok=n>=70 and h>n//2+1
        elif method=='lg:high':ok=n>=70 and 11+int(n>=150)+int(n>=210)+3*int(n>=258)<=h<=n//2+1
        elif method=='upper':ok=n<=69 and h>=7+sum(n>=k for k in (24,28,34,41,52,61))
        elif method=='short':ok=n>=182 and h<=11+int(n>=210)+3*int(n>=258)
        elif method=='common':ok=(n,h)in common
        elif method=='weighted':ok=(n,h,0)in weighted
        elif method=='odd':
            ok=j>=2 and any((n,s)in odd and (j==2 or (n,s)not in {(26,6),(34,7),(43,8),(53,9)})for s in range(6,h+1))
        elif method=='onion':ok=j>=2 and n==22 and h<=5 or j==2 and n==23 and h==5
        elif method=='wing':ok=h==4 and (n,min(2,j))in wing
        elif method in ('axes393','axes396'):ok=h==4 and j>=2 and (n,int(method[4:]))in axrows
        elif method=='centers':ok=j>=2 and (n,h,'j'+str(j))in places
        elif method=='overlap+short':ok=j==1 and h>4 and {(n,h,'overlap'),(n,h,'short')}<=places.keys()
        elif method=='partial4+short4+twins':
            partial=n==22 or (n,h,'partial4')in places or (n,403)in axrows
            twin=n==22 or any((n,v)in axrows for v in (401,403,428))
            ok=j==1 and h==4 and partial and twin and (n,h,'short4')in places
        else:ok=(*key,method)in grid
        assert ok,(key,method)
    print('COVERAGE',len(ranges),'triples',len(byid),'jobs, no scope gaps')
if __name__=='__main__':main(Path(sys.argv[1]))
