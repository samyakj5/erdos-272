"""Check the union of exact first-hit and near-progression subcases."""
import re,sys
from pathlib import Path as P
from collections import defaultdict,Counter
def read(path):
    lines=path.read_text().splitlines()
    # The driver splits a failing interval down to singleton subcases.
    # Only successful leaves in a completed driver run contribute.
    if not lines or not lines[-1].startswith(('Sweep ','Trial ')):return []
    if path.parent.name in ('corridor','walk','stride'):
        if len(lines)!=2 or not lines[0].startswith('PASS '):return []
        assert lines[0].endswith(' None')
        n,m=map(int,lines[0].split()[1:3])
        assert lines[1].split()[:5]==['Sweep',str(n),str(n),'0',str(m)]
        assert 120<=n<=175 and m>0
        return [(n,n,10,10,10,1,m)]
    data=[]
    for ln in lines:
        if ln.startswith('PASS '):
            z=list(map(int,ln.split()[1:8]))
            u,v,k,h,g,t,c=z
        elif ln.startswith('Slender(') and ') ' in ln and ' None ' in ln:
            z=re.fullmatch(r'Slender\(N=(\d+), M=(\d+), K=(\d+), U=(\d+), H=(\d+), V=(\d+), through=False, branch=([12]), pair=(True|False)\) (\d+) None [0-9.]+',ln)
            assert z,ln
            u,v,k,r,h,g,b,c=map(int,z.groups()[:7]+(z[9],))
            assert r==k
            t=b+int(z[8]=='True')
        else:continue
        assert 1<=t<=3 and u<=v and k<=h<=g and c>=0
        data.append((u,v,k,h,g,t,c))
    if lines[-1].startswith('Sweep '):
        z=list(map(int,lines[-1].split()[1:9]))
        u,v,k,H,proved,need,bad,num=z
        assert proved+bad==need
        assert sum((b-a+1)*(d-c+1)for a,b,_,c,d,*y in data)==proved
        assert len([l for l in lines if l.startswith('FAIL ')])==bad
    return data

def collect(files):
    table={}
    for f in files:
        for u,v,k,h,g,t,c in read(f):
            for n in range(u,v+1):
                for a in range(h,g+1):
                    table.setdefault((n,k,a,t),(str(f),u,v,k,h,g,t,c))
    return table

def need(n):
    assert 150<=n<=257
    lower=4 if n<182 else 5 if n<244 else 6
    upper=12 if n>=210 else 11
    for k in range(lower,upper+1):
        if n>=210 and k in (5,12):continue
        for h in range(k,upper+1):
            if 169<=n<=186 and k==11 and h==11:continue
            if n<=168 and k>=8 and h==11:continue
            for t in range(1,4):
                yield n,k,h,t
def show(paths,lo=150,hi=257,save=False):
    entries=collect(paths)
    gaps=defaultdict(list)
    paid=Counter();things=set()
    for n in range(lo,hi+1):
        for key in need(n):
            if key not in entries:
                gaps[n].append(key[1:])
            else:
                row=entries[key]
                paid[P(row[0]).parent.name]+=1
                things.add(row)
    if save:
        P('wanted.log').write_text(''.join(' '.join(map(str,r))+'\n'for r in sorted(things)))
    print('Fully covered',hi-lo+1-len(gaps),'of',hi-lo+1,'start',max(gaps,default=lo-1)+1)
    print('Active leaves',len(things),'boxes',sum(x[-1]for x in things),'cases',sum(paid.values()),paid)
    for n in sorted(gaps,reverse=True)[:12]:
        print(n,len(gaps[n]),gaps[n][:7])
    return gaps
if __name__=='__main__':
    paths=[]
    for pat in ('tests/k68/*.log','tests/march/m9*.log','remote/m1*.log','tests/only/*.log','checks/ctr*.log','tests/k7/*.log','tests/rib/*.log','tests/ribbon/*.log','tests/atlas/*.log','tests/retest/*.log','tests/turn/*.log','tests/hop/*.log','tests/low8/*.log','tests/dig/*.log','tests/lens/*.log','tests/shade/*.log','tests/contour/*.log','tests/beam/*.log','tests/blade/*.log','tests/lblade/*.log','tests/two8/*.log','tests/shield/*.log','tests/beacon/*.log','tests/spectrum/*.log','tests/mosaic/*.log','tests/prism/*.log','tests/corridor/*.log','tests/walk/*.log',*sys.argv[1:]):
        paths.extend(sorted(P().glob(pat)))
    show(paths,save=True)
