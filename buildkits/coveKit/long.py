"""Integer checks for the weighted regular allocation with k=3<h."""
from collections import Counter
from math import isqrt
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from regular import C, target, f, regular, blockers, families

SCALES=(105,110,115,118,120,122,125,130,135,140,150,160,170,180,190,200,220)


def tables(cascade):
    if cascade:
        keys=[1000*u+z for u in SCALES for z in (100,max(0,200-u))]
        args=['Cascade.go','122',*map(str,keys)]
    else:
        keys=[105,110,115]
        args=['Weighted.go','298',*map(str,keys)]
    rows=subprocess.run(['go','run',*args],cwd=ROOT,env=dict(os.environ,GOMAXPROCS='1',
                        CGO_ENABLED='0'),capture_output=True,text=True,check=True).stdout.splitlines()
    iterator=iter(rows)
    def record(key,w):
        k,width,idle,reach,*window=map(int,next(iterator).split())
        assert (k,width,len(window))==(key,w,w)
        return idle,reach,[0]+window
    lists=[]
    for key in keys:
        u,z=divmod(key,1000) if cascade else (key,100)
        plain,extra=[None],[None]
        for w in range(1,123 if cascade else 299):
            row=record(key,w)
            plain.append(row)
            extra.append(record(key,w) if cascade else row)
        lists.append((u,z,plain,extra))
    assert next(iterator,None) is None
    return lists


def allowances(n,m,u,entries,aligned):
    N=n-1
    costs=[0]
    for b in range(1,N//2+1):
        w=N//b
        idle,reachable,window=entries[w]
        if not aligned:
            costs.append(idle)
        elif w<m:
            costs.append(reachable)
        else:
            costs.append(max(reachable,min(reachable+u*f(m,w),window[m])))
    return costs


def check(n,m,tab,cascade):
    N=n-1
    M=n-m+int(m<=(6 if n<=60 else 28))
    L=C(N)-C(N-m)
    E=3*(N//4)+N//6
    raw=target(n)-1-regular(n)-L
    if raw>=4*M-4:
        return 0,0
    t=N//(m-1)
    assert t<=34
    modes=[(4*M-4,m)]
    if cascade:
        modes.extend([(2*M,L),(3*M,(N+isqrt(N*N*(4*N-3)))//4)])
    modes=[(U,T) for U,T in modes if U>raw]
    alternatives=[]
    for aligned in (False,True):
        for U,T in modes:
            for has_blocks in (False,True):
                if has_blocks and t<2:
                    continue
                records=[]
                for u,z,plain,extra in tab:
                    if z<100 and T+E>=L:
                        continue
                    W=allowances(n,m,u,plain if has_blocks else extra,aligned)
                    start=u*(n+N//4-U)+(u-100)*C(N-m)+(100-z)*(L-T-E)-sum(W)
                    slope=[0]+[u*f(m,1+N//d)-W[d] for d in range(1,t+1)]
                    records.append((start,z,slope))
                records.sort(reverse=True)
                assert records
                if has_blocks:
                    alternatives.append(records)
                else:
                    assert records[0][0]>0,(n,m,aligned,U)
    for blocks in families(t):
        ds,amount=blockers(n,m,blocks)
        assert amount%100==0
        for records in alternatives:
            assert any(start>z*(amount//100)+sum(slope[d] for d in ds)
                       for start,z,slope in records),(n,m,blocks)
    return t,len(families(t))


if __name__=='__main__':
    for cascade in (True,False):
        tab=tables(cascade)
        cases=Counter()
        block_tests=0
        for n in range(52,122) if cascade else range(122,300):
            for m in range(21 if n<=91 else 4,n//2+2):
                t,count=check(n,m,tab,cascade)
                cases[t]+=1
                block_tests+=count
        total=sum(cases.values())
        assert total==(2190 if cascade else 18334)
        print("Board range", "52..121" if cascade else "122..299",
              "size pairs",total,"direct tests",cases[0],"largest t",max(cases),
              "lists of blockers",block_tests,flush=True)

