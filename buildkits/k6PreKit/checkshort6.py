"""Recompute the eight-set table and check the 66 common-pair records."""
import argparse
import ast
from collections import defaultdict
from itertools import combinations
from math import gcd, comb
from pathlib import Path
import re
if not __debug__:raise RuntimeError("Assertions must be enabled")
def ap(X):
    return bool(X) and (len(X)==1 or max(X)-min(X)==(len(X)-1)*gcd(*(i-min(X) for i in X)))
def v(X):
    val=0
    for a,b,c in combinations(sorted(X),3):
        if any(i not in X for i in range(a,c+1,gcd(b-a,c-a))):
            val+=1
            if val>=15:return 15
    return val
def shapes(m,n=35):
    lower=0
    seen=set()
    for L in range(m-1,1,-1):
        phi=sum(gcd(i,L)==1 for i in range(1,L))
        lower+=phi*sum(m-k for k in range(L,m,L))
        if lower>=15:break
        for g in range(1,(n-1)//(L-1)+1):
            for a in range(n-g*(L-1)):
                mandatory={0}|{a+i*g for i in range(L)}
                extras=set(range(n))-mandatory
                if len(mandatory)>m:continue
                for add in combinations(extras,m-len(mandatory)):
                    X=mandatory.union(add)
                    if gcd(*X)==1 and not ap(X) and v(X)<15:
                        assert v(X)==14
                        seen.add(tuple(sorted(X)))
    return sorted(seen)
def table():
    assert shapes(9)==[]
    Z=shapes(8)
    assert Z and max(X[-1] for X in Z)==8
    def best(rows):
        if not rows:return 0
        return max(1+best([Y for Y in rows[j+1:] if ap(X&Y)]) for j,X in enumerate(rows))
    result=[]
    for length in range(18):
        A=[{i+j for i in X} for X in Z for j in range(length-X[-1])]
        result.append(best(A))
    assert result==[0,0,0,0,0,0,0,0,0,1,2,3,4,4,4,4,5,6]
    print("Primitive shapes",Z,"clique bounds",result)
    return result
def audit(folder,last,lookup=None):
    tab=table()
    record=defaultdict(dict)
    jobs=0
    for n in range(31,last+1):
      for p in range((n+1)//2):
        stride,off,lim=1,0,26000000
        arg=f'{n}:{p}:{stride}:{off}:{lim}'
        file = lookup(n,p) if lookup else folder/f'{n}_{p}.log'
        log=file.read_text().strip()
        m=re.fullmatch(r'PASS (\d+) (\d+) 0 (\d+) 3'+r' (\[[0-9, ]+\])'*5+r' [0-9.]+',log)
        assert m and (int(m[1]),int(m[2]))==(n,p),(arg,log)
        fee=sum(tab[min((n-1)//g+1,17)] for g in range(1,n))
        goal=15*(comb(n,2)+(n+3)//4+1)-comb(n,3)+(n-1)**2//4-fee
        assert int(m[3])==goal
        a,b,c,d,e=map(ast.literal_eval,m.groups()[3:])
        assert len(d)==18 and len(a)==len(b)==len(c)==5
        assert 0<a[0]<=16384 and 0<a[1]<=12000 and a[2]<goal and a[4]<=lim
        assert d[0]>0 and all(0<=x<=d[0] for x in d[2:10])
        assert e==[stride,off,b[1],b[1]] and b[1]<=b[0]
        row=record[n,p,stride]
        assert off not in row
        row[off]=(a[:4],d,b[0],b[1],a[4])
        jobs+=1
    used=defaultdict(dict)
    for (n,p,stride),group in record.items():
        assert set(group)==set(range(stride)),(n,p,stride,set(group))
        assert all(row[:3]==group[0][:3] for row in group.values())
        assert sum(row[3] for row in group.values())==group[0][2]
        assert p not in used[n]
        used[n][p]=sum(row[4] for row in group.values())
    for n in range(31,last+1):
        assert set(used[n])==set(range((n+1)//2)),(n,sorted(used[n]))
        print("PASS",n,len(used[n]),"pivots",sum(used[n].values()),"recursive calls")
    assert [sum(used[n].values()) for n in range(31,35)]==[0,0,82648,3052463]
    print("Total",jobs,"jobs",sum(map(len,used.values())),"pivots")
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("folder",type=Path)
    args=p.parse_args()
    audit(args.folder,34)
