"""Offline comparison of root tariffs against the spare charge on the other lists.
Run with python3 -IB check_extreme.py.
No box tests, ledger reads, native imports, or file writes.
"""
import ast
from functools import cache, lru_cache
from itertools import accumulate
from math import comb,gcd,isqrt
from pathlib import Path
from collections import Counter
import sys
if not __debug__:raise RuntimeError('assertions required')
BASE = Path(__file__).resolve().parent / 'middleCore/agents/algebra'
N = 150
pr = [[p for p in range(2,g+1) if g%p==0 and all(p%d for d in range(2,isqrt(p)+1))]for g in range(N)]
div = [[p for p in range(2,g+1) if g%p==0]for g in range(N)]
phi = [sum(gcd(i,g)==1 for i in range(1,g+1))for g in range(N)]

def extract(src, names, context):
    raw=ast.parse((BASE/(src+'.py')).read_text())
    nodes=[f for f in raw.body if isinstance(f,ast.FunctionDef)and f.name in names.split()]
    assert len(nodes)==len(names.split())
    exec(compile(ast.Module(nodes,type_ignores=[]),src+'.py','exec'),context)

rates=globals().copy()
extract('plus','ideal_groups rebate pair_prices',rates)
extract('toll','groups ideals tolls charged',rates)
extract('limb','width adjust layers',rates)
class Limb:
    layers=staticmethod(rates['layers'])
rates['limb']=Limb
extract('evergreen','ten',rates)
tight=rates.copy()
extract('trellis','phi width chains items direct',tight)
extract('lower','bound_regular bound_short regloss',rates)
def fees(n,k):
    full=sum(rates['bound_regular']((n-1)//d+1,k)for d in range(2,(n-1)//2+1))
    gain=n-1+full-rates['regloss'](n,n,k)
    shortgain=max(0,gain-(n-2)-max(sum(max(0,k-1-g//d)for d in div[g])for g in range(1,n)))
    return gain,shortgain

def cases(n,k,branch):
    if branch==1:
        p,s=fees(n,k)
        for u,v,i,m,cr in ((k,k,2,k-2,p),(k-1,k,1,k-2,p-1),(k-2,k,1,k-3,0),(k-1,k-1,2,k-2,s)):
            for j in range(i,m+1):yield u,v,j,cr
    else:
        yield k,k,(1 if branch==2 else k-1),0

def check(n,k,h,t,branch,ten,tolls):
    delta=max(0,tolls[h]-ten[h])
    if not delta:return None
    stronger=tight['direct'](n,t,h,10)
    v=[max(0,ten[i]-stronger[i]) for i in range(11)]
    assert all((n-2)-q+min(ten[q+1],stronger[q+1])-min(ten[q],stronger[q])>=10 for q in range(10))
    gains=0,0
    if t==3:
        L=k+int(branch>1)
        values=[]
        for r in (1,2):
            old=[0]*11 if r==1 else rates['ten'](n,r)
            new=tight['direct'](n,r,L,10)
            values.append(tuple(3*((old[i]-new[i])//r)for i in (h,h-1)))
        gains=tuple(max(0,min(p))for p in zip(*values))
    def prices(Q,credit=0):
        base=sum(q*(n-2-i)-comb(q,2)+ten[q] for i,q in enumerate(Q,1))-t*credit
        save=sum(v[q]for q in Q)+min(gains[0],gains[1]+k-1,
                                    gains[0]+k-1-max([0]+[v[q]-v[q-1]for q in Q]))
        return base,base-save
    maximal=tight['direct'](n,t,h,2*k)
    # On equal length tails choose the order for which a least anchor
    # faces only partners to its right. The choice is free as both
    # orientations have the same cost. The saving also survives shortening.
    bonus=[min(ten[i],stronger[i])-min(ten[i],stronger[i],maximal[2*i]//2) for i in range(k+1)]
    single=prices([k-1]*(k-1))
    rows=[]
    for u,vv,j,cr in cases(n,k,branch):
        x=[prices([k-1]*(j-1)+[b]*a,cr)for a,b in ((u-j,vv-j),(vv-j,u-j))]
        A,B=map(min,zip(*x))
        if u==vv:B-=min(bonus[u-j],bonus[u-j-1])
        rows.append((A,B,(u,vv,j,cr)))
    O,P=(min(single[i],max(row[i]for row in rows))for i in (0,1))
    return O-P-delta,(n,k,h,t,branch),delta,O-P,gains,v,max(rows),max(rows,key=lambda row:row[1])


def schedule(path):
    """Return disjoint ownership of every nominal choice before exclusions."""
    rows = path.read_text(encoding="utf-8").splitlines()
    assert len(rows) == 499
    owner = {}
    for row in rows:
        nn, kk, items, driver, *args = row.split()
        n, k = int(nn), int(kk)
        assert args and "--simple" in args
        for code in items.split(","):
            h, j = divmod(int(code), 10)
            key = n, k, h, j
            assert key not in owner, key
            owner[key] = driver
    nominal = {(n,k,h,j) for n in range(42,150)
               for k in (7,8) if k==7 or n>=66
               for h in range(k,8 if n<=50 else 9 if n<=59 else 11)
               for j in (1,2,3)}
    assert owner.keys() == nominal and len(nominal)==1917
    candidates = {(n,k,h,j) for n,k,h,j in nominal if n<=119 and k<h}
    omitted = {key for key in candidates if key[2]>8
               and owner[key]=="check80/willowrun.py"}
    assert len(candidates)==891
    assert Counter(k for n,k,h,j in omitted)=={7:223,8:200}
    required = candidates - omitted
    assert len(required)==468
    return required


def main():
    if len(sys.argv)!=1:
        raise SystemExit("Use check_extreme.py without a range argument")
    required = schedule(BASE/"check42"/"coreplan.txt")
    seen = {}
    for n in range(51,120):
        for s in (2,3):
            direct = rates["ten"](n,s)
            upper = rates["tolls"](n,s)
            for nn,k,h,j in sorted(required):
                if nn != n:
                    continue
                result = check(n,k,h,s,j,direct,upper)
                key = n,k,h,j,s
                assert result is not None and key not in seen, key
                margin, identity, delta, saving = result[:4]
                assert identity == (n,k,h,s,j)
                assert delta == upper[h]-direct[h] > 0
                assert margin == saving-delta > 0, (key,delta,saving)
                seen[key] = delta, saving, margin
    expected = {(*row,s) for row in required for s in (2,3)}
    assert seen.keys()==expected and len(seen)==936
    assert Counter(key[4] for key in seen)=={2:468,3:468}
    assert min(values[2] for values in seen.values())==4
    assert seen[97,7,8,3,3]==(46,50,4)
    for key in sorted(seen):
        print("ROW",*key,*seen[key])
    print("PASS mixed prices 468 936 4",flush=True)


if __name__ == "__main__":
    main()
