"""Shortfalls at one specific threshold."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from fabric2 import data,private,norm,pack
from figaudit import charges
from math import comb
from functools import cache
@cache
def supplied():
    rows=[]
    for k in (5,6):
        for Y,a in charges(k).items():
            cost=private(Y)+a
            rows.append((k,int(cost==comb(k-1,2)),Y,private(Y)))
    for (k,l,Y),delta in data().items():
        rows.append((k,int(k==l+1),Y,private(Y)))
    return tuple(rows)
def caps(k,u,q):
    loss={}
    for i,f,Y,v in supplied():
        if i<k:continue
        amount=(u if f else q)-v
        if amount>0:loss[Y]=max(loss.get(Y,0),amount)
    return pack(loss)if loss else [0]
if __name__=='__main__':
    tables={}
    for k,u,q in [(5,6,7),(6,10,14),(7,15,21),(8,21,32),(9,28,42)]:
        for a,b in ((u,q),(u,u),(u-2,q),(u-2,u-2)):
            tab=caps(k,a,b)
            tables[k,a,b]=tab
            print(k,a,b,len(tab),tab[-1],flush=True)
    sys.path.insert(0,str(Path(__file__).resolve().parent))
    from tables import TABLES
    assert tables==TABLES
    print("Checked",len(tables),"tables")
