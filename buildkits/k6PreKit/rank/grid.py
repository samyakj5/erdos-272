"""Fresh full rank calculation for a family of six-sets with no partially met 2..4 intersection.
Inputs are computed by shape_check.cpp. No result tables or precomputed bounds are loaded.
Use bash replay.sh on Linux with Python >=3.10, g++ >=10.
"""
from math import comb,gcd
import sys,ctypes as ct
from pathlib import Path
if not __debug__:raise RuntimeError('Enable assertions.')
here=Path(__file__).resolve().parent
root=Path(sys.argv[1]).resolve()
lib=ct.CDLL(str(root/'grid.so'))
I=ct.c_int
U=ct.c_uint64
build=lib.makebloom
build.argtypes=[I]*7+[ct.POINTER(U),ct.POINTER(I)]
build.restype=I
test=lib.testarms
test.argtypes=[I]*6+[ct.POINTER(I)]
test.restype=I
def read():
    seen=set();forms=[];counts={};primitive=0
    for line in (root/'shapes.txt').read_text().splitlines():
        m,k,v,one,g,split=map(int,line.split())
        assert m&1 and m.bit_length()<=53 and m.bit_count()==k and m not in seen
        seen.add(m);counts[k]=counts.get(k,0)+1
        assert 0<v<21 and v>=6 and split==int(v<(10 if one else 16))
        assert gcd(*(i for i in range(53) if m>>i&1))==g
        if g==1 and split:primitive+=1
        if k>=7:forms.append((m,3*(21-v)))
    assert primitive==5482 and counts=={6:7468,7:873,8:72,9:10}
    print("Primitive split exceptions",primitive,"all short normalized forms",counts,flush=True)
    return forms
def trial(n,p,table,bonus,depth):
    rows=[(m,v) for m,v,l,r in table if l<=p<=r]
    q=len(rows)
    assert 0<q<=29568
    x=(U*q)(*(m for m,v in rows));fee=(I*q)(*(v for m,v in rows))
    score=build(n,7,21,0,p,0,q,x,fee)
    assert score>=0,score
    threshold=63*(comb(n,2)+(n+3)//4+1)-3*(comb(n,3)-(n-1)**2//4)-3*bonus-1
    assert 0<threshold<2**30
    calls=0
    stack=[(0,p,0,n-1-p,0)]
    out=(I*10)()
    while stack:
        a,b,u,v,level=stack.pop()
        assert 0<=a<=b<=p and 0<=u<=v<n-p
        calls+=1
        result=test(a,b,u,v,threshold,2,out)
        assert result>=0
        if result:continue
        if level>=depth or (a==b and u==v):
            result=test(a,b,u,v,threshold,3,out)
            if result>0:continue
            if result<0 or (a==b and u==v):
                print('OPEN',n,p,(a,b,u,v),threshold,list(out),flush=True)
                raise ArithmeticError()
        if b-a>=v-u:
            k=(a+b)//2;stack.extend(((a,k,u,v,level+1),(k+1,b,u,v,level+1)))
        else:
            k=(u+v)//2;stack.extend(((a,b,u,k,level+1),(a,b,k+1,v,level+1)))
    return calls
def rank_key(t):
    m,z,l,r=t
    v=tuple(i for i in range(l,r+1)if m>>i&1)
    tag=None
    # Priority among equal weights is only a coloring heuristic. Consecutive
    # six-term cores with the same step and extra point are batched together.
    if len(v)==7:
        for j in v:
            core=[q for q in v if q!=j]
            d=core[1]-core[0]
            if all(y-x==d for x,y in zip(core,core[1:])):
                tag=max(tag or (0,0,0),(d,core[0],j))
    if tag:
        d,s,j=tag
        return -z,d,j%d,j,s,v
    return -z,99,0,0,0,v
def audit():
    forms=read()
    total=0
    done=0
    group,count=map(int,sys.argv[2].split(':'))if len(sys.argv)>2 else(0,1)
    assert 0<=group<count
    for n in range(53,34,-1):
        rows=sorted(((m<<i,z,i,i+m.bit_length()-1)for m,z in forms
                    for i in range(n+1-m.bit_length())),key=rank_key)
        assert len(set(x[0] for x in rows))==len(rows)
        bonus=15*n+12*((n-1)//5)
        pivots=(n+1)//2
        counts=[]
        for p in range(pivots-1,-1,-1):
            if (total+p)%count!=group:continue
            old=lib.flow_use()
            c=trial(n,p,rows,bonus,4)
            print('tested',n,p,'rectangles',c,'flows',lib.flow_use()-old,flush=True)
            counts.append(c)
            done+=1
        total+=pivots
        print('verified',n,bonus,len(rows),pivots,sum(counts),flush=True)
    assert total==423
    assert done==len(range(group,423,count))
    print('PASS 35..53 rank argument',done,'of',total,'pivots in shard',group,count,lib.flow_use(),'flows')
if __name__=='__main__':audit()


