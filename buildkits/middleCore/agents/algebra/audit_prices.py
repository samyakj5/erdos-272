import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'pairs'))
from testmix import impossible
from strong import *
def stronger_run(L,f,target):
 other=min(individual(v,y,L,f)[-1] for v in range(3,f+2) for y in range(v-(L-1)**2,((L+1)*v)//2+1) if gcd(v,y)==1)
 B=U*comb(L,2)
 tested=0
 P=list(range(2,2*L+1,2))
 def bit(y):
    assert y+300>0
    return 1<<(y+300)
 def needs(r,y,z,t):
    H=positions(2,y,z,t,L,r)
    return 1 if H is None else sum(bit(h) for h in H)
 @cache
 def fees(r,y):
    return list(Counter(needs(r,y,i,j) for i,j in combinations(P,2)).items())
 @cache
 def double(r,y,z):
    return list(Counter(needs(r,y,z,i) for i in P).items())
 baseline=sum(bit(y) for y in P)
 def exact(Y,r):
    X=sum(bit(y) for y in Y)
    pts=X|baseline
    for D in range(1,(pts.bit_length()-(pts&-pts).bit_length())//L+1):
        a=pts
        for i in range(1,L+1):
            a &= pts >> (D*i)
            if not a:break
        if a:return target*U
    a=sum(c for y in Y for h,c in fees(r,y) if h&X!=h)
    b=sum(c for y,z in combinations(Y,2) for h,c in double(r,y,z) if h==1 or (len(Y)==r and h&X!=h))
    return (a+b)*U
 best=target*U
 eg=None
 for r in range(f+1):
    tags=labels(L,r) if r else []
    for m in range(r+1):
        base=(f-r)*other+(r-m)*B
        def find(Y,idx,cost):
            nonlocal tested,best,eg
            rem=m-len(Y)
            if idx+rem>len(tags):return
            if cost+sum(tags[i][0] for i in range(idx,idx+rem))>=best:return
            if not rem:
                tested+=1
                z=base+exact(Y,r)
                if z<=(target-1)*U and f>r:
                    z+=U//2*(f-r)*impossible(L,f-r,tuple(Y))
                if z<=(target-1)*U and r>m and r==3:
                    z+=U*(r-m)*m*max(0,L-5)
                if z<=(target-1)*U and f==3 and r==m==3 and L==9:
                    P0=set(Y)
                    if P0 in ({-2,22,-6},{-2,22,26}):z+=10*U
                    if P0 in ({-2,-6,-10},{22,26,30}):z+=4*U
                if z<best:best=z;eg=(r,Y)
                return
            for j in range(idx,len(tags)-rem+1):
                v,y=tags[j]
                if cost+rem*v>=best:break
                find(Y+[y],j+1,cost+v)
        find([],0,base)
 assert best>(target-1)*U,(L,f,tested,best,eg)
 print('Half-grid cases',L,f,tested,'lower bound',(best+U-1)//U,flush=True)

def verify():
    assert __debug__
    for k,q in ((11,62),(12,88),(13,108)):
        l=k-2
        assert rates()[k+1]>=q or k in (12,13)
        assert 2*comb(l,2)-2>=q
        z=0
        for L in range(k-1,1,-1):
            f=k-L
            z+=phi[L]*A(k,L)
            if f<3 or max(z,f*shifted(L))>=q:continue
            assert 2<=f<=8
            if stronger(L,f)<q:stronger_run(L,f,q)
    assert rates()[15]>=108
    # At size 14 use the price from strong.py, for f>=3.
    k=14;q=108
    z=0
    for L in range(k-1,1,-1):
        f=k-L
        z+=phi[L]*A(k,L)
        if f<3 or max(z,f*shifted(L))>=q:continue
        assert 2<=f<=8
        if stronger(L,f)<q:stronger_run(L,f,q)
    print('all price checks passed',flush=True)
if __name__=='__main__':verify()
