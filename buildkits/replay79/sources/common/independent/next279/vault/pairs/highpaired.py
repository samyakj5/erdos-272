import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from strong import *
def mixed_charges(n,k,j,D):
    x=[]
    for a,b in zip(strongcharges(k),strongcharges(j)):
        assert not any(b[len(a)-1:])
        x.append([max(r,s) for r,s in zip(a,b)])
    sole,hub,mix=x
    l=k-2
    total=0
    for d in range(1,(n-1)//(l-1)+1):
        B=bnd(n,d)
        v=(B-3)//(l-3)
        cost=local(n,D,d,l,hub,False)
        if d>=2:
            leaf=local(n,D,d,l,mix,False)
            cost+=max(leaf,(d-1)*v*mix[1])
            if d>=3:cost=max(cost,3*leaf)
        total+=cost+2*U*local(n,D,d,l+1,sole,True)
    return (total+2*U-1)//(2*U)

def high(n,k,j,h):
    assert 150<=n<=MAX and 2<=k<j<=h<n-2
    low=Q[k]
    q=Q[j]
    l=k-1
    a=j-1
    e=low-comb(l,2)+l//2
    e2=q-comb(a,2)+a//2-e
    J=goal(n)-M(n)-(n-2)
    rho=loss(n,q,k)
    R=comb(n-1,2)-comb(n-1-h,2)-(n-2)
    D=m(n)
    worst=-10**12
    while D>=0:
        pay=e*one_label(n,k,D)+max(0,e2)*one_label(n,j,D)
        pay+=mixed_charges(n,k,j,D)
        B=budget(n,D)+pay-rho+(q-low)*R
        new=B//q-J-1
        worst=max(worst,new-D)
        if new>=D:break
        D=new
    return worst
if __name__=='__main__':
    for a,b,k,j,h in [(300,330,15,16,18),(300,350,14,17,19),(300,315,14,16,16)]:
        for n in range(a,b+1):
            assert high(n,k,j,h)<0,(n,k,j,h)
        print(a,b,k,j,h,'passed',flush=True)

