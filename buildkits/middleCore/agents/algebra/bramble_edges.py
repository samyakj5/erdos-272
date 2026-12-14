"""Two repeated slots with an ordinary interval in the middle."""
from functools import cache
from math import gcd
@cache
def bnd(n,d):return (n+d-1)//d
@cache
def arc_edges(n,L,q):
    ret=[]
    for d in range(1,(n-1)//(L-1)+1):
        for e in range(d+1,(n-1)//(L-1)+1):
            g=gcd(d,e);D=d//g;E=e//g;T=bnd(n,g);s=d*E
            def possible(u,v,a):
                # length L prefixes sliding to meet [0,2q]
                A=(L-1)*D;B=(L-1)*E;R=(2*q)//g
                sepa=(L-2)*D;sepb=(L-2)*E
                loA=-A;loB=-B;W=R+B+1
                good=[]
                for delta in range(-B-R,A+R+1):
                    r=sum(delta<=i*D<=delta+B and (i*D-delta)%E==0 for i in range(L))
                    good.append(r<=a and max(A,delta+B)-min(0,delta)<T)
                mask=sum(int(ok)<<i for i,ok in enumerate(good))
                # delta = (k-B)-(i-A), index = k-i+A+R 
                windows=[(mask>>(A+R-i))&((1<<W)-1)for i in range(A+R+1)]
                for i in range(0,A+R+1-(u-1)*sepa):
                    for j in ([i] if u==1 else range(i+sepa,min(i+T-A,A+R+1),D)):
                        ok=windows[i]&windows[j]
                        if not ok:continue
                        if v==1:return True
                        for db in range(sepb,min(W,T-B),E):
                            if ok&(ok>>db):return True
                return False
            for u in range(1,min(2,bnd(n,d)//(L-1))+1):
                for v in range(1,min(2,bnd(n,e)//(L-1))+1):
                    if possible(u,v,1):continue
                    val=5 if g>1 else 0
                    if D>1:val+=bnd(n,s)
                    if g%2==0 and D%2==1 and E%2==1 and possible(u,v,2):
                        val+=max(0,bnd(n,s//2)-2)
                    ret.append(((d,u),(e,v),val+2*q+1))
    return ret
if __name__=='__main__':
    print(arc_edges(70,6,3))
