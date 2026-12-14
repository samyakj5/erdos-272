"""Locate every smallest residue/rounding margin at n=42 and n=39."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'mid56'/'agents'/'algebra'/'check42'))
import portico5 as a, penthouse5 as b
from math import comb
def main():
    assert __debug__
    for n,h,f in [(42,8,3),(39,7,4),(49,8,4),(30,6,4),(29,5,4)]:
        k=max(h,6); q=comb(k-1,2);t=q-(6 if f==3 else 10)
        basic=f*(q*(comb(n,2)+(n+3)//4+1)-a.net(n)-a.overlaps(n)-a.price(n,a.EXACT[k]))
        V=[]
        for c in range((n+1)//2)if t else [0]:
            slots=t*(comb(n-1,2)-c//2-(n-1-c)//2-c)
            if f==4:
                W=b.rfee(k,q,t)
                rooted=sum(W(c//g,(n-1-c)//g) for g in range(1,n))
                reserve=b.reserve5(n,q,b.quota(n)) if h>5 else (4*q-16)*n+32*((n-1)//4)
            for p in range(n) if t else range((n+1)//2):
                if f==4:
                    money=basic-slots-rooted-reserve
                    g=b.bill6(n,k,q,t,c,p)
                    margin=money-g
                    if margin<=0:
                        value=b.crt6(n,k,q,t,c,p)
                        V.append((money-value,c,p,margin,slots,rooted,reserve,value))
                    else:V.append((margin,c,p,margin,slots,rooted,reserve,g))
                else:
                    bonus=3*(a.price(n,a.TABLES[h,q,q])-a.price(n,a.EXACT[h]))
                    margin=a.baseline(n,h,c,p)+bonus-a.reserve(n,q,t)
                    if margin<=0:
                        s=3*t//4;W=a.matrix(n,c,p,t,s)
                        U=a.fee(n,c,p,h,q,t,W)
                        value=a.fixedbill(n,c,p,h,q,W)
                        R=a.reserve(n,q,s)
                        if basic-U-value<=R:
                            R=max(a.endpoint_fee(n,c,y,p,q,s,n,W)for y in range(n)if y!=c)
                        S=sum(map(sum,W))//2
                        V.append((basic-U-value-R,c,p,margin,S,U,R,value-S))
                    else:V.append((margin,c,p,margin))
        L=min(v[0] for v in V)
        assert L>0
        print('BOARD',n,h,f,basic,L,len(V),sum(r[3]<=0 for r in V))
        for r in V:
            if r[0]<=max(2,L):print('BIND',n,h,f,basic,*r)
if __name__=='__main__':main()
