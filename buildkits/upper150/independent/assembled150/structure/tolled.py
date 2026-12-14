"""Coupled clipped payments and triple prices."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from age import *
from toll import tolls
from mixedslots import fees
from slotgraph import row,width

@cache
def stock(n,h,k,D):
    packs=packages(n,h,D,6)
    return [(w,v,row(n,k,D,min(n,width(m(n)-D)+6*i+5) if D<m(n) else n) -fees(n,h,k) if k>=6 else 10**9) for i,(w,v) in enumerate(packs)]
@cache
def alternatives(n,h,k,a):
    # u,v are upper bounds for witness sizes including c, j intersection size including c.
    def pair(u,v,j):
        s=j-1
        t=k-1
        b=u-j
        z=v-j
        raw=s*t*(2*n-4-s-t)//2 + b*z*(2*n-4-2*s-b-z)//2
        return raw,raw+s*tolls(n,2)[t]+b*tolls(n,2)[z]
    def opt(u,v,j0,j1):
        vals=[pair(u,v,j) for j in range(j0,j1+1)]
        return tuple(map(max,zip(*vals)))
    initial=witness(n,h,k,a)
    first=(initial[0],initial[0]+(a-1)*tolls(n,2)[k-1]) if k<h else initial
    if k==h or k<5 or a<k-1:return [(k,n-2 if a<k else 0,False,*first)]
    ans=[]
    if a==k-1:
        ans.append((k,n-2,False,*opt(a,a,2,k-2)))
    united=tuple(map(min,zip(first,opt(k,k,2,k-2))))
    ans.append((k,int(a<k),a<k,*united))
    ans.append((k+1,n+int(a<k),a<k,*first))
    return ans
def trial(n,h,step):
    assert 150<=n<=209 and 12<=h<=15 and step>0
    q=QNEW[h];s=bnd(n,2)-2
    R=comb(n-1,2)-comb(n-1-h,2)
    J=goal(n)-M(n)-R
    L=max(n-1,lower(n,h))
    assert q>=s>0
    groups=defaultdict(list)
    fee=tolls(n,2)[h]
    lam=q-comb(h-1,2)
    for d in range(0,m(n)+1,step):
        D=min(m(n),d+step-1)
        packs=packages(n,h,D,6)
        W=max(w for w,v in packs)
        gap=totalprice(n,h,D)
        cost=lam*W+gap
        if medium.uncovered(n,m(n)-D)+cost<q*(L+1):continue
        B=max(v+lam*w for w,v in packs)+gap
        for k in range(3,h+1):
            def thresholds(v,a,kk,nr):
                p=triple(1)[kk][1]
                p2=min(triple(2)[kk][2],comb(kk-1,2)-(kk-1)//2)
                assert 1<=p<s
                r0=triple(1)[max(3,a)][1]
                charges=[(p,0)]
                if p<p2<v:charges.append((p2,medium.surcharge(n,kk,m(n)-D,p2)))
                return [(r,e-(q-v)*(L+1)-v*(J+d+1)-r*R+(r-r0)*nr) for r,e in charges]
            results=[]
            for a in range(2,k+1):
              for kk,nr,one,raw,wtd in alternatives(n,h,k,a):
                cap=min(raw,(wtd+W)//2)
                delta=shortfall(n,k,a,0)[0]
                if one:delta+=max(0,shortfall(n,k,a,0)[1]-1)
                need=J+d+1+delta
                if cap<max(L+1,need):continue
                tests=[]
                for v in [q,s]:
                    lb,reb=shortfall(n,k,a,v)
                    if one and reb>v:lb,reb=lb+reb-v,v
                    costs=thresholds(v,a,kk,nr)
                    if any(B+z<lb for r,z in costs):break
                    tests.append((v,lb,reb,costs))
                if len(tests)<2:continue
                for w,b,wk in stock(n,h,kk,D):
                    u=wk-R+fee+nr
                    cap=min(raw,(wtd+w)//2)
                    if cap<max(L+1,need) or wtd+u<2*need:continue
                    cm=min(R,cap-need)
                    line=[]
                    for v,lb,reb,costs in tests:
                        terms=[(v*(cap-J-d-1),0),(v*((wtd+u)//2-J-d-1),v)]
                        for r,z in costs:
                            terms.extend([(b+gap+z+lam*w,r),(b+gap+z+lam*u,r+2*lam)])
                        for t,y in terms:
                            if y<v:cm=min(cm,(t-lb)//(v-y))
                        line.append((v,lb,reb,terms))
                    if cm<0:continue
                    outcome=[]
                    for v,lb,reb,terms in line:
                        val=min(t+y*cm for t,y in terms)
                        if val<lb+v*cm:break
                        outcome.append(val+reb+1)
                    if len(outcome)==2:results.append(outcome)
            if results:
                groups[k].append((d,D,*map(max,zip(*results))))
    for k,rows in groups.items():
        print('start',n,h,q,s,0,m(n),k)
        for row in rows:print('box',*row)
        print('end',flush=True)
if __name__=='__main__':
 if len(sys.argv)==1:raise ValueError('Give at least one range')
 for z in sys.argv[1:]:
    n0,n1,h0,h1,step=map(int,z.split(','))
    assert n0<=n1 and h0<=h1
    for n in range(n0,n1+1):
        for h in range(h0,h1+1):trial(n,h,step)
