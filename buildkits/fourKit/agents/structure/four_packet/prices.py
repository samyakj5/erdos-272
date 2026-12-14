"""Independent evaluation of Lemma pairs-clipped on the small boards."""
from pathlib import Path
from math import gcd
from functools import cache
from itertools import accumulate
@cache
def prime(u):return u>1 and all(u%i for i in range(2,u))
@cache
def phi(u):return sum(gcd(i,u)==1 for i in range(1,u))
@cache
def enumerate_ideals(g):
    divisors=[x for x in range(2,g+1) if g%x==0];out=[]
    def visit(i,D,bd):
        if i==len(divisors):
            if sum(prime(x) for x in D)>=2:out.append((D,bd))
            return
        u=divisors[i];ps=[v for v in divisors if prime(v) and u%v==0]
        if all(u//p in D or u==p for p in ps):
            visit(i+1,(*D,u),bd);visit(i+1,D,bd+int(len(ps)>1))
        else:visit(i+1,D,bd)
    visit(0,(),0)
    return tuple(out)
@cache
def width(C):
    if not C:return 0
    x,*p=C
    return max(width(tuple(p)),1+width(tuple(y for y in p if gcd(x,y)==1)))
@cache
def chains(v):
    return ((v,),)+tuple((*P,v)for u in range(2,v)if v%u==0 for P in chains(u))
@cache
def fee(n,g,k,t,D,boundary):
    b=k-t;s=b+1
    I=2+sum(phi(v)for v in D)
    J=boundary*t
    least=max(I,s+(s+1)//3)
    if least>n:return 0
    Y={u:sum(phi(z)for z in D if u%z)for u in D}
    valid={u:s+Y[u]for u in D if 1+(n-1)//(g//u)>=s}
    R={a:min(2*t,(n-1-g)//(g//a))for a in (1,*D)}
    @cache
    def score(P,v):
        total=0
        for a,r in R.items():
            w=width(tuple(x//a for x in P if x>a and x%a==0))
            if w:
                total+=r*w
                if v==-2 or (v%a and v!=-1):total-=r if a%2 else (r+1)//2
        return total
    best=0
    for V in {least,*(z for z in valid.values()if least<=z<=n)}:
        P=tuple(u for u,z in valid.items()if z<=V)
        while P:
            val,v=min((score(tuple(u for u in P if u not in C),a)-Y[a],a)for a in P for C in chains(a))
            best=max(best,J+min(b-V+score(P,-1),b-I+score(P,-2),val))
            P=tuple(u for u in P if u!=v)
        best=max(best,J+b-V)
    score.cache_clear()
    return best
@cache
def antichain(P):
    if not P:return 0
    v,*r=P
    return max(antichain(tuple(r)),1+antichain(tuple(x for x in r if x%v)))
@cache
def arms(n,g,k,t,D,b):
    J=fee(n,g,k,t,D,b)
    if not J:return 0
    w=antichain(D)
    C=[]
    for a in (1,*D):
        nu=sum(u%a==0 and prime(u//a)for u in D)
        if not nu:continue
        r=min(2*t,(n-1-g)//(g//a))
        C.append((a,r*nu,r if a%2 else (r+1)//2))
    best=sum(x-y for a,x,y in C)
    for bits in range(1<<len(C)):
        active={a for i,(a,x,y)in enumerate(C)if bits>>i&1}
        if all(all(a in active or u%a for a,_,_ in C)for u in active):
            se=sum(x for a,x,y in C if a in active)
            out=sum(x-y for a,x,y in C if a not in active)
            best=min(best,out+se-((se+w-1)//w))
    return min(J,k-t-2+t*b-sum(phi(u)for u in D)+best)
def costs(n,k,t):
    items=[]
    for g in range(2,n):
        for D,b in enumerate_ideals(g):
            F=arms(n,g,k,t,D,b)
            if F>0:items.append(((1<<g)+sum(1<<(g//u)for u in D),F))
    tx=[([0]*n)for _ in range(11)]
    def go(i,used,q,x):
        y=used.bit_length()-1 if used else 0
        tx[q][y]=max(tx[q][y],x)
        if q==10:return
        for j in range(i,len(items)):
            a,b=items[j]
            if not used&a:go(j+1,used|a,q+1,x+b)
    go(0,0,0,0)
    for i in range(11):
        if i:tx[i]=list(map(max,tx[i],tx[i-1]))
        tx[i]=list(accumulate(tx[i],max))
    return tuple(j*(n-k+t)-j*(j-1)//2+max(tx[i][x]+tx[j-i][n-1-x]for i in range(j+1)for x in range(n))for j in range(11))

def check(lines):
    expected={(n,t,k) for n in range(42,70)for t in (1,2)for k in range(4,11)}
    rows=0
    high=-1000
    for s in lines:
        n,t,k,*a=map(int,s.split())
        expected.remove((n,t,k))
        assert len(a)==11 and a[0]==0
        assert all(y-x>=12 for x,y in zip(a,a[1:]))
        w=costs(n,k,t)
        assert all(d<=v for d,v in zip(w,a)),(n,k,t,w,a)
        high=max(high,max(v-d for d,v in zip(w,a)))
        rows+=1
    assert not expected
    return rows,high

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    root=Path(__file__).resolve().parents[3]
    local=root/'agents/structure/tab4259.log'
    fjord=root/'independent/next279/fjord/algebra/tab51.log'
    for t in local,fjord:
        assert t.read_bytes()==(root/'independent/evo01'/t.relative_to(root)).read_bytes()
    print('Checked',*check(local.read_text().splitlines()+fjord.read_text().splitlines()))
