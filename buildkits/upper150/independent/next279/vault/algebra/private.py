"""Charge assignments at the crossing of two ordinary intervals."""
from tiny import *
@cache
def price_row(M,L,t,g):
    # Width c=1..g-1. Upper on t times count, with usual baseline.
    fees=edgefees(M,t)[g]
    cut=(M-1)//(L-1-t)
    vals=[M-2+fees]
    total=0
    intervals=[]
    for u in (1,*div[g]):
        d=g//u
        ext=(M-1-g)//d
        intervals.append((d,u-1+ext))
    for c in range(1,g):
        v=M-2+fees-(c if c>=cut else 0)
        r=2+sum(spaces-(d<=c) for d,spaces in intervals if 3*d>=2*(c+1))
        if M-c<L-1:v=0
        elif L>1+r:v=min(v,t*((M-c-r)//(L-r-1)))
        vals.append(min(v,vals[-1]))
    return vals

@lru_cache(80000)
def shape_cost(M,L,t,D,z,w):
    D=min(D,w-2)
    if z<=0 or D<=0:return 0
    prices=[None]+[price_row(M,L,t,g)for g in range(1,w)]
    freq=[]
    for i in range(1,min(D,isqrt(z))+1):
        x=z-i*D
        u=min(2*D,w-1,z//i+i)
        for j in range(i,min(D,z//i,w-1-i)+1):
            a=min(u,D+i+x//j)
            # Algebra gives a>=i+j
            g=w+1-i-j
            v=prices[g][w-a]
            freq.append(v)
            if i!=j:freq.append(v)
    if len(freq)<=z:return sum(freq)
    freq.sort(reverse=True)
    return sum(freq[:z])
@lru_cache(80000)
def shape(B,G,t):
    w=B.M-G.lo;M=B.M;L=B.lower()
    z=G.hz;D=max(1,(w-1+G.ha)//2)
    plain=fast_anchor(B,G,t)
    if z>2000 or w-(B.N-G.hi)>8:return plain
    return min(plain,max(shape_cost(M,L,t,D,z,a)for a in range(B.N-G.hi,w+1)))

def pinch(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    best=steep(B,G,limit,level,refined,dbg,early)
    if not level or (early is not None and best[0]<=early):return best
    M=B.M;k=B.K;L=B.lower();o=G.hi
    X=Geometry(B,G,2)
    near=[X.near(i)for i in range(1,(L-2)//3+1)]
    for t in range(2,min(L-2,3)+1):
        e=o*star(M,t,k)+(star(M,t,B.V)-star(M,t,k) if o else 0)
        u=shape(B,G,t)
        got=min((e*y+u*z+sum(c*w for c,w in zip(C,near)))//d for y,z,C,d in prices(L,t))
        best=min(best,(got,t,'private'))
        if early is not None and best[0]<=early:return best
    return best
verifier.estimate=pinch
if __name__=='__main__':
    args=[int(x)for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for line in open('tinysample.log'):
            p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
            if B.N>150 or delta<=0:continue
            v,t,form=pinch(B,G)
            q=(B.budget4()+G.minimum(B.N))//4
            print(B.N,B.K,B.H,B.branch,c-q,v-q,form,t,flush=True)
