"""Conditional restrictions from the intersection with one exceptional row."""
from functools import lru_cache

@lru_cache(100000)
def signature(mask,b,P,Q):
    """The mask is on a grid of width b, P,Q the floor/ceiling of the pivot."""
    if not mask:
        return ()
    bits=[]
    while mask:
        bit=mask&-mask
        mask-=bit
        bits.append(bit.bit_length()-1)
    left=max((x for x in bits if x<=P),default=-1)
    right=min((x for x in bits if x>=Q),default=b)
    bad=[]
    for x,y,z in zip(bits,bits[1:],bits[2:]):
        if x+z != 2*y:
            # All actual members on this grid span the pivot.
            l,r=min(P,x),max(Q,z)
            if bad and bad[-1][1]==r:
                bad.pop()
            if not bad or bad[-1][0]!=l:
                bad.append((l,r))
    if right-left<=6 or left==P==Q:
        left,right=P,Q
    return left,right,tuple(bad)

def gridmask(mask,d,j,b):
    if d==1:return mask
    return sum(((mask>>(j+i*d))&1)<<i for i in range(b))

def program(choices,b,P,Q):
    """Reuse each suffix of identical restrictions. Include the unrestricted trace."""
    plain=(P,Q,())
    layers=[]
    linked={s:0 for s in set(choices)|{plain} if s}
    for l in range(P,-1,-1):
        index={}
        for s,child in linked.items():
            left,right,bad=s
            upper=next((r-1 for x,r in bad if x>=l),b-1)
            bottom=right if left<l and right>max(l+5,Q) else 0
            key=(child,upper,min(upper+1,bottom))
            linked[s]=index.setdefault(key,len(index))
        layers.append(tuple(index))
    return tuple(layers),linked

class Grid:
    def __init__(self,n,p,d,j,masks):
        self.n,self.p,self.d,self.j=n,p,d,j
        b=self.b=1+(n-1-j)//d
        P=self.P=(p-j)//d
        Q=self.Q=(p-j+d-1)//d
        assert -1<=P<=Q<=b and b>=5
        if P<0 or Q>=b or b<6:
            self.inactive=len(masks)+1
            return
        self.inactive=0
        signs=[signature(gridmask(m,d,j,b),b,P,Q) for m in masks]
        layers,linked=program(set(signs),b,P,Q)
        self.layers=layers
        self.indices=[linked[(P,Q,())]]+[linked.get(s,-1)for s in signs]
    def capacities(self,c,den,price,root_cost):
        """The first value is unconditional, the remaining values condition on a row.
        price[l][r-l-1] is in units of 1/den, including all non-slot deductions.
        root_cost(l,r,x) returns the through-root deduction in whole quarters.
        """
        if self.inactive:return [0]*self.inactive
        b,P,Q=self.b,self.P,self.Q
        x=c//self.d if c%self.d==self.j else -1
        award=84*den
        zero=[0]*b
        past=[zero]
        for l in range(b-1,-1,-1):
            first=max(Q,l+(5 if l<=x<=l+5 else 6))
            base=[0]*b
            z=0
            for r in range(l+1,b):
                z-=price[l][r-l-1]+den*root_cost(l,r,x)
                base[r]=z
            nextrows=[]
            instructions=self.layers[P-l] if l<=P else ((0,b-1,b),)
            adjusted={}
            for child,upper,bottom in instructions:
                start=max(first,bottom)
                pay=adjusted.get(start)
                if pay is None:
                    pay=base[:]
                    for r in range(start,b):
                        pay[r]+=award*(r-start+1)
                    adjusted[start]=pay
                # A previous row requires y>=k. The vertex at k=l
                # permits the empty row. The next row has index l+1.
                suffix=past[child]
                upper=min(upper,len(suffix)-1)
                best=None
                row=[0]*(upper+1)
                for r in range(upper,l,-1):
                    value=pay[r]+suffix[r]
                    if best is None or best<value:best=value
                    row[r]=best
                stop=suffix[l+1] if l+1<b else 0
                row[l]=max(stop,best) if best is not None else stop
                nextrows.append(row)
            past=nextrows
        values=[r[0]//den for r in past]+[0]
        return [values[k] for k in self.indices]


def simultaneous(P,grids,n,p,c,phases):
    """For 43<=n<=53 use all measured steps through floor((n-1)/5)."""
    assert 43<=n<=53
    D=(n-1)//5
    assert 8<=D<=10
    def slots(l,r,x):
        if x<0:return 0
        return 11*P.pairs(l,r,x)
    C={}
    for d in range(2,D+1):
        rate=int(d in P.PRIMES)
        for j in range(d):
            G=grids[d,j]
            col=[[4*rate*P.hull(r-l+1)for r in range(l+1,G.b)]for l in range(G.b)]
            C[d,j]=G.capacities(c,1,col,slots)
    size=len(C[2,0])
    free=[max(C[7,j][i]for j in range(7))for i in range(size)]
    threes=[[C[3,b][i]+(max(C[9,j][i]for j in range(b,9,3))if D>=9 else 0)
             for i in range(size)]for b in range(3)]
    result=[0]*size
    for a in range(2):
        twos=[C[2,a][i]+max(C[4,j%4][i]+C[8,j][i] for j in range(a,8,2))
              +max(C[5,j%5][i]+(C[10,j][i]if D>=10 else 0) for j in range(a,10,2))
              +free[i] for i in range(size)]
        for b in range(3):
            r=next(k for k in range(6)if k%2==a and k%3==b)
            unit,col=P.ordinary(n,a,b)
            costs=[[4*v for v in row]for row in col]
            ordinary=grids[1,0].capacities(c,3*unit,costs,slots)
            values=[]
            for i in range(size):
                u=ordinary[i]+twos[i]+threes[b][i]+C[6,r][i]
                values.append(u)
                result[i]=max(result[i],u)
            phases.append(values)
    assert result[0]==P.crt6(n,7,21,11,c,p)
    assert max(result)==result[0] and min(result)>=0
    return result
