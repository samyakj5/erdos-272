"""Minimum size and a fixed pair on boards of at most 60 positions.

Standard Python 3.9 or later. No external libraries or data.
"""
from bisect import bisect_right
from functools import cache
from math import gcd


def allowance(K, x, y, available):
    """Extra unit above m-K+1 for minimum K. Coordinates are integers.
    Set available to the whole board if no exclusions are known."""
    if x > y:
        x, y = y, x
    g = y-x
    if K in (4, 5) and g in (6, 12, 18):
        return int(all(x + i*(g//6) in available for i in (-6, 0, 2, 3, 4, 6, 12)))
    if K == 6 and g == 12:
        return int((x-4 in available or y+4 in available) and
                   all(x+i in available for i in (-12,-6,0,2,3,4,6,8,9,10,12,18,24)))
    return 0


@cache
def orders(g):
    return tuple(u for u in range(2, g+1) if g % u == 0)


@cache
def phi(u):
    return sum(gcd(i,u) == 1 for i in range(1,u+1))


def ideals(D):
    if not D:
        yield ()
        return
    v = D[-1]
    for E in ideals(D[:-1]):
        yield E
        if all(d in E for d in orders(v)[:-1]):
            yield E+(v,)


@cache
def mixed(t):
    return sum(len(orders(u)) == 1 for u in orders(t)) >= 2


def boundary(g,D):
    return tuple(t for t in orders(g) if t not in D and mixed(t)
                 and all(u in D for u in orders(t)[:-1]))


@cache
def width(V):
    """Largest number of pairwise coprime ratios from V."""
    if not V:
        return 0
    return max(width(V[:-1]), 1+width(tuple(i for i in V[:-1] if gcd(i,V[-1]) == 1)))


@cache
def chains(u):
    return ((u,),) + tuple(C+(u,) for d in orders(u)[:-1] for C in chains(d))


def coarse(N,g,D,t):
    """Return all K giving a strictly positive excess by the coarse test.
    t=1 for counting. The same calculation handles clipped cost t=2."""
    assert t in (1,2)
    if sum(len(orders(u)) == 1 for u in D) < 2:
        return {}
    b = t*len(boundary(g,D))
    I = 2+sum(map(phi,D))
    outside = {u:sum(phi(v) for v in D if u % v) for u in D}
    length = {u:1+(N-1)//(g//u) for u in D}
    cap = {h:min(2*t,(N-1-g)//(g//h)) for h in (1,)+D}

    @cache
    def ext(P, anchor):
        answer = 0
        for h,r in cap.items():
            w = width(tuple(u//h for u in P if u>h and u%h==0))
            if w:
                answer += r*w
                if anchor == 0 or (anchor > 0 and anchor % h):
                    answer -= r if h%2 else (r+1)//2
        return answer

    @cache
    def trial(P):
        return min((min(ext(tuple(u for u in P if u not in C),v)
                        for C in chains(v))-outside[v],v) for v in P)

    output = {}
    for K in range(3,N+1):
        B = K-t
        s = B+1
        least = max(I, s+(s+1)//3)
        slots = {u:max(least,s+outside[u]) for u in D if length[u] >= s}
        result = 0
        for V in sorted({least,*slots.values()}):
            if V>N:
                break
            P = tuple(u for u in slots if slots[u]<=V)
            while P:
                c,v = trial(P)
                result = max(result,b+min(c,ext(P,0)+B-I,ext(P,-1)+B-V))
                P = tuple(u for u in P if u!=v)
            result = max(result,b+B-V)
        if result:
            output[K] = result
    return output


def exterior(g,D,maximum):
    """All possible unions of exterior ray segments on one side."""
    W = {0}
    for h in (1,)+D:
        segments = [0]
        for z in range(g//h,maximum+1,g//h):
            segments.append(segments[-1] | (1<<(z-1)))
        W = {u|v for u in W for v in segments}
    return sorted(W)


def side(g,D,W):
    """Ray lengths, all grid points, possible extras and extras on full prefix."""
    a = W.bit_length()
    lengths = {}
    for h in (1,)+D:
        step = g//h
        k = 0
        while W >> ((k+1)*step-1) & 1:
            k += 1
        lengths[h] = k
    points = {}
    extras = {}
    inside = {}
    for u in D:
        p = [j for j in range(1,a//(g//u)+1) if W>>(j*(g//u)-1)&1]
        points[u] = len(p)
        e = [j for j in p if gcd(j,u)>1]
        extras[u] = len(e)
        inside[u] = sum(j<=lengths[u] for j in e)
    return W.bit_count(),lengths,points,extras,inside


def refine(N,g,D,t,thresholds):
    b = t*len(boundary(g,D))
    I = 2+sum(map(phi,D))
    H = (1,)+D
    possible = {h:tuple(u for u in D if u>h and any(gcd(u,v)==h for v in D)) for h in H}
    @cache
    def bulk(P):
        return tuple(width(tuple(u//h for u in possible[h] if u in P)) for h in H)

    @cache
    def raw(P,R):
        return sum(r*w for r,w in zip(R,bulk(P)))

    W = exterior(g,D,N-g-1)
    spans = [w.bit_length() for w in W]
    sides = [side(g,D,w) for w in W]
    result = {}
    for i,(c,L,J,Z,F) in enumerate(sides):
        end = bisect_right(spans,N-g-1-spans[i])
        if end<=i:
            break
        for j in range(i,end):
            d,Q,Y,U,T = sides[j]
            V = I+c+d
            R = tuple(min(t,L[h])+min(t,Q[h]) for h in H)
            top = b+raw(D,R)
            Ks = [K for K in thresholds if V-K+t < top and K-t+1+(K-t+2)//3<=V]
            if not Ks:
                continue
            A = {u:u+1+L[u]+Q[u] for u in D}
            G = {u:u+1+J[u]+Y[u] for u in D}
            for K in Ks:
                B = K-t
                caps = {}
                for u in D:
                    E = Z[u]+U[u]
                    missing = max(0,B-A[u])
                    a = G[u]-B
                    p = min(raw((u,),R),E-missing,a-int(a>E-F[u]-T[u]))
                    while p>t and (p+((p-1)//t)*missing>a or p+((p-1)//t+1)*missing>E):
                        p -= 1
                    if p>0:
                        caps[u] = p
                best = b+B-V
                while caps:
                    P = tuple(caps)
                    cap = min(raw(P,R),sum(caps.values()))
                    if cap+b+B<=V:
                        break
                    victim = None
                    for u in P:
                        for C in chains(u):
                            rest = tuple(v for v in P if v not in C)
                            val = min(raw(rest,R),sum(caps[v] for v in rest))
                            val += min(G[u]-B,sum(caps.get(v,0) for v in C))
                            if val<cap:
                                cap,victim = val,u
                    best = max(best,cap+b+B-V)
                    if victim is None:
                        break
                    del caps[victim]
                if best>0:
                    result[K,W[i],W[j]] = best
    return result


def proof():
    N = 60
    todo = {}
    checks = 0
    for g in range(1,N):
        for D in ideals(orders(g)):
            checks += 1
            costs = coarse(N,g,D,1)
            if costs:
                print("coarse",g,D,min(costs),max(costs),max(costs.values()))
                assert max(costs.values())<=1
                if D==(2,3):
                    assert g in (6,12,18)
                    g0 = 6
                else:
                    assert g==12 and D in ((2,3,4),(2,3,4,6))
                    g0 = g
                todo.setdefault((g0,D),set()).update(costs)
    print("ideals",checks)
    expected = {
        (6,(2,3)):{(4,32,32):1,(5,32,32):1},
        (12,(2,3,4)):{},
        (12,(2,3,4,6)):{(6,2080,2088):1,(6,2088,2088):1},
    }
    assert set(todo)==set(expected)
    for (g,D),Ks in todo.items():
        actual = refine(N,g,D,1,Ks)
        assert actual == expected[g,D], (g,D,actual)
        print("refined",g,D,actual)
    print("PASS")


if __name__=="__main__":
    proof()
