"""Rooted clipped costs for measured crooked members of size at least six.

To add to a low80 worker, place this module alongside field.py and call
    import field6
    field6.install()
after the worker's imports. The existing raysweep bound remains available.
"""
from math import comb, isqrt
from functools import lru_cache

INF = 10**30


@lru_cache(150000)
def root(n, o, z, u, prior):
    """u lower-bounds the depth of the root on its own side. Zero at p."""
    top = min(n - 1 - prior, o + (z // u if u else 0))
    if top < 0:
        return INF
    # w = number of positions outside the union through this root.
    # Maximize (n-2-prior)w - C(w,2) - u*(w-o)_+ over 0 <= w <= top.
    cap = min(top, max(o, n - 1 - prior - u))
    pairs = cap * (n - 2 - prior) - comb(cap, 2) + z - u * max(0, cap - o)
    return (pairs + (n - 1) // 6) // 2


@lru_cache(100000)
def clipped(n, A, T, o, z, e):
    """Returns an upper bound on B_2. A,T lower-bound the two inclusive arms."""
    a = min(A, T)
    q = a - 1
    while q > 0 and q*q > e and (a-q)*(a*q-e) <= q*z:
        q -= 1
    if q <= 1 or q*q <= e:
        return INF
    # Strips can have widths r,s <= e//q, and overlap in r*s cells.
    bound = e // q
    if bound >= q-1:
        return INF
    v = z + max(0, z - 2*(a-q)*isqrt(z))
    pivot = root(n, o, z, 0, 0)
    answer = 0
    for r in range(bound+1):
        for s in range((e-r*q)//(q-r)+1):
            H = e - (r+s)*q + r*s
            price = pivot + H*o + H*v//(q-1-max(r, s))
            for i in range(1, r+1):
                price += root(n, o, z, A-i, i+min(s,i-1))
            for j in range(1, s+1):
                price += root(n, o, z, T-j, j+min(r,j))
            answer = max(answer, price)
    return answer


def install():
    import field
    original = field.raysweep

    def raysweep(X, t):
        raw = original(X, t)
        if t != 2 or X.B.lower() < 6 or X.B.N != X.B.M:
            return raw
        G = X.G
        return min(raw, clipped(X.B.N, X.A, X.T, G.hi, G.hz, G.he))

    field.raysweep = raysweep


if __name__ == '__main__':
    assert clipped(61, 27, 31, 4, 120, 104) == 1355
    assert clipped(61, 25, 32, 5, 135, 64) == 1205
    print('Rooted B2 bounds 1355, 1205')

