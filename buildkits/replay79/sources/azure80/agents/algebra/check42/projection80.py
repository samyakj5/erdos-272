"""Project a one-label row on a dense parity grid. Keep the incompatibility cells."""
from functools import cache
from math import comb

def triangle(n):return n*(n-1)//2 if n>0 else 0
def cells(q,L,x,y):
    # [0..x-1] starts, [q-y..q-1] ends, lengths at least L.
    a=q-L+2
    return triangle(a)-triangle(a-x)-triangle(a-y)+triangle(a-x-y)

@cache
def basic(g,L):return sum(max(0,min(i,g+1-i)) for i in range(L,g+1))
def obstacle(start,M,a,z):
    # Under consideration the projected label and the M core terms are distinct.
    pts=sorted([start+j*a for j in range(M)]+[z])
    return tuple((i,k)for i,j,k in zip(pts,pts[1:],pts[2:])if i+k!=2*j)
def area(q,L,p,eq):
    prev=0;cost=0
    for first,last in eq:
        x=min(first,p)+1;y=q-max(last,p)
        if x>prev:
            cost+=cells(q,L,x,y)-cells(q,L,prev,y)
            prev=x
    return cost

@cache
def form(q,L,M,d):
    # For each pivot p, the minimum loss needed for each label.
    # A label repeated within a core residue must have two separated starts.
    a=d if d%2 else d//2
    m=M//2 if d%2 else M
    sep=m-1 if d%2 else m-2
    assert m>=2 and sep>0
    per=[]
    P=q-(m-1)*a
    full=basic(q,L)
    data=[]
    for z in range(q):
        obstacles=[]
        for s in range(P):
            if (s-z)%a==0 and (d%2 or s-a<=z<=s+m*a):continue
            F=obstacle(s,m,a,z)
            if F:obstacles.append((s,F))
        pairs=[(x,y)for x,(s,f)in enumerate(obstacles)for y,(t,g)in enumerate(obstacles) if t-s>=sep*a and (t-s)%a==0]
        data.append((tuple(f for s,f in obstacles),tuple(pairs)))
    for p in range((q+1)//2):
        paid=full-cells(q,L,p+1,q-p)
        best=[];twice=[]
        for obs,choices in data:
            costs=[area(q,L,p,e)for e in obs]
            best.append(paid+min(costs,default=full))
            twin=min((max(costs[x],costs[y])for x,y in choices),default=full)
            twice.append(paid+twin)
        per.append((tuple(sorted(best)),tuple(sorted(twice))))
    return tuple(per)
@cache
def projected(n,L,m,M,d,j):
    from bisect import bisect_right
    g=(n+1)//2
    if m>=basic(g,L):return g,0,0
    if d==1:return g,0,0
    grid=common=0
    for q in set((g,n//2)):
        loss=m-basic(g,L)+basic(q,L)
        if loss<0:continue
        table=form(q,L,M,d)
        grid=max(grid,max(bisect_right(t[j-1],loss)for t in table))
    if d%2==0:
        # On the other parity the label alone must hit every grid interval.
        common=1
        while common<g and sum(min(i,g-i+1)-max(0,min(i-common,g-i+1))for i in range(L,g+1))<=m:common+=1
    return grid,common,(n+2*d-1)//(2*d)if d%2 else 0
