from functools import cache
from itertools import combinations
from math import comb
@cache
def coordinates(g):
 if g not in (6,12):return ()
 k=g//6
 S=[(-6,0,2,3,4,6,12),(-12,-6,0,2,3,4,6,9),(-12,-6,0,2,3,4,6,9,12)]
 for T in S[1:]:S.append(tuple(6-z for z in T))
 return tuple((tuple(k*z for z in T),int(len(T)==9)+1)for T in S)
def items(n,t,k):
 assert 2<=n<=49 and t==2 and k==5
 return tuple((1+(4*g<n))if g in (6,12)and 3*g<n else 0 for g in range(n))
@cache
def supports(n,x,y):
 if y<x:x,y=y,x
 return tuple((sum(1<<(x+z)for z in P),v)for P,v in coordinates(y-x) if 0<=x+min(P) and x+max(P)<n)
@cache
def add(n,x,y,excluded):
 return max((v for u,v in supports(n,x,y)if not u&excluded),default=0)
@cache
def levy(n,x,S,E):
 if not S:return 0
 return min(add(n,x,y,E)+levy(n,x,S[:i]+S[i+1:],E|1<<y)for i,y in enumerate(S))
@cache
def correction(n,w):
 assert 2<=n<=49 and 0<=w<n
 return max(levy(n,x,S,0)for x in range(n)for j in range(min(4,w)+1)for S in combinations([y for y in range(n)if supports(n,x,y)],j))
def star(n,w,e):
 assert n-e-w>=5
 return w*(n-3-e)-comb(w,2)+correction(n,w)
def duel(n,u,v,a):
 return max(sum(star(n,5,i)for i in range(j))+min(sum(star(n,z-j,j+i)for i in range(y-j))for y,z in ((u,v),(v,u)))for j in range(a,u))
def partial(n):
 return max(sum(star(n,5 if i<j else 5-j,i)for i in range(b))+sum(star(n,5-b,b+i)for i in range(5-b))for b in (2,3)for j in range(1,b))
if __name__=='__main__':
 for n in range(22,50):print(n,[correction(n,w)for w in range(1,6)],partial(n))
