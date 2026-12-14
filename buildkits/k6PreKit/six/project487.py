"""Uniform caps for the measured crooked sum plus twice the short reserve.
Use parts(n,X) in place of Cumin.parts and remove mode 65 from combinations
only when using split482.md with Ocimum, 35 <= n <= 53.
"""
from functools import cache
@cache
def gamma(n,x,y):
    if x>y:return gamma(n,y,x)
    assert 0<=x<y<n<=53
    a,b=sorted((x,n-1-y))
    if y-x==6:return int((a>=3 and b>=6) or b>=12)+int(a>=3 and b>=12)+int(a>=12)
    if y-x==10:return int(a>=20)
    if y-x==12:return int((a>=6 and b>=12) or b>=24)+int(a>=6 and b>=24)
    if y-x==18:return int(a>=9 and b>=18)
    return 0
@cache
def bip(n):
    A={(0,0,0,0,0):0}
    for i in range(6):
        for x in range(i,n,6):
            B={}
            for (a,b,u,v,w),h in A.items():
                for t in range(3):
                    aa,bb=a+(t==1),b+(t==2)
                    if aa>6 or bb>6:continue
                    key=aa,bb,t,u,v
                    c=h+sum(gamma(n,x-6*d,x) for d,l in enumerate((u,v,w),1)if x>=6*d and l+t==3)
                    B[key]=max(B.get(key,0),c)
            A=B
    return {(a,b):min(a,b,max(0,n-50))+max(x for (i,j,*_),x in A.items()if i<=a and j<=b)for a in range(1,7)for b in range(1,7)}
def cost(a,b):
    star=(0,0,0,2,3,6,8)
    if a==1 or b==1:return star[max(a,b)]
    return min(a*b*(a+b-2)//3,(a*b*(a+b-2)+a*star[b]+b*star[a])//4)
def projection(n,a,b,e):
    return a*b*(n-e-a-b-2)+cost(a,b)+bip(n)[a,b]
@cache
def caps(n):
    assert __debug__ and 35<=n<=53
    @cache
    def star(e,w):
        # Avoider or tail of size at most w after previous exclusions.
        return min(w*(n-4-e)-w*(w-1)//2+7,
                   max(projection(n,1,h,e)for h in range(1,w+1)))
    def charge(j):
        return sum(star(i,6)for i in range(j))
    @cache
    def tail(a,b,e):
        return min(sum(star(e+i,b)for i in range(a)),
                   sum(star(e+i,a)for i in range(b)),
                   max(projection(n,u,v,e)for u in range(1,a+1)for v in range(1,b+1)))
    def duel(u,v,start,end):
        return max(charge(j)+tail(u-j,v-j,j)for j in range(start,end+1))
    def part(k,r):
        return max(charge(j)+tail(r-j,6-j,j)+tail(k-r,k-r,r)for j in range(1,r))
    u46=duel(4,6,1,2)
    u45=max(duel(4,4,2,3),duel(4,5,2,3))
    u56=duel(5,6,1,3)
    u55=duel(5,5,2,3)
    u54=duel(5,5,4,4)
    u5p=part(5,4)
    four=6*(n-2)-15+5-star(0,6)
    five=6*(n-3)-15+(2 if n<=36 else 3 if n<=48 else 4 if n==49 else 7)-star(0,6)
    return {41:u46+2,42:u45+min(2*n+6,four+n+19),43:u46+min(2*n-6,five+n),
            51:u56+2,52:u55+min(2*n-4,five+n+8),53:u54+12,54:u5p+min(2*n-8,five+n-2),
            62:part(6,2),63:part(6,3),64:part(6,4),65:part(6,5)}
def parts(n,X):
    four=6*(n-2)-10-X[1]
    five=6*(n-3)-15+(2 if n<=36 else 3 if n<=48 else 4 if n==49 else 7)-X[1]
    old={41:X[2]+2,42:X[3]+min(2*(n+3),four+n+19),43:X[2]+min(2*(n-3),five+n),
         51:X[4]+2,52:X[5]+min(2*(n-2),five+n+8),53:X[6]+12,54:X[7]+min(2*(n-4),five+n-2),
         62:X[8],63:X[9],64:X[10],65:X[11]}
    C=caps(n)
    return {k:min(u,C[k])for k,u in old.items()}
if __name__=='__main__':
    for n in range(35,54):print(n,caps(n),flush=True)
