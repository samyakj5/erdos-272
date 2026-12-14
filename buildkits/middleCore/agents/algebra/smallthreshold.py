from math import floor, comb, log, pi, sqrt, ceil
def T(n):
    return n*(3*log(n)+2+.5*log(n)**2)
def near_d(n,k,s,b):
    # s=max fringe, a shortened length, L min
    a=k-2*s-1; L=k-s
    if b<L:return 0
    h=b//a;g=n//a
    M=(b+s)*h
    D=min(n*b/(k-3),2*(n-L)+(b+2*s)*h, floor(b/a)*n)
    if b<=2*L-s-2:D=min(D,n-L)
    tail=max((2*s+1)*M,D+(2*s-1)*M)+s*(g-1)
    direct=min(4*n-1,n*b/(k-3))+2*(b+s)*g
    cover=(4+2*s)*n+2*(b+s)*g
    # cut scale 2 or 4
    best=direct
    for r in [2,4]:
        t=k
        band=0
        while t<=b+s and band<best:
            band+=min(n*b/(t-3),4*n-1)+2*min(r*t-1,b+s)*(n//(t-2*s-1))
            t*=r
        best=min(best,band)
    return min(tail,best,cover)
def near(n,k,s):
    if s==0:return 0
    if k<3*s+2:return 10**40
    total=0
    d=1
    while d<=(n-1)//(k-s-1):
        b=(n-1)//d+1
        lo=d;d=(n-1)//(b-1)+1
        total+=near_d(n,k,s,b)*(d-lo)
    return total
def heavy(n,k,s):
    t=s+1
    if k<t+2:return 10**40
    return k/(k-1-t)*(comb(n-1,2)/t+T(n))+near(n,k,s)
def opt(n,k):
    return min((heavy(n,k,s),s) for s in range(0,(k-2)//3+1) if k>2+s)
def ap(n):
    return .412*n*n+n*(1+log(n))
def crude(n,h):
    return h*(h+1)*n
def score(n,k):
    L,s=opt(n,k)
    return (n, k,s, round(L/n**2,4),round((L+ap(n)+n*k)/n**2,4),round((crude(n,k)+ap(n))/n**2,4),round(near(n,k,s)*k/n**2,2),round(heavy(n,k,s)*k/n**2,2))
if __name__=='__main__':
    import sys
    for n in map(int,sys.argv[1:]):
        k=int(sqrt(.085*n))
        print(score(n,k))
def triplebound(n,k):
    return k*k*((n-2)+7*sqrt(n))
def optimum(n,k):
    q=(k-2)//3
    def score(s):
        t=s+1; nn=near(n,k,s)
        U= k/(k-1-t)*(comb(n-1,2)/t+T(n)) + nn
        W=k*k*(n-2)/t + (1-1/t)*(nn+k*k*7*sqrt(n))
        return min(U,W),s
    best=min(score(s) for s in sorted(set(range(0,min(7,q+1)))|{round(q*i/12) for i in range(1,13)}))
    return best
def envelope(n,upper=.05,step=2):
    m=0
    for k in range(max(3,int(sqrt(.05*n))),int(sqrt(.75*n)),step):
        h,s=optimum(n,k)
        if h+n*k>m:m=h+n*k;pos=k;s0=s
    return round((m+ap(n))/n**2,4),pos,s0
