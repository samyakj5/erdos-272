from math import gcd
from itertools import accumulate

def coprime_prefix(n):
    P=[[0]*(n+1)]
    for i in range(1,n+1):
        P.append([0]+[m+t for m,t in zip(P[-1][1:],accumulate(int(gcd(i,j)==1) for j in range(1,n+1)))])
    return P

def local(maxr,scale=1,denom=1):
    R=maxr
    pfx=coprime_prefix(R)
    pos=[(pfx[i][i]-(i>0))//2 for i in range(R+1)]
    # ordinary rectangle primitive
    def rect(l,r): return pos[l]+pos[r]+pfx[l][r]
    def xx(l,r,p,q):
        return pfx[r][q]+pfx[l][p]-pfx[l][q]-pfx[r][p]
    def ap(l,r):
        return xx(l,r,l,r)//2
    out=[(-10**9,)]*(R+1)
    for p in range(1,R+1):
        M=[None]*p+[max((scale*((l+1)*(u-p+1)-(p==1))-denom*rect(l,u),l) for l in range(R+1)) for u in range(p,R+1)]
        run=(-10**9,0,0)
        for q in range(p,R+1):
            run=max(run,(M[q][0],q,M[q][1]))
            for alpha in range(1,p+1):
                a=p-alpha
                ca=ap(alpha-1,p-1)
                # no through has extra gain 0 over base cost. through gain M + ca
                through=(run[0]+denom*ca,run[1],run[2])
                for beta in range(q,R+1):
                    b=beta-q
                    nx=ca+ap(q,beta)+xx(alpha-1,p-1,q,beta)
                    through=max(through,(M[beta][0]+denom*nx,beta,M[beta][1]))
                    val=scale*(a+1)*(b+1)-denom*nx+max(0,through[0])
                    out[beta]=max(out[beta],(val,alpha,p,q,beta,through[1] if through[0]>0 else 0,through[2] if through[0]>0 else 0))
    return list(accumulate(out,max))

if __name__=='__main__':
    for i,y in enumerate(local(88)):
        if i<36 or i%5==0:print(i,y)
