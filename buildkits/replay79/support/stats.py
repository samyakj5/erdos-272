from rooted import *
def ap(X):return len(X)<=2 or max(X)-min(X)==(len(X)-1)*gcd(*(x-min(X)for x in X))
@cache
def cliques(N):
    D,checked=exceptions(N)
    pats=list(D)
    weights=[D[x] for x in pats]
    graph=[sum(1<<j for j,y in enumerate(pats)if i!=j and ap(set(x)&set(y))) for i,x in enumerate(pats)]
    @cache
    def best(mask):
        if not mask:return 0
        p=mask&-mask
        i=p.bit_length()-1
        return max(best(mask-p),weights[i]+best(mask&graph[i]))
    def score(l,r):
        return best(sum(1<<i for i,X in enumerate(pats)if -l<=min(X) and max(X)<=r))
    for i in range(13):
        print(i,' '.join(str(score(i,j)) for j in range(13)))
    M=[sum(score(c//g,(N-c)//g)for g in range(1,N+1))for c in range(N+1)]
    print(M,max(M))
if __name__=='__main__':cliques(60)
