from itertools import combinations
def ap(T):
    Q=sorted(T)
    return len(Q)>=1 and all(y-x==Q[1]-Q[0] for x,y in zip(Q,Q[1:]))
def tops(n,thr,cap=2000000):
    Rows=[S for s in combinations(range(n),4) if (S:=frozenset(s)) and sum(ap(t) for t in combinations(s,3))+2*ap(s)>=thr]
    N=len(Rows)
    Rows.sort(key=ap,reverse=True);w=[1+2*ap(S) for S in Rows]
    A=[sum(1<<j for j,T in enumerate(Rows) if (len(S&T) in (1,2) or len(S&T)==3 and ap(S&T))) for S in Rows]
    keys={frozenset(t):sum(1<<j for j,X in enumerate(Rows) if len(X.intersection(t))==1) for t in combinations(range(n),2)}
    best=0;calls=0;ans=[]
    def go(P,b,path):
        nonlocal best,calls,ans
        calls+=1
        if calls>cap: raise OverflowError
        if b>best:best=b;ans=path
        Q=P;arr=[];m=0
        while Q:
            R=Q;m+=w[(Q&-Q).bit_length()-1]
            while R:
                z=R&-R;i=z.bit_length()-1
                arr.append((m,i));R&=~A[i];R^=z;Q^=z
        while arr:
            k,i=arr.pop()
            if b+k<=best:return
            P^=1<<i
            C=P&A[i]
            for j in path:
                D=Rows[i]&Rows[j]
                if len(D)==2:
                    if any(len(D&Rows[l])==1 for l in path):break
                    C&=~keys[D]
            else: go(C,b+w[i],path+[i])
    try:go((1<<N)-1,0,[])
    except OverflowError:return N,'limit',best,calls
    print([sorted(Rows[i]) for i in ans]);return N,'passed',best,calls
if __name__=='__main__':
    for n in (22,23,24):
        for t in [2]:print(n,t,tops(n,t),flush=True)

