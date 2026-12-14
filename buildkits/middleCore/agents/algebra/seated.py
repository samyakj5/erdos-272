from gate import *
def middle(M,N,L,d,b,o,z,A,W,W2,s,e,e2,root,side):
    if side<d or (side-1)*(side-d+1)<=z:return e,e2
    U=min((L-2)*d+1,max((L-3)*d+2,N+1-(L-1)*d))
    U2=(2*L-5)*d+2
    m=(b-1 if root else S.bnd(M,d//2)-2) if d%2==0 else 0
    m2=(2 if root else 3)if d%2==0 else 0
    x=min(e,m+min(active(U,o,z,M),S.eligible(M,S.m(M)-A,U)))
    y=min(x,e2,m2+min(active(U2,o,z,M),S.eligible(M,S.m(M)-A,U2)))
    if b<2*L-1:y=min(y,m2)
    return x,y

@lru_cache(100000)
def rootplus(M,N,L,H,A,o,z,w,side):
    terms=[0]
    for d in range(1,(M-1)//(L-1)+1):
        b=S.bnd(M,d)
        W=min((L-3)*d+1,max((L-4)*d+2,N+1-(L-1)*d))
        if L<4:W=1
        W2=d*(2*L-6)+2
        s=M-w+separator(w,A,d)
        e=min(s,active(W,o,z,M),S.eligible(M,S.m(M)-A,W))
        e2=min(e,active(W2,o,z,M),S.eligible(M,S.m(M)-A,W2)) if b>=2*L-2 else 0
        x,y=middle(M,N,L,d,b,o,z,A,W,W2,s,e,e2,True,side)
        if b<2*L-1:y=min(y,2 if d%2==0 else 0)
        terms.append(x+y+(2 if L==3 and d%2==0 else 0))
    return divisorprice(M,terms,H)
def seat(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=pinch(B,G,limit,level,refined,dbg,early)
    if B.H<=B.K or (early is not None and old[0]<=early):return old
    A=max(0,S.m(B.N)-G.D//4+3)
    Y=Geometry(Improved(B.N,B.M,B.K,B.U,B.H,B.V,True),G,level)
    uc=rootplus(B.M,B.N,B.lower()-1,B.V,A,G.hi,G.hz,B.M-G.lo,min(Y.A,Y.T))
    R=min(star(B.M,1,B.V),(star(B.M,2,B.V)+uc)//2)
    w=0
    for s in range(1,min((B.H-2)//3+1,limit)+1):
        if s>1:w+=Y.near(s-1)
        old=min(old,(R+(avoided(B,s)+w)//s,s,'seat'))
    return old
verifier.estimate=seat
if __name__=='__main__':
    for line in open('gtrial.log'):
        if '(Geo(' not in line:continue
        p=line.index(') ')+1;B=eval(line[:p]);i=line.index('Geo(');j=line.index(')',i)+1;G=eval(line[i:j])
        for h in range(B.H,B.V+1):
            b=replace(B,H=h,V=h);q=(B.budget4()+G.minimum(B.N))//4
            v,t,form=seat(b,G)
            print(B.N,B.K,h,B.branch,v-q,form,t,flush=True)
