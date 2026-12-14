from facet_check import *
K=[H for H in sorted(A) if H.bit_count()==7]
D=[labels(H) for H in K]
S={}
for i,H in enumerate(K):
    sub=(1<<n)-1-H
    for j,P in enumerate(D[i]):
        cand=[a for a in A if a&H==P]
        y=sub
        while y:
            Y=P|y
            y=(y-1)&sub
            if Y in A or diag[Y]>=1000 or Y in gap:continue
            g=comb(Y.bit_count()-1,2)-diag[Y]
            assert g>=1
            t=Y
            for a in cand:
                if a&Y==a:t&=~a
            V=S.setdefault(Y, [0,0,{}])
            V[0]|=1<<i; V[2][i]=(j,t,g)
for Y,V in S.items():V[1]=sum(1<<i for i,H in enumerate(K) if Y&H==0 or Y&H in A)
print(len(K),len(S))
def simple_bound(I):
    B=[{} for _ in I]
    E=[0.]*len(I)
    Q=sum(1<<j for j in I)
    for Y,(J,L,M) in S.items():
        if Q&J==0 or Q&L!=Q:continue
        k=(Q&J).bit_count()
        for p,i in enumerate(I):
            if i in M:
                j,t,g=M[i]
                if not t:E[p]+=k/g
                else:
                    w=k/(g*t.bit_count())
                    for b in bits(t):
                        if b not in B[p]:B[p][b]=[0.]*4
                        if w>B[p][b][j]:B[p][b][j]=w
    for p,i in enumerate(I):
        H=K[i]
        for b,z in B[p].items():
            if step(H)==1:
                v=max(z)
                if abs(lo(H)+3-lo(b))==9:v=max(v,z[2]+z[3])
            else:
                v=max(z)
                d=lo(b)-lo(H)
                if d in (3,5,7,9):v=max(v,z[0]+z[1])
                if d in (-3,3):v=max(v,z[0]+z[3])
                if d in (9,15):v=max(v,z[1]+z[3])
                if d in (3,9):v=max(v,z[0]+z[1]+z[3])
            E[p]+=v
    return E
if __name__=='__main__':
    for i,H in enumerate(K):
        if H>reverse(H):continue
        L=[]
        for j,V in enumerate(K):
            if j==i or (H&V).bit_count()==6:continue
            a,b=simple_bound([i,j])
            if max(a,b)>=12:L.append((str(lo(V))+'d'+str(step(V)),round(a,1),round(b,1)))
        print('H',lo(H),step(H),len(L),L)
