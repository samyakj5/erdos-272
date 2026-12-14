from bridge import *
from slotgraph import edges,layout
oldslot=Geometry.near
@lru_cache(120000)
def slots_extra(n,k,A,o,z,w):
    L=k-1
    fee,W=layout(n,L)
    sep={d:n-w+separator(w,A,d)for d,j in W}
    E={i:min(active(v,o,z,n),S.eligible(n,S.m(n)-A,v))for i,v in W.items()}
    cap={i:min(sep[i[0]],E[i])for i in W}
    given=[]
    for a,b,c in edges(n,L):
        v=cap[a]+cap[b]-min(sep[b[0]],max(E[a],E[b]))-c
        if v>0:given.append((v,a,b))
    total=fee+sum(cap.values())
    used=set()
    for v,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=v
    return total
def stronger(X,s):
    val=oldslot(X,s)
    if s!=1 or X.B.lower()<6 or not X.level:return val
    B=X.B;G=X.G;M=B.M
    A=max(0,S.m(B.N)-G.D//4+3)
    return min(val,slots_extra(M,B.lower(),A,G.hi,G.hz,M-G.lo))
Geometry.near=stronger
if __name__=='__main__':
    args=[int(x)for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for line in open('searchdeep160.log'):
            p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
            v,t,form=bridge(B,G)
            q=(B.budget4()+G.minimum(B.N))//4
            print(B.N,B.K,B.H,B.branch,c-q,v-q,form,t,ONE(B.N,B.M,B.lower(),G),flush=True)
