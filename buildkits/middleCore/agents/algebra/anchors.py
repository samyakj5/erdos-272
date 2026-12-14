from second import *
import second
def maxm(u,coefs,caps):
    # caps[i] upper bound ∑_{j=1}^i N_j, coefs[i]≥0
    h=10**40
    m=[0]*len(coefs)
    for i in reversed(range(1,len(coefs))):
        h=min(h,coefs[i]);m[i]=h
    best=10**40
    v=0
    for i in range(1,len(coefs)):
        v+=(m[i]-m[i-1])*caps[i-1]
        if m[i]>0:best=min(best,(u+v)//m[i])
    return best

def anchored(n,k,s,d,e,b,caps,dbg=0):
    if s==1 or k<4*s+2:return caps[s]
    a=k-2*s-1;g=n//a
    v=b//a;w=min(b,e//d+2)
    worst=0
    for r in range(1,min(g,s+2)+1):
        cap = min(caps[s], maxm(e*r,list(range(s+1)),caps))
        if cap<=worst:continue
        worst0=0
        for h in range(1,min(r,d)+1):
            if h*v<r:continue
            cur=cap
            for j in (1,2):
                if r<=j:break
                nr=max(r-h-j+1,0)
                base=nr*e*(3-j)
                for ell in range(1+(r>=s+j+1)):
                    U=base+s*r*((r-h)*(s+1)+r*s+(-1 if ell else h*w))
                    coeff=[i*(r-j-ell*i) for i in range(s+1)]
                    cur=min(cur,maxm(U,coeff,caps))
            if dbg:print('RH',r,h,cur)
            worst0=max(cur,worst0)
        worst=max(worst,worst0)
    if g>=s+3:
        for r in (s+3,g):
            cap=((r-2)*e+s*r*((r-1)*(s+1)+r*s-1))//(r-3)
            if dbg:print('R',r,cap)
            worst=max(worst,cap)
    return min(caps[s],worst)

@lru_cache(500000)
def acap(n,k,s,d,e):
    b=(n-1)//d+1
    caps=[0]+[nearone(n,k,f,b,d,e) for f in range(1,s+1)]
    for f in range(2,s+1):
        caps[f]=anchored(n,k,f,d,e,b,caps)
    return caps[s]
def anear(n,k,s,delta,o=None):
    if s==0:return 0
    I=(n-1)//(k-s-1)
    tot=0
    for d in range(1,I+1):
        if o is None:e=ecap(n,n,s,k,d,ceil(4*delta*n*n))
        else:e=floor(ferrers(n,k-2*s-1,d,delta,o*n))
        tot+=acap(n,k,s,d,e)
    return tot
second.improvedNear=anear

if __name__=='__main__':
 n=650;k=17;delta=.075;of=.5;o=of*(1-sqrt(1-4*delta))
 print(scores(n,k,delta,of,h=k,mode=1,dbg=1))
 for d in [1,2,3,4,5,6,7,8,9,10,12,15,18,21,25,30,35,40,42,45,48,50]:
    b=(n-1)//d+1
    vals=[]
    for s in [1,2,3,4]:
        a=k-2*s-1
        if b<k-s:continue
        v=b//a
        e=floor(ferrers(n,a,d,delta,o*n))
        vals.append((e,nearone(n,k,s,b,d,e),acap(n,k,s,d,e)))
    print(d,vals)
