from math import *
from functools import lru_cache
from itertools import accumulate
from small_center import *
from joint5 import q
from joint import ferrers
from event2 import profile

@lru_cache(None)
def regloss(n,k):
    if k<=3:return (0,0)
    s=0;L=[0]*n
    # except ordinary intervals
    for d in range(2,(n-1)//2+1):
        v=(n-1)//d+1
        allr=(v+1)**2//4-3
        long=0 if k>v else ((v+1)**2//4-comb(k,2)) if 2*k<=v+2 else comb(v-k+2,2)
        s+=allr-long
        for u in range(1,min(k-1,v)):
            # number j in [3,k-1], j>u each contributes j-u until 2j>v+1+u
            J=min(k-1,v)
            cut=min((v+1+u)//2,J)
            pairs=comb(cut-u+1,2)-int(u==1)+comb(v-cut+1,2)-comb(v-J+1,2)
            L[u*d]+=min(pairs,allr-long)
    return (s,max(L))

@lru_cache(None)
def Metr(n):return Metrics(n)

def nearone(M, k, s, b, d, e):
    a = k - 2 * s - 1
    L = k - s
    g = M // a
    v = b // a
    if not e:return 0
    w = min(b, e // d + 2)
    D = min(e * v, e * b // (k - 3), 2 * e + (w + s) * v)
    if b <= 2 * L - s - 2:
        D = min(D, e)
    h = (w + s) * v
    direct = min(4 * e, e * b // (k - 3)) + 2 * (w + s) * g
    best = min(d * D, e * g, direct)
    T = max((2 * s + 1) * h, D + (2 * s - 1) * w * v) + s * (g - 1)
    best = min(best, T)
    B = 4 * e + 1 + s * (g - 1)
    C = B + 4 * e
    best = min(best, (C + isqrt(C * C + (s - 1) * B * B)) // 2)
    B = 2 * e + 3 * s * g + 1 - s
    C = B + (3 if k >= 4 * s + 2 else 4) * e + 2 * s * g
    best = min(best, (C + isqrt(C * C + (s - 1) * B * B)) // 2)
    if s == 1 and L >= 9:
        best = min(best, 2 * e + 9 * (2 + 2 * (b - 1) // (L - 3)) + 13 + max(0, g - 4))
    return best

def improvedNear(n,k,s,delta,o=None):
    if s==0:return 0
    I=(n-1)//(k-s-1)
    tot=0
    for d in range(1,I+1):
        if o is None:e=ecap(n,n,s,k,d,ceil(4*delta*n*n))
        else:e=floor(ferrers(n,k-2*s-1,d,delta,o*n))
        tot+=nearone(n,k,s,(n-1)//d+1,d,e)
    return tot

def scores(n,k,delta,of=None,h=None,mode=0,dbg=0):
    # mode=1 for updated event profile
    if h is None:h=floor(.08*n)
    C=Metr(n)
    y0=regloss(n,k)
    loss=y0[0]-y0[1]
    budget2=R[n]*.25 + loss + delta*n*n - (1 if k>=3 else max(3,h))
    if k>=3:budget2-=n-2
    fallback=(k-1)**2+h if k<h else k**2
    raw=[(fallback*(n-2),1,'RAW')]
    if k>=4:
        o=None if of==None else of*(1-sqrt(max(0,1-4*delta)))
        w=u=0
        cauch=.5*sqrt(n**5)*(min(1,sqrt(2*delta+24*delta**2)) if o==None else q(n,delta,o))
        for t in range(1,min((k-2)//3+2,10)):
            m=improvedNear(n,k,t-1,delta,o)
            w+=m; u+=(k-2*t)*m
            if k<h:cost=(k-1)*C.costs(t,k-1)+C.costs(t,h)
            else:cost=k*C.costs(t,k)
            pair=(cost+w)/t
            raw.append((pair,t,'PAIR'))
            if pair>2*n*n and t>2:break
            exc=t*C.event(k) if not mode&1 else sqrt(n)*profile(n,k,t)[1]
            cauchy=(cauch+exc+u)/(t*(k-1-t))
            raw.append((cauchy,t,'FAR'))
            if dbg:print(t,*[round(x/n**2,5) for x in [m,pair,cauchy,cauch/(t*(k-1-t)),exc/(t*(k-1-t)),u/(t*(k-1-t))]])
            if m>min(raw)[0] and t>=6:break
    m,t,method=min(raw)
    return (round((m-budget2)/n**2,6),k,t,method,delta,of,round(m/n**2,5),round(loss/n**2,5))

def probe(n,mode=0,lo=.32,hi=1.3,ofs=(None,),deltas=[.01,.025,.04,.055,.07,.085,.10,.12,.14,.17,.20,.25]):
    ans=max(scores(n,k,d,of,mode=mode) for k in range(max(2,floor(lo*sqrt(n))),min(floor(.08*n),ceil(hi*sqrt(n)))+1) for d in deltas for of in ofs)
    print(n,ans,flush=True)
    return ans

if __name__=='__main__':
 import sys
 for n in map(int,sys.argv[1:]):probe(n)
