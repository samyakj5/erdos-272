"""Independent translation check of the anchored price p_4 for n<=59,69.

Input may be fresh stdout of fixed_pair59.py and fixed_pair69.py or
the one-line PATTERNS records copied from those computations.
This checks the table reductions; enumeration is a separate step.
"""
from pathlib import Path
import sys,json
def price(g,a,b,nmax):
    a,b=sorted((a,b))
    P={6:((a>=3 and b>=6)or b>=12)+(a>=3 and b>=12)+(a>=12),
       10:int(a>=20),12:((a>=6 and b>=12) or b>=24)+(a>=6 and b>=24),
       18:int((a>=9 and b>=18) or b>=36)}.get(g,0)
    if nmax==69:
        P+=int({12:a>=24,15:a>=15 and b>=30,18:a>=9 and b>=36,
             24:a>=12 and b>=24,30:b>=30}.get(g,False))
    return P
def verify(path,nmax):
    l=[x for x in Path(path).read_text().splitlines()if x.startswith("PATTERNS ")]
    assert len(l)==1
    data=json.loads(l[0].split(" ",1)[1])["4"]
    c=r=0;bad={}
    for gap,L in sorted(data.items()):
        g=int(gap)
        for S,w in L:
            assert S==sorted(set(S))and 0 in S and g in S and 0<w<20
            assert max(S)-min(S)<nmax
            c+=1
            for n in range(max(S)-min(S)+1,nmax+1):
                for x in range(-min(S),n-max(S)):
                    assert price(g,x,n-1-x-g,nmax)>=w,(S,w,n,x)
                    r+=1
    assert c=={59:30,69:42}[nmax]
    print("PASS",nmax,c,"retained pairs,",r,"translations")
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    assert len(sys.argv)==3
    for path,nmax in zip(sys.argv[1:],(59,69)):verify(path,nmax)

