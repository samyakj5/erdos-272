from turn import *
from field import raysweep
import re
def loadcase(name):
    for l in open(name):
        if not l.startswith('FAIL '):continue
        for s in re.finditer(r'K=(\d+).*?H=(\d+).*?branch=(\d+), pair=(True|False).*?Geo\(D=(\d+), lo=(\d+).*?lz=(\d+).*?le=(\d+).*?la=(\d+)',l):
            n=int(l.split('N=')[1].split(',')[0])
            k,h,b,p,D,o,z,e,a=map(int,[m.replace('False','0').replace('True','1')for m in s.groups()])
            yield Thin(n,n,k,k,h,h,False,b,bool(p)),Geo(D,o,o,z,z,e,e,a,a)
def info(B,G):
    N=B.N;k=B.K;V=B.V;L=B.lower()
    goal=(B.budget4()+G.minimum(N))//4;X=Geometry(B,G)
    p=trio.priced(B,G);y=launch(B,G)
    print(N,k,V,B.branch+int(B.pair),'ozea',G.hi,G.hz,G.he,G.ha,'A T mid',X.A,X.T,X.mid,'goal',goal,'best',min(p,y),'excess',min(p,y)[0]-goal,'gain',gain(B),'bank',attempt(B,G,goal,y,True))
    if '--show' in sys.argv:trio.priced(B,G,dbg=True)
    if '--short' in sys.argv:return
    m=min(X.A,X.T);E=inner_data(m,G.hi,G.hz,G.he,X.mid)
    print('E',len(E),E[:1],E[-1:])
    pay=0
    for t in range(1,(L-2)//3+2):
        pay+=X.near(t-1)
        print(' ',t,'allow',t*(goal+1)-pay-1,'pay',pay,'C',star(N,t,k),'Csum',B.cost(t),'field',str(raysweep(X,t))[:6],'gap',str(gapbound(N,L,t,m,G.hi,G.hz,G.he))[:43])
if __name__=='__main__':
    import glob
    for f in sys.argv[1:]:
        if f.startswith('--'):continue
        for fn in glob.glob(f):
            for B,G in loadcase(fn):info(B,G)
