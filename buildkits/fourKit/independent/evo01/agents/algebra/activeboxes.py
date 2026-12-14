from trio import *
sys.path.append('../../independent/next279/algebra')
from ribbon import Thin,launch,attempt
import glob
def boxes(pattern='ribbon/*.log'):
    for fn in sorted(glob.glob('../../independent/next279/tests/'+pattern)):
        for line in open(fn):
            if 'Geo(' not in line:continue
            p=line.index(') ')+1;i=line.index('Geo(');j=line.index(')',i)+1
            b=line.index('Thin(')
            yield eval(line[b:p]),eval(line[i:j])
if __name__=='__main__':
 for B,G in boxes():
    Q=(B.budget4()+G.minimum(B.N))//4
    X=Geometry(B,G,2)
    print(B.N,B.K,B.H,B.branch,int(B.pair),'target',Q,'geo',G.hi,G.hz,G.he,G.ha)
    print('result',(lambda v:(v[0]-Q,*v[1:]))(priced(B,G,dbg=True)),'old',(lambda v:(v[0]-Q,*v[1:]))(launch(B,G)))
    if B.lower() in QT:
        print((price63(B,G,dbg=True)-G.minimum(B.N))//4)
