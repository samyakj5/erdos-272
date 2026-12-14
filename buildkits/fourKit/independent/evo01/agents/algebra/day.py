from tactics import *
from sixty import sixty,price63
def cases2(fn='c160'):
    for line in open('../../independent/next279/tests/'+fn+'.log'):
        if 'Geo(' not in line:continue
        p=line.index(') ')+1;B=eval(line[:p]);i=line.index('Geo(');j=line.index(')',i)+1;G=eval(line[i:j])
        yield B,G
if __name__=='__main__':
 import sys
 sys.path.append('../../independent/next279/algebra')
 from cellfight import match
 for fn in ['c160','c184']:
  for B,G in cases2(fn):
    target=(B.budget4()+G.minimum(B.N))//4
    L=B.lower();X=Geometry(B,G,2)
    v=match(B,G)
    terms=[]
    if B.branch==1:
        for t in [2,3]:
            W=sum(X.near(i)for i in range(1,t))
            terms.append(((adjcost(B,t)+W)//t-target,(B.cost(t)+W)//t-gain(B)+B.K-target))
    d=min((score(B,G,t,u)[0]-target,t,u) for t in range(4,8) for u in [2,3,4])
    print(B.N,B.K,B.H,B.branch,int(B.pair),'o',G.hi,G.hz,G.he,'need',target,v[0]-target,v[2],'W',X.near(1),X.near(2),'adj-high',terms,'new',d,flush=True)
