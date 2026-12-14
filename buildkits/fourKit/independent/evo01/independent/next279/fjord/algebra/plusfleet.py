from fleet import *
from economy import *
def bulk(B,G,raw=False):
    d=v=economy(B,G)
    q=(B.budget4()+G.minimum(B.N))//4
    f=fleet(B,G) if v[0]>q or raw else (0,)
    return v[0]-q,v[2],f
if __name__=='__main__':
 for B,G,v in read('../checks/hunt1.log'):
    if B.N not in [160,195] or v[0]<0:continue
    print(B.N,B.K,B.H,B.branch,v[0],*bulk(B,G),flush=True)
