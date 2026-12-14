import prism
from prism import *
def sweep(a,b,j,limit=110000):
    k=9;h=10;assert 120<=a<=b<=149 and 1<=j<=3
    B=march.Slender(a,b,k,k,h,h,False,min(2,j),j==3)
    stats,f=verifier.prove(B,maxboxes=limit)
    num=stats['boxes']
    if f is None:print('PASS',a,b,k,h,h,j,num,dict(stats),flush=True)
    else:print('FAIL',B,num,f,flush=True)
    print('Sweep',a,b,k,h,(b-a+1)*int(not f),b-a+1,int(bool(f)),num,flush=True)
if __name__=='__main__':sweep(*[int(x) for x in sys.argv if x.isdigit()])
