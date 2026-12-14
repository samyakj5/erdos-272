"""Direct k=5, h=5..11. See lowfive.py."""
from joint290 import *
if __name__=='__main__':
    assert __debug__
    total=0
    for N in range(210,244,2):
        nr=0
        for h in range(5,12):
            for br in (1,2):
                B=Joint(N,N+1,5,5,h,h,False,br)
                s,e=verifier.prove(B,maxboxes=1000)
                assert e is None,(B,e)
                nr+=s['boxes']
        print(N,N+1,nr,flush=True)
        total+=nr
    print('k=5, n=210..243, h=5..11 passed',total)
