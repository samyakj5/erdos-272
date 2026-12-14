import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from strong import *
Q[12]=78
from highpaired import high
from sparseh import sparse
if __name__=='__main__':
    verify_prices()
    for a,b,k in [(150,157,12),(158,198,13),(199,244,14)]:
        for n in range(a,b+1):
            assert second(n,k,Q[k]),(n,k)
        print(a,b,k,Q[k],'passed',flush=True)

