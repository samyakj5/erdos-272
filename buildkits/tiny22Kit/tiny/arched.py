"""Verify the minimum-five weighted clique certificate."""
from functools import lru_cache
from pathlib import Path
import ctypes,sys,platform,os
I=ctypes.c_int
U=ctypes.c_uint64
IP=ctypes.POINTER(I)
call=ctypes.CFUNCTYPE(I,*([I]*3+[IP]))
lib=ctypes.CDLL(str(Path(__file__).parent/'libarched.so'))
native=call(('scaffold',lib))



from time import monotonic
if __name__=='__main__':

    ns=list(map(int,sys.argv[1:])) or list(range(21,25))
    if not all(18<=n<=24 for n in ns): raise ValueError(ns)
    start=monotonic()
    for n in ns:
        thr=1 if n<24 else 2
        cap=5000000
        for p in range((n-1)//2,-1,-1):
            out=(I*259)();out[0]=thr
            ok=native(n,p,cap,out)
            print('PASS' if ok==1 else 'FAIL',n,p,ok,[x for x in out if x],round(monotonic()-start,3),flush=True)
            if ok!=1: raise AssertionError((n,p,ok))
    print('Verified',ns)
