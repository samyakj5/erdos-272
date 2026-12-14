"""Certified subdivision for the lower bands in the proof of Erdos 272."""
import sys

def check(method,N,M,lo,hi,hmax=15,limit=650000):
    if not __debug__:raise RuntimeError("Use Python with assertions enabled")
    assert 210<=N<=M<=279 and 5<=lo<=hi<=14 and hmax==15
    if method=='prior':
        import clusters as p
    elif method=='narrow':
        import narrow as p
    else:
        raise ValueError(method)
    cnt,failed=p.trial(N,M,lo,hi,hmax,limit)
    assert not failed,failed
    print("Checked",method,N,M,lo,hi,hmax,cnt,flush=True)
    return cnt

if __name__=='__main__':
    args=[a for a in sys.argv[1:] if a!='--side']
    check(args[0],*map(int,args[1:]))
