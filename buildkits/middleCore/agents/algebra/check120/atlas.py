"""Additional small-fringe bounds. --boost loads the tested C++ equivalent."""
from nested import *
from crevice import crevice
if '--boost' in sys.argv:
    import ctypes
    from pathlib import Path
    if sys.platform=='darwin':
        from accel_sharp import lib,P,ref
        fp=bytes(Path(__file__).with_suffix('.bc'))
        buf=P();mod=P();err=ctypes.c_char_p();engine=P()
        if lib.LLVMCreateMemoryBufferWithContentsOfFile(fp,ref(buf),ref(err)):raise RuntimeError(err.value)
        if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('Bitcode')
        if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError(err.value)
        addr=lib.LLVMGetFunctionAddress(engine,b'revised')
        if not addr:raise RuntimeError('revised')
    else:
        so=ctypes.CDLL(str(Path(__file__).parent/'libatlas.so'))
        addr=('revised',so)
    fn=ctypes.CFUNCTYPE(ctypes.c_int,*([ctypes.c_int]*15))(addr)
    cheap=lru_cache(140000)(fn)
    def installed(X,s):
        if s!=2 or not X.level or X.B.lower()<8:return standard(X,s)
        return cheap(*reactor.parms(X,s))
    Geometry.near=installed
else:
    Geometry.near=replace_near
def finish(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    est=early
    if est is not None:
        est=max(est,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//6))//4)
    if level and G.hi<=11:
        v=crevice(B,G,level,dbg)
        if est is not None and v[0]<=est:return v
    return ribbon.evaluate(B,G,limit,level,refined,dbg,early)
verifier.estimate=finish
def audit(n):
    import random
    rng=random.Random(330404)
    it=0
    for i in range(n):
        m=rng.randint(120,149)
        n0=max(120,m-rng.randint(0,10))
        k=rng.randint(8,13);h=rng.randint(k,15)
        B=Thin(n0,m,k,k,h,h,False,rng.randrange(1,3),rng.randrange(2)==1)
        g=Geo(rng.randint(0,(m+1)**2))
        for _ in range(rng.randint(0,31)):
            g=g.tighten(n0,m)
            if g is None:break
            z=verifier.split_box(g,n0,m,0)
            if not z:break
            g=rng.choice(z)
        if g is None:continue
        G=g.tighten(n0,m)
        if G is None:continue
        X=Geometry(B,G,2)
        v=installed(X,2);w=new(X)
        assert v==w,(B,G,v,w)
        it+=1
    print('Agreement',it,'nonempty boxes of',n)
if __name__=='__main__':
    if '--audit' in sys.argv:audit(int(sys.argv[-1]))
    else:
        r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
        if r:sys.exit(2)
