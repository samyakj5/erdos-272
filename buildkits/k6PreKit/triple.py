"""Check the full prefix table and compare all primitive deficit rows against rank."""
import ctypes as ct
from collections import Counter
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Keep assertions enabled')
root=Path(__file__).resolve().parent
lib=ct.CDLL(str(root/'six'/'libtririse6.so'))
u64=ct.c_uint64
f=lib.audit6
f.argtypes=[ct.POINTER(u64),ct.POINTER(ct.c_int)]
f.restype=ct.c_int
out=(u64*200000)()
stats=(ct.c_int*30)()
num=f(out,stats)
assert num==5482
seen={}
for v in out[:num]:
    m=v&((1<<53)-1)
    loss=(v>>53)&15
    one=v>>57
    assert one in (0,1) and 0<(10 if one else 16)-loss<=6
    assert m not in seen and m&1
    seen[m]=(loss,one)
rank={}
for line in Path(sys.argv[1]).read_text().splitlines():
    m,k,c,one,g,use=map(int,line.split())
    if use and g==1:
        assert m.bit_count()==k and m not in rank
        rank[m]=(c,one)
assert rank==seen
sizes=Counter(m.bit_count() for m in seen)
observed=[(stats[k],stats[10+k],sizes[k]) for k in range(6,10)]
assert observed==[(8328,7468,5479),(725,18,3),(19,0,0),(6,0,0)]
print('PASS triple table',observed,'primitive rows',num)
