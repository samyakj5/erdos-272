"""Use the low bits of a positive integer as an explicit path in ramp5.

For every depth d the integers in [2**d, 2**(d+1)) encode all d-bit words.
If a search closes before d branches it is repeated. Reductions with only
one child consume no bit. Code outside the two recursive calls is unchanged.
"""
from pathlib import Path
import sys,subprocess
here=Path(__file__).resolve().parent
src=here.parents[2]/'independent/ramp5'
dest=here/'ramp-split'
if not __debug__:raise RuntimeError('assertions required')
def prepare():
    dest.mkdir(exist_ok=True)
    cpp=(src/'stairs.cpp').read_text()
    def replace(s,old,new):
        assert s.count(old)==1
        return s.replace(old,new)
    cpp='static int path4=1;\nextern "C" int choose4(int x){ return path4=x; }\n'+cpp
    cpp=replace(cpp,'\n    int z=rec(hold);\n','''
    int here4=path4;
    if(here4>1)path4=here4>>1;
    int z=(here4>1 && (here4&1)) ? 1 : rec(hold);
''')
    cpp=replace(cpp,'\n    z=rec(hold);\n','\n    z=(here4>1 && !(here4&1)) ? 1 : rec(hold);\n')
    (dest/'stairs.cpp').write_text(cpp)
    (dest/'check.py').write_bytes((src/'check.py').read_bytes())
    subprocess.run(['sh',str(src/'build.sh')],cwd=dest,check=True)
def run(key,word):
    n,h,c,p,end=map(int,key.split(':'))
    assert (n,h)==(22,4) and 0<=c<11 and 0<=p==end<n and 1<=word<=127
    sys.path.insert(0,str(dest))
    import check as impl
    select=impl.ct.CFUNCTYPE(impl.I,impl.I)(impl.get('choose4'))
    assert select(word)==word
    t,k,w=impl.task(n,h,c,p)
    print('RAMP',n,h,c,p,word,t,k,flush=True)
    if t!=1:raise RuntimeError((key,word,t,k,w))
if __name__=='__main__':
    if sys.argv[1:] == ['build']:prepare()
    else:run(sys.argv[1],int(sys.argv[2]))
