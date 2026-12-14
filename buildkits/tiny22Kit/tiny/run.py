"""Pivots for minimum member size 2 through 4, two common points on short members."""
from pathlib import Path
import sys,contextlib,tempfile
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
import honey,pollen
if not __debug__:raise RuntimeError
class Both:
    def __init__(self,x,y):self.x=x;self.y=y
    def write(self,t):
        self.x.write(t)
        return self.y.write(t)
    def flush(self):
        self.x.flush();self.y.flush()
def check(n,p):
    assert 22<=n<=24 and 0<=2*p<n
    with tempfile.NamedTemporaryFile('w',encoding='utf-8')as f:
        with contextlib.redirect_stdout(Both(f,sys.stdout)):
            todo=honey.check(n,p)
        f.flush()
        missing=pollen.close(f.name)
        if missing:raise ArithmeticError((n,p,todo,missing))
if __name__=='__main__':
    for arg in sys.argv[1:]:check(*map(int,arg.split(':')))
