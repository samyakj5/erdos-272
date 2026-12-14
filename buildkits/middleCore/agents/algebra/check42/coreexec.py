"""Restore the algebra import layout preceding unrelated small-order experiments."""
from pathlib import Path
from importlib.machinery import PathFinder
from importlib.util import spec_from_file_location
import runpy,sys
here=Path(__file__).resolve().parent
base=here.parent
source=base/'../../independent/next279/algebra'
if not __debug__:raise RuntimeError('Assertions required')
class Algebra:
    used={'drift','laurel','nested','poppy','sorrel','spindle','sprig','spruce','timber','willow'}
    def find_spec(self,name,path,target=None):
        if path is None and name=='maple':return spec_from_file_location(name,here/'maple42.py')
        if path is not None or name not in self.used:return None
        spec=PathFinder.find_spec(name,[str(base),str(source)])
        if not spec:raise ModuleNotFoundError(name)
        return spec
if __name__=='__main__':
    load='--load-only' in sys.argv
    sys.argv=[arg for arg in sys.argv[1:] if arg!='--load-only']
    script=Path(sys.argv[0]).resolve()
    if script.parent==here:
        sys.meta_path.insert(0,Algebra())
    sys.path[:]=[str(script.parent),str(base),str(source),*(p for p in sys.path if p and Path(p).resolve()!=here)]
    runpy.run_path(str(script),run_name='audit_import' if load else '__main__')
    if load:print('Loaded')
