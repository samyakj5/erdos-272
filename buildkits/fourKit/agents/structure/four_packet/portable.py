"""Use the packet's 42+ accelerators for the 12 legacy balcony jobs below 60.

Place beside replay.py. The run, plan and audit options are unchanged. This file
also checks that the 42+ accelerators have exactly the same arithmetic as their
60+ counterparts. All original indexed sources and compiled objects are unchanged.
"""
from pathlib import Path
import sys
import importlib.abc,importlib.util,runpy
from dataclasses import replace
H=Path(__file__).resolve().parent
R=H.parents[2]
D=R/'agents/algebra/check42'
F=R/'independent/next279/fjord/algebra'
SMALL={'balcony87','balcony110','balcony111','balcony117','balcony120','sweep144'}
ids=','.join('%05d'%i for i in (*range(1999,2006),*range(2010,2014),3230))
if not __debug__:raise RuntimeError('assertions required')
def compare():
    for name in ['flank','reactor','atlas','sharp','corr']:
        source=(F/(name+'.cpp')).read_text()
        small=(D/(name+'.cpp')).read_text()
        assert small==source.replace('>=60','>=42').replace('60<=N','42<=N'),name
class Select(importlib.abc.MetaPathFinder):
    def find_spec(self,name,path,target=None):
        if name in ('accel_sharp','accel_corr','reactor','atlas','flank'):
            return importlib.util.spec_from_file_location(name,D/(name+'.py'))
def below():
    driver=H.parent/sys.argv[2]
    assert driver.name in {s+'.py' for s in SMALL}
    sys.argv=[str(driver),*sys.argv[3:]]
    n,k,hj=[int(x) for x in sys.argv[1:] if x.isdigit()]
    assert 42<=n<60 and k==hj//10==4 and 1<=hj%10<=3
    sys.meta_path.insert(0,Select())
    sys.path.insert(0,str(driver.parent))
    runpy.run_path(str(driver),run_name='__main__')
def legacy(job):
    return job.family in SMALL and int(job.argv[-3])<60
def main():
    import time
    sys.path.insert(0,str(H))
    import replay
    assert sorted(j.code for j in replay.schedule() if legacy(j))==ids.split(',')
    if sys.argv[1:]==['affected']:
        print(ids);return
    launch=replay.launch
    def portable(job,out):
        if legacy(job) and job.argv[1]!='four_packet/portable.py':
            assert job.subdir=='agents/structure' and job.argv[1]==job.family+'.py'
            job=replace(job,argv=('-IBu',str(H/'portable.py'),'_below',*job.argv[1:]))
        return launch(job,out)
    replay.launch=portable
    replay.start=time.monotonic()
    replay.main()
if __name__=='__main__':
    compare()
    if sys.argv[1:2]==['_below']:below()
    else:main()
