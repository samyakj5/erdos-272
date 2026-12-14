"""Optional exact accelerators for replay.py's twelve sub-60 balcony jobs.

Use alongside portable.py and replay.py, in either frozen archive. Generate the
plan before running to see the flags. All accelerators are built by smoke.py.
Passing --crosscheck additionally checks these recurrences against their Python
reference implementations at each distinct input. This option can be very slow.
"""
from pathlib import Path
import sys,time
from dataclasses import replace
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
import portable,replay

def main():
    if not __debug__:raise RuntimeError('assertions required')
    portable.compare()
    flags=('--fast84','--fast104')
    if '--crosscheck' in sys.argv:
        flags=('--audit84','--auditsupport')
        sys.argv.remove('--crosscheck')
    old=replay.schedule
    def schedule():
        group=old()
        assert sorted(j.code for j in group if portable.legacy(j))==portable.ids.split(',')
        for i,job in enumerate(group):
            if not portable.legacy(job):continue
            assert job.subdir=='agents/structure'
            a=job.argv
            if a[1]!='four_packet/portable.py':
                assert a[1]==job.family+'.py'
                a=('-IBu','four_packet/portable.py','_below',*a[1:])
            assert tuple(a[:4])==('-IBu','four_packet/portable.py','_below',job.family+'.py')
            assert a[-2]=='4' and 42<=int(a[-3])<60
            group[i]=replace(job,argv=(*a[:-3],*flags,*a[-3:]))
        return group
    replay.schedule=schedule
    replay.start=time.monotonic()
    replay.main()

if __name__=='__main__':main()
