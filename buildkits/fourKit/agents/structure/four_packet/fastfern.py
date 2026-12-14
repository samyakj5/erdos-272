"""Exact native variants for layer, endpoint and short-support recomputations.

The same frozen sources as in the reference schedule are used. Only jobs in
"affected" change. Pass --crosscheck to redo every new distinct input in Python.
The reference verifier replay.py can check all outputs directly.
"""
import re,sys,time
from dataclasses import replace
from pathlib import Path
H=Path(__file__).resolve().parent
sys.path.insert(0,str(H))
import replay
def applicable(j):
    return (j.family in ('railing102','balcony91','balcony92','split61')
            or bool(re.fullmatch(r'fern(72|76|77g?|78|79|80g|81|83|86|87|88|89|90)',j.family)))
def main():
    if not __debug__:raise RuntimeError('assertions required')
    flags=('--fast84','--fast104')
    if '--crosscheck' in sys.argv:
        flags=('--audit84','--auditsupport')
        sys.argv.remove('--crosscheck')
    old=replay.schedule
    def schedule():
        group=old()
        for i,job in enumerate(group):
            if not applicable(job):continue
            a=job.argv
            assert a[:2]==('-Bu',('sweep123' if job.family=='split61' else job.family)+'.py')
            assert a[-2]=='4' and 42<=int(a[-3])<=69
            group[i]=replace(job,argv=(*a[:-3],*flags,*a[-3:]))
        return group
    replay.schedule=schedule
    if sys.argv[1:]==['affected']:
        print(','.join(job.code for job in schedule() if applicable(job)));return
    replay.start=time.monotonic()
    replay.main()
if __name__=='__main__':main()
