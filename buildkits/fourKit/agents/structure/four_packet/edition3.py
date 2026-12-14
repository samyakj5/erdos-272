"""Internal audit wrapper. Same indexed tasks as edition 2, plus grid70audit."""
import hashlib,sys,time,subprocess
from pathlib import Path
from dataclasses import replace
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
if not __debug__:raise RuntimeError('enable assertions')
for line in (here/'supplement.sha256').read_text().splitlines():
    h,name=line.split('  ',1)
    assert hashlib.sha256((here/name).read_bytes()).hexdigest()==h,name
import replay,portable,fastfern
def main():
    if len(sys.argv)<2:raise SystemExit('use plan, run or audit')
    original=replay.schedule
    quick='--reference' not in sys.argv
    if not quick:sys.argv.remove('--reference')
    check='--crosscheck' in sys.argv
    if check:sys.argv.remove('--crosscheck')
    assert not check or quick
    def schedule():
        rows=original()
        n=0;small=0
        flags=('--audit84','--auditsupport') if check else ('--fast84','--fast104')
        for i,job in enumerate(rows):
            a=job.argv
            if portable.legacy(job):
                assert a[:4]==('-IBu','four_packet/portable.py','_below',job.family+'.py')
                assert job.subdir=='agents/structure' and int(a[-3])<60
                small+=1
            elif fastfern.applicable(job):
                assert a[:2]==('-Bu',('sweep123' if job.family=='split61' else job.family)+'.py')
                n+=1
            else:continue
            assert a[-2]=='4' and 42<=int(a[-3])<=69
            if quick:rows[i]=replace(job,argv=(*a[:-3],*flags,*a[-3:]))
        assert (len(rows),n,small)==(9814,159,12)
        return rows
    replay.schedule=schedule
    replay.start=time.monotonic()
    if sys.argv[1]=='audit':
        replay.pack.members()
        subprocess.run([sys.executable,'-IBu','grid70audit.py'],cwd=here,check=True)
    replay.main()
if __name__=='__main__':main()
