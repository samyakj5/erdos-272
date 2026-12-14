"""Build and compare optional Linux accelerators in a new working directory."""
from pathlib import Path
from hashlib import sha256
import sys,subprocess,shutil
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from schedule import verify_inputs
if not __debug__:raise RuntimeError('Assertions required')
if sys.platform!='linux' or sys.maxsize<2**63-1:raise SystemExit('A 64-bit Linux host is required for this option.')
if len(sys.argv)!=3:raise SystemExit('Usage: prepare.py clean_kit new_working_directory')
kit=Path(sys.argv[1]).resolve(strict=True)
dest=Path(sys.argv[2]).resolve()
verify_inputs(kit)
dest.mkdir(exist_ok=False)
for row in (kit/'SHA256SUMS').read_text().splitlines():
    _,name=row.split('  ',1)
    assert not Path(name).is_absolute() and '..' not in Path(name).parts
    target=dest/name
    target.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(kit/name,target)
shutil.copyfile(kit/'SHA256SUMS',dest/'SHA256SUMS')
algebra=dest/'independent/assembled150/algebra'
for row in (base/'SHA256SUMS').read_text().splitlines():
    _,name=row.split('  ',1)
    if name.startswith('native/'):
        path=algebra/Path(name).name
        assert not path.exists()
        shutil.copyfile(base/name,path)
libs={'fast_side':'fast_side','corr':'libcheck_corr','sharp':'libcheck_sharp','reactor':'libreactor',
      'atlas':'libatlas','flank':'libflank','contour':'libcontour'}
subprocess.run(['c++','--version'],check=True)
for name,library in libs.items():
    subprocess.run(['c++','-O3','-std=c++17','-fno-exceptions','-fPIC','-shared','-fsanitize=undefined',
                    '-fno-sanitize-recover=undefined','-o',library+'.so',name+'.cpp'],cwd=algebra,check=True)
boot='import sys,runpy;sys.argv=sys.argv[1:];sys.path.insert(0,".");runpy.run_path(sys.argv[0],run_name="__main__")'
for trial in ['accel_side.py','accel_corr.py','accel_sharp.py','reactor.py 2000','atlas.py --boost --audit 1500',
              'flank.py --boost --audit','contour.py --boost --audit']:
    print('Checking',trial,flush=True)
    subprocess.run([sys.executable,'-IBu','-c',boot,*trial.split()],cwd=algebra,check=True)
with (algebra/'NATIVE.sha256').open('x')as out:
    for stem in libs.values():
        name=stem+'.so'
        out.write(sha256((algebra/name).read_bytes()).hexdigest()+'  '+name+'\n')
print('Local native comparisons passed')
