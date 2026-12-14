"""Generate the 650 pressure inputs anew, auditing the solver without editing it."""
from pathlib import Path
import os,sys,tempfile,subprocess
if not __debug__:raise RuntimeError()
base=Path(sys.argv[1] if len(sys.argv)>1 else ".").resolve()/"structure"
here=Path(__file__).parent
env=dict(os.environ,CGO_ENABLED="0",GOMAXPROCS="1")
with tempfile.TemporaryDirectory() as tmp:
    path=Path(tmp)
    src=(base/"pressure.go").read_text()
    for a,b in [
        ("return y\n}","auditSetup(y)\nreturn y\n}"),
        ("y.tests[key] = z","auditSystem(y,z)\ny.tests[key] = z"),
        ("if total >= need {","if total >= need {\nauditTerminal(z,D,need,total)"),
        ('fmt.Println("Passed")','fmt.Println("audited",nContexts,nSystems,nGates,nTerminal)\ncheck(nContexts==650 && total==23531)\nfmt.Println("Passed")')
    ]:
        assert src.count(a)==1
        src=src.replace(a,b)
    (path/"pressure.go").write_text(src)
    (path/"audit.go").write_text((here/"audit.go").read_text())
    with (path/"boxes").open("w+") as out:
        subprocess.run([sys.executable,"-IB",str(base/"pressure_range.py"),"150","209","16","40"],stdout=out,env=env,check=True)
        out.seek(0)
        subprocess.run(["go","run",str(path/"pressure.go"),str(path/"audit.go")],stdin=out,env=env,check=True)
