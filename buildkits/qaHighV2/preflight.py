"""Pinned, read-only inventory and replay checker. Never starts numerical workers."""
import argparse
import ast
from hashlib import sha256
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys

PIN="c570723b0f01e77ce5c1a6201063cad90fd3a08fdaf6aa5492b63c8e09a64e1b"
EXPECTED="92b10d02999c77e4fa5fe64599f799bb500c987f683367e7e53359aadd149755"
S="agents/structure/"
M="agents/pairs/medium-steps.log"
PLAN="agents/algebra/check42/highplay.py"
EXIT1={8,10,13,15,23,25,31,33,35,39,41,43,45,47,51}
# Stage number -> counts of boxes and residual boxes, independently transcribed.
COUNTS={
    8:(6086,5246),10:(2058,1828),13:(51454,10336),15:(59754,2),17:(2,0),
    21:(102,0),23:(28468,9984),25:(12401,1305),27:(21,0),29:(8392,0),
    31:(7535,22),33:(19727,210),35:(54180,3948),37:(9845,0),
    39:(25633,1138),41:(88151,17542),43:(52486,4971),45:(6003,2641),
    47:(2641,1),49:(1,0),51:(17479,16),53:(16,0),56:(3234,0)}
EXTRA={
    38: [(S+'a'+str(x)+'.res',S+'hi89.res') for x in (80,81,84)],
    52: [(S+'clearB.in',S+'fixB.in')]}
TERMINAL="Matched all 83 generated files and completed the linkage checks."

def check(condition, detail):
    if not condition:
        raise ValueError(detail)

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def manifest(root, name, pin, count):
    f=root/name
    check(f.is_file() and not f.is_symlink() and digest(f)==pin, f"Unrecognized {name}")
    out={}
    for row in f.read_text("ascii").splitlines():
        match=re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)",row)
        check(match is not None, ("Malformed manifest",row))
        h,k=match.groups()
        p=Path(k)
        check(k not in out and not p.is_absolute() and '..' not in p.parts and p.as_posix()==k,k)
        out[k]=h
    check(len(out)==count,(name,len(out),count))
    return out

def inventory(root, expected):
    found=set()
    for path in root.rglob("*"):
        check(not path.is_symlink(),("Link",path))
        if path.is_dir():
            continue
        key=path.relative_to(root).as_posix()
        check(path.is_file() and key in expected,("Unexpected entry",key))
        check(digest(path)==expected[key],("Digest mismatch",key))
        found.add(key)
    check(found==set(expected),("Missing files",sorted(set(expected)-found)))

def linux():
    check(sys.platform.startswith("linux") and sys.maxsize>2**32,"64-bit Linux required for this preflight")
    check(sys.version_info >= (3,11) and __debug__ and sys.flags.isolated,"Use python3 -IB with assertions")
    check(sys.getfilesystemencoding().lower()=="utf-8","Use an installed UTF-8 locale")
    check(shutil.which("go") is not None,"Install Go locally")
    env=dict(os.environ,GOPROXY="off",GOSUMDB="off",GOWORK="off",GOTOOLCHAIN="local",
             GOENV="off",GO111MODULE="off",CGO_ENABLED="0",GOFLAGS="")
    query=subprocess.run(["go","env","GOVERSION","GOOS","GOARCH","GOHOSTARCH"],
                         check=True,text=True,capture_output=True,env=env)
    version,goos,arch,host=query.stdout.splitlines()
    m=re.match(r"go(\d+)\.(\d+)",version)
    check(m and tuple(map(int,m.groups()))>=(1,21),version)
    check(goos=="linux" and arch==host and ("64" in arch or arch=="s390x"),(goos,arch,host))
    print("Platform",sys.version.split()[0],version,goos,arch)

def sources(root, files):
    py={Path(k).stem for k in files if k.endswith(".py")}
    for k in files:
        data=(root/k).read_bytes()
        check(b'\r' not in data and b'\0' not in data,k)
        text=data.decode("utf-8")
        if not k.endswith(".py"):
            continue
        tree=ast.parse(text,filename=k)
        compile(tree,k,"exec")
        for node in ast.walk(tree):
            if isinstance(node,ast.ImportFrom):
                names=[node.module]
            elif isinstance(node,ast.Import):
                names=[a.name for a in node.names]
            else:
                continue
            for name in names:
                check(name.split(".",1)[0] in py|sys.stdlib_module_names,(k,name))
    # The refinement specializes this exact source using six string substitutions.
    orbit=(root/(S+"orbit119.py")).read_text("utf-8")
    edits=[
        ("return n<=90","return True"),
        ("packages2(n,h,D,3)","packages2(n,h,D,2)"),
        ("spacing=3 if refined(n,h)","spacing=2 if refined(n,h)"),
        ("work=[(d,min(m(n),d+step-1)) for d in range(0,m(n)+1,step)]",
         "work=[(d,min(r,d+step-1)) for l,r in todo for d in range(l,r+1,step)]"),
        ("for k in range(3,7):","for k in sorted(next(ks for (l,r),ks in todo.items() if l<=d<=D<=r)):"),
        ("2 if (n,h)==(81,28) else 7 if refined(n,h) else 35","1")]
    for before,after in edits:
        check(orbit.count(before)==1,("Refinement not unique",before))
        orbit=orbit.replace(before,after)
    compile(orbit,"specialized-orbit119","exec")

def schedule(root, files, expected):
    # The pinned plan module only defines job constructors. Do not invoke plan(), run() or main().
    rows=list(runpy.run_path(str(root/PLAN))["jobs"]())
    check(len(rows)==56,len(rows))
    made={M}
    def key(p):
        return Path(p).resolve().relative_to(root).as_posix()
    check("agents/pairs/medium-steps.go" in files,"Missing prerequisite")
    for i,j in enumerate(rows,1):
        for dest,origin in EXTRA.get(i,[]):
            check(origin in made and dest not in made,("Projection",i,origin,dest))
            made.add(dest)
        cmd=j.cmd
        script=key(j.cwd/cmd[2])
        check(script in files,("Missing worker",i,script))
        check(j.status==int(i in EXIT1),("Exit code",i))
        if cmd[0]=="go":
            check(cmd[1]=="run" and script.endswith(".go") and len(cmd)==3,i)
            if j.src is not None:
                check(i in COUNTS and key(j.src) in made,("Missing standard input",i,j.src))
            else:
                check(i<=4,i)
        else:
            check(cmd[:2]==[sys.executable,"-IBu"] and script.endswith(".py"),i)
            for arg in cmd[3:]:
                if arg not in ("in1","out1","in2","out2") and not arg.endswith((".in",".res","/in1","/out1","/in2","/out2")):
                    continue
                check(key(j.cwd/arg) in made,("Unproduced input",i,arg))
            if Path(script).name in ("redo119.py","fade119.py"):
                prefix=("fix" if script.endswith("redo119.py") else "clear")+cmd[3]
                for ext in (".in",".res"):
                    check(S+prefix+ext in made,("Missing selector input",i,prefix+ext))
        for dest in (j.dst,j.err):
            if dest is None:
                continue
            k=key(dest)
            check(k not in made and k not in files,("Duplicate",i,k))
            made.add(k)
    check(made==set(expected),("Output set",sorted(made^set(expected))))
    check(EXIT1=={i for i,(_,bad) in COUNTS.items() if bad},"Residual stage set")
    return rows

def postflight(root,run,rows,files,expected,log):
    copied={k:v for k,v in files.items() if k.endswith((".py",".go"))}
    inventory(run,{**copied,**expected})
    for i,(boxes,bad) in COUNTS.items():
        j=rows[i-1]
        data=(run/j.dst.relative_to(root)).read_text("ascii").splitlines()
        inp=(run/j.src.relative_to(root)).read_text("ascii").splitlines()
        check(sum(t.startswith("box ") for t in inp)==boxes,("Inputs",i))
        check(sum(t.startswith("fail ") for t in data)==bad,("Residual rows",i))
        check(sum(t.startswith("start ") for t in inp)==sum(t.startswith("board ") for t in data),("Boards",i))
        check((data[-1]=="Passed")==bool(bad==0),("Pass marker",i))
        t=data[-1 if bad else -2].split()
        check(t[::2]==["boxes","queries","iterations","failures"] and
              (int(t[1]),int(t[7]))==(boxes,bad),("Summary",i))
    if log:
        lines=log.read_text("utf-8").splitlines()
        check(lines[-1]==TERMINAL,"Missing completion line")
        check([t for t in lines if t.startswith("Matched ")]==
              [f"Matched {n} {j.dst.name}" for n,j in enumerate(rows,1)]+[TERMINAL],"Stage transcript")
        for marker in ("all price checks passed","all active-label prices passed","all higher prices verified",
                       "Size 12 at price 99 passed","Size 13 at price 120 passed",
                       "Checked 169 omissions, initial pair sets and terminal passes."):
            check(lines.count(marker)==1,("Missing or duplicate marker",marker))
    print("Rechecked 83 generated digests, all copied code and 23 contact reports.")

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("package",type=Path)
    parser.add_argument("--linux",action="store_true",help="also query the local Go toolchain")
    parser.add_argument("--replay",type=Path)
    parser.add_argument("--log",type=Path)
    args=parser.parse_args()
    check(args.replay or not args.log,"--log needs --replay")
    root=args.package.resolve(strict=True)
    check(sys.flags.dont_write_bytecode and sys.flags.isolated and __debug__,"Use python3 -IB")
    if args.linux:
        linux()
    files=manifest(root,"SHA256SUMS",PIN,93)
    expected=manifest(root,"EXPECTED.sha256",EXPECTED,83)
    inventory(root,{**files,"SHA256SUMS":PIN})
    sources(root,files)
    rows=schedule(root,files,expected)
    print("Pinned 94 source entries, 56 stages, 15 expected residual exits and 83 targets.")
    if args.replay:
        postflight(root,args.replay.resolve(strict=True),rows,files,expected,args.log)

if __name__=="__main__":
    main()
