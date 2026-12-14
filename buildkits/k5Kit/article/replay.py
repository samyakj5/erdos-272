"""Recompute or audit the finite pivot calculations for the two five-member tests."""
import argparse
import ast
import collections
import concurrent.futures
import hashlib
import importlib.util
import math
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run without -O. Internal checks require assertions.")
home = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("count5", home/"count.py")
count = importlib.util.module_from_spec(spec)
spec.loader.exec_module(count)


def tasks(letter):
    lower = letter == "L"
    for n in range(31,50) if lower else range(50,60):
        H = (6 if n<=33 else 7 if n<=42 else 8) if lower else (8 if n<=52 or letter=="A" else 9)
        for p in range((n-1)//2,-1,-1):
            yield (n,H,p)


def name(key):
    return ":".join(map(str,key))


def source_digest(letter):
    md = hashlib.sha256()
    for path in sorted((home/letter).iterdir()):
        if path.suffix in (".cpp",".hpp",".py",".sh"):
            md.update(path.name.encode("ascii")+b"\0"+path.read_bytes()+b"\0")
    return md.hexdigest()


def check_fees():
    gaps = (6,10,12,18,24,30,42)
    rows = [(4,2,5,2,1,0,0),(4,2,5,2,1,1,0),(4,2,5,2,2,2,0),
            (4,2,5,2,3,3,1),(4,2,5,2,3,2,2)]
    ideals = 0
    for g in range(1,60):
        got = [0]*5
        for D in count.ideals(count.orders(g)):
            ideals += 1
            values = count.coarse(60,g,D,2)
            got = [max(old,values.get(i+5,0)) for i,old in enumerate(got)]
        expected = [dict(zip(gaps,r)).get(g,0) for r in rows]
        assert got==expected,(g,got,expected)
    print("Verified the clipped pair table over", ideals, "divisor ideals")


def decode(key,letter,log):
    n,H,p = key
    B = n*(n-1)//2+(n+3)//4
    K = 6 if letter=="A" else 5
    def value(X):
        assert isinstance(X,tuple) and all(type(x) is int for x in X)
        if letter=="A":
            assert len(X)==7
            return (max(X[0],X[1],X[6])+X[2])//2
        assert len(X)==16 and X[0]==max(X[8:13])
        if X[0]:
            assert (6 if letter=="L" else 5)<=X[1]<=H
            assert X[0]==X[X[1]+3]
            if letter=="L":
                assert X[0]==X[2]+X[3] and 0<=X[4]<n
        return X[0]//2
    def stats(s):
        raw,elapsed = s.rsplit(None,1)
        assert math.isfinite(float(elapsed)) and float(elapsed)>=0
        d = ast.literal_eval(raw)
        assert isinstance(d,dict)
        assert not (set(d)-set('split trials step cert parity third direct condition directstep'.split()))
        assert all(type(v) is int and v>=0 for v in d.values())
        return collections.Counter(d)
    rows = log.strip().splitlines()
    assert len(rows)>=2
    for line in rows:
        assert tuple(map(int,line.split()[1:4]))==key
    tag,_,_,_,R,M,margin,entry = rows[0].split(maxsplit=7)
    assert tag=="base" and int(M)==B and int(margin)>=0
    assert int(R)==B-int(margin)==value(ast.literal_eval(entry))
    prev = collections.Counter()
    for i,line in enumerate(rows[1:-1],1):
        head = line.split(maxsplit=13)
        assert head[0]=="trial"
        a,A,t,T,s,q,z0,Z,step = map(int,head[4:13])
        assert 1<=a<=A<=p+1 and 1<=t<=T<=n-p
        assert 1<=s<=A*T and 0<=z0<=Z<=q==A*T-s
        assert Z<=(A-1)*(T-1) and Z<=q-min(a,K-1)-min(t,K-1)+1
        x,st = head[13].split(") ",1)
        assert step==B+1-value(ast.literal_eval(x+")"))
        cur = stats(st)
        assert cur["trials"]==100*i and not prev-cur
        prev = cur
    tag,_,_,_,st = rows[-1].split(maxsplit=4)
    assert tag=="PASS"
    final = stats(st)
    assert final["trials"]//100==len(rows)-2 and not prev-final
    assert final["step"]<=final["trials"]
    assert final["directstep"]<=final["direct"]
    return final,int(margin)


def import_logs(letter,folder,repo):
    allowed = set(tasks(letter))
    available = {}
    for line in (folder/"ended.log").read_text().splitlines():
        task,rc,lo,hi=line.split()
        key=tuple(map(int,task.split(":")))
        assert key in allowed and int(lo)<=int(hi)
        if int(rc)!=0:
            print("Rejected unsuccessful",letter,task,"exit",rc)
            continue
        log=(folder/(task+".log")).read_text()
        decode(key,letter,log)
        available[key]=log
    for key,log in available.items():
        save(repo,letter,key,log)
    print("Imported",len(available),letter,"pivots")


def save(repo,letter,key,log):
    dst=repo/letter/(name(key).replace(":","_")+".log")
    dst.parent.mkdir(parents=True,exist_ok=True)
    dst.write_text(log)


def audit(repo,stages,partial):
    for stage in stages:
        missing=[]
        aggregate=collections.Counter()
        methods=collections.Counter()
        minimum=None
        for key in tasks(stage):
            for letter in ("BD" if stage=="B" else stage):
                path=repo/letter/(name(key).replace(":","_")+".log")
                if not path.exists():
                    continue
                stat,margin=decode(key,letter,path.read_text())
                aggregate.update(stat)
                methods[letter]+=1
                minimum=min(minimum,margin) if minimum is not None else margin
                break
            else:
                missing.append(key)
        print(stage,"completed",sum(methods.values()),dict(methods),"minimum initial margin",minimum,dict(aggregate))
        if missing:
            print("Missing",len(missing),"starting with",*[name(k) for k in missing[:5]])
            if not partial:
                raise SystemExit("Incomplete pivot coverage")


def compute(repo,letter,key):
    proc=subprocess.run([sys.executable,"-IBu","soft425.py",name(key)],cwd=home/letter,
                        stdout=subprocess.PIPE,text=True)
    if proc.returncode:
        if letter=="B" and proc.returncode==1 and proc.stdout.splitlines()[-1].split()[0]=="miss":
            return compute(repo,"D",key)
        print(proc.stdout,end="")
        raise SystemExit(f"Unresolved {letter} {name(key)} with exit {proc.returncode}")
    decode(key,letter,proc.stdout)
    save(repo,letter,key,proc.stdout)
    print("PASS",letter,name(key),flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--stages",default="ABL",help="any subset of ABL, with D replacing inconclusive B")
    parser.add_argument("--receipts",type=Path,default=home/"receipts")
    parser.add_argument("--partial",action="store_true",help="permit missing receipts in an interim audit")
    parser.add_argument("--jobs",type=int,default=1)
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument("--tasks",action="store_true")
    mode.add_argument("--collect",nargs="+",metavar="STAGE=DIRECTORY")
    mode.add_argument("--run",action="store_true",help="fresh build and exhaustive run")
    args=parser.parse_args()
    assert args.jobs>=1 and args.stages and set(args.stages)<=set("ABL")
    jobs=[(l,key) for l in args.stages for key in tasks(l)]
    if args.tasks:
        for l,k in jobs:
            print(l,name(k))
        return
    check_fees()
    for l in "ABDL":
        print(l,"source fingerprint",source_digest(l))
    if args.collect:
        for item in args.collect:
            l,d=item.split("=",1)
            assert len(l)==1 and l in "ABDL"
            import_logs(l,Path(d),args.receipts)
    elif args.run:
        if args.receipts.resolve()==(home/"receipts").resolve() or (args.receipts.exists() and any(args.receipts.iterdir())):
            raise SystemExit("Choose a new empty directory with --receipts for a fresh run")
        for l in args.stages+("D" if "B" in args.stages else ""):
            subprocess.run(["sh","build.sh"],cwd=home/l,check=True)
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            requests=[pool.submit(compute,args.receipts,l,k) for l,k in jobs]
            for request in requests:
                request.result()
    audit(args.receipts,args.stages,args.partial)


if __name__=="__main__":
    main()
