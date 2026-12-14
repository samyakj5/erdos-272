from pathlib import Path
from collections import Counter
from sys import argv
def key(row):return tuple(int(row[i]) for i in (1,2,16,18,3,4,20,22))
src,log=argv[1:]
failed=Counter(key(row)for line in Path(log).read_text().splitlines() if (row:=line.split())and row[0]=='fail')
all_=Path(log).read_text().splitlines()[-1].split()
assert all_[0]=='boxes' and int(all_[-1])==sum(failed.values())
T=Counter()
for line in Path(src).read_text().splitlines():
 row=line.split()
 if row[0]=='start':
    hdr=line
    n,h,k,p=map(int,[row[i]for i in (1,2,7,8)])
    started=False
 elif row[0]=='box':
    tag=n,h,p,k,*(int(row[i])for i in(1,2,3,7))
    if failed[tag]:
        T[tag]+=1
        if not started:print(hdr);started=True
        print(line)
 else:
    assert row[0]=='end'
    if started: print('end')
assert T==failed
