import sys
from pathlib import Path
for path in sys.argv[1:]:
 prev=None
 fail=set()
 for row in Path('clear'+path+'.res').read_text().splitlines():
  s=row.split()
  if s[0]=='fail':fail.add(tuple(map(int,[s[1],s[2],s[18],s[16],s[3],s[20]])))
 print(path,len(fail),file=sys.stderr)
 for row in Path('clear'+path+'.in').read_text().splitlines():
  s=row.split()
  if s[0]=='start':
   tag=tuple(map(int,[s[1],s[2],s[7],s[8]]));header=row
  elif s[0]=='box':
   key=(*tag,int(s[1]),int(s[3]))
   if key not in fail:continue
   fail.remove(key)
   if prev!=tag:
    if prev:print('end')
    print(header);prev=tag
   print(row)
 if prev:print('end')
 assert not fail
