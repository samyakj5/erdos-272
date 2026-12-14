"""Unified k=4 pivot ledger. A receipt does not replace the mathematical proof.
Use python3 -IB largeledger.py [--csv] [--through=N] [NAME ...]."""
from pathlib import Path
import sys,re
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
from ledger import R,init,digest,target,part,collect,account
partial={'spur4':'a6e9cd72e6f188ac2a93fe8e104291e58c1b6112',
          'jetty4':'510926b784a5fb7a93faedd7259d7c7f34762b49',
          'stern4':'46585c717c73722b6785c9d77bc1b1337f566a00'}
sources={
 **partial,
 'dock2':'a1375987ba53d67e51219a1e5045cae6a45f3447',
 'tiller':'09de0ee64dd855def817e9d7939984f3375f3c5a',
 'lock2':'55223657429d1b9975776cf8b597ffb0027ed40c',
 'port52':'3947474e1b8d3287f9be57d1641000e8755e2800',
 'join4':'bbb896c0f76a476f87f01a2cafbde490dc993c96',
 'arch52':'aa710e17783bb0f9fe7368b551d2cdf80bffab2a',
 'wake':'b11aea46217dd7d39d811a2a018658f2f9826c57',
 'spark':'f90c052b3087c072d7ab04429653cdbc6da277ac',
 'coast':'dee098cfd385c0dfedd0392bd5c8379807c6bcc1',
 'vault1':'3235ed0ad0257128ccd12f96ec0f6f97dd73fc70',
 'dune4':'897734571cef7c07d2bedf6fa3f0c1eb6a405862',
 'lake4':'b067b8f03d790910eb31d8399a321260c9a0f4ea',
 'arch':'2103d0a2c64d0e6193c52b913c31535243470e4b',
 'vault':'a5deee2b0ec146d896ff28a543f00b13f2ec1990',
 **init}
ckA='7577e0c6652efbac49fc95ca9dfb041948d82997'
ckB='30a78076d9e40ec0bf185665f4c9af08d5677a48'
ckC='5998bb32097b55d7f53541ce4aa94e06ae4d0c41'
prA='fbef905d5e9c58c254c420d413244d35bdc2d26f'
prB='097566401a3721beeaaf2da6928dc1cb1b2166d8'
prC='9259069e16729ab09fda364f4b26ebc3033bce48'
def verify(tag):
 assert digest(D/tag/'stairs.cpp')==sources[tag],tag
 assert digest(D/tag/'check.py')==('2d7d4742174d0793a6f0aa0315c518969e8ba746' if tag in partial else '977884fa327ecd737c982e5d2e4cb6979aee9c5a'if tag in ('lock2','tiller','dock2') else '7273cad936efe4fb7a4266fdc25e767dac91e6fd'if tag=='port52' else ckC if tag.endswith('4')else ckA if tag in init and tag!='cruise'else ckB),tag
 if (D/tag/'probe.py').exists() :
    assert digest(D/tag/'probe.py')==('14abe444ec30ab1485a5c35cd1921f879d104bc6' if tag in partial else 'bda3bc067699c29bd7ad4d5fa330df08cc4b18c3'if tag in ('arch52','port52') else prC if tag.endswith('4')else prA if tag in ('arch','trip','harbor2','spark') else prB),tag
def extra(j):
 # Target pairs from the 2026-12-13 bandLive snapshot, n>=22.
 if j==3:
    return {(n,h)for n in range(23,52)for h in range(5,9)if
      (h<=5 if n<26 else h<=6 if n<34 else h<=7 if n<43 else h<=8 if n<48 else n==49 and h>=7 or n==51 and h==7)}
 assert j==2
 return {(n,h)for n in range(24,52)for h in range(5,9)if (
    h<=5 if n<27 else h<=6 if n<35 else h<=7 if n<43 else h<=7 if n==43 else h<=8 if n<48 else h==8 if n in (48,50) else h<=8 if n==49 else 6<=h<=8)}
def records():
 for tag in sources: verify(tag)
 cells={}
 for name in ('short4','short','overlap','j2','j3','partial4'):cells[name]={}
 def add(name,base,paths,skip=()):
    for path in sorted(paths):
      good={}
      collect(base,[path],good,skip=skip)
      if not good:continue
      pathlabel=str(path.relative_to(D))if path.is_relative_to(D) else 'results/'+str(path.relative_to(R))
      for k in sorted(good):
         cells[name].setdefault(k,(base,pathlabel))
 def remote(name,base,folder,**kv): add(name,base,(R/folder).glob('*.log'),**kv)
 def local(name,base,*files): add(name,base,[D/base/f for f in files])
 remote('short','floor','stairsQ2',skip={(23,5)})
 add('short','level',(D/'level').glob('n*h*.log'))
 local('short','cruise','whole.log','high.log','all0.log','all1.log')
 local('short4','dune4','n22.log','n23.log')
 remote('short4','dune4','duneK3')
 local('short4','lake4','trial.log')
 local('short4','join4','trial.log')
 remote('overlap','pulse','pulseE3')
 local('overlap','trip','test.log','e3.log')
 for folder in ('tripM3','tripO3','tripQ3'): remote('overlap','trip',folder)
 add('overlap','harbor2',(D/'harbor2').glob('t[0-9]*.log'))
 remote('overlap','wake','wakeA3')
 local('overlap','wake','whole.log')
 remote('overlap','spark','sparkB3')
 local('overlap','spark','trial.log')
 local('overlap','coast','trial.log','run.log')
 local('overlap','vault1','trial.log','rep.log')
 local('overlap','harbor2','repair25.log')
 for folder in ('portA3','portB3'):remote('j2','port52',folder)
 for folder in ('lockD3','lockE4','lockF4','lockG4','lockH4','lockI4'):remote('j2','lock2',folder)
 for folder in ('dockA4','dockB4'):remote('j2','dock2',folder)
 add('j2','dock2',(D/'dock2').glob('trial*.log'))
 local('j2','lock2','trial.log')
 add('j2','lock2',(D/'lock2').glob('pfix*.log'))
 add('j2','tiller',(D/'tiller').glob('trial*.log'))
 local('j3','arch','n23.log')
 for folder in ('archA3','archB3'):remote('j3','arch',folder)
 local('j3','vault','trial.log')
 remote('j3','arch52','archC3')
 for folder in ('spur23D4','spur24D4'):remote('partial4','spur4',folder)
 remote('partial4','jetty4','jetty25F4')
 remote('partial4','stern4','sternA4')
 for src in ('stern4','jetty4'): add('partial4',src,(D/src).glob('trial*.log'))
 return cells
def targets():
 todo={(n,h)for n in range(22,53)for h in range(5,11)if target(n,h)}
 return {'short4':{(n,4)for n in range(22,34)},'short':todo,'overlap':todo,'j2':extra(2),'j3':extra(3),'partial4':{(n,4)for n in (23,24,25,30,31,32)}}
def main():
 if not __debug__:raise ValueError('Assertions required')
 assert R.is_dir()
 cells=records()
 choices={s for s in sys.argv[1:]if not s.startswith('--')}
 assert choices<=cells.keys()
 limit=min([60]+[int(x.split('=')[1])for x in sys.argv if x.startswith('--through=')])
 csv='--csv'in sys.argv
 if csv:print('class,n,h,c,p,source,log')
 status=0
 for name,allpairs in targets().items():
    if choices and name not in choices:continue
    need=sorted((n,h)for n,h in allpairs if n<=limit)
    if not need: continue
    saved=cells[name]
    done={k:t[0] for k,t in saved.items()}
    if csv:
       for n,h in need:
          for k in sorted(part(n,h)):
             if k in saved:print(name,*k,*saved[k],sep=',')
             else:status=1
    else:
       status |= account(name,need,done)
       for n,h in need:
          todo=part(n,h)-done.keys()
          if 0<len(todo)<20:print('repair',name,*(':'.join(map(str,k)) for k in sorted(todo)))
 return status
if __name__=='__main__':raise SystemExit(main())
