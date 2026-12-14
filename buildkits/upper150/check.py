"""Fast arithmetic and coverage checks. No geometric inequalities are run."""
import ast
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re,subprocess,sys
if not __debug__ or sys.version_info<(3,11):raise RuntimeError('Use Python 3.11 or later with assertions enabled.')
HOME=Path(__file__).resolve().parent

def hashes(root):
    items=set()
    for line in (root/'SHA256SUMS').read_text(encoding='ascii').splitlines():
        digest,name=line.split('  ',1)
        p=root/name
        assert name not in items and p.resolve(strict=True)==p and p.is_relative_to(root)
        assert sha256(p.read_bytes()).hexdigest()==digest,name
        items.add(name)
    assert len(items)==794
    print('SHA-256 matched',len(items),'files',flush=True)

def receipts(root,high,window,scalar):
    base=root/'independent/assembled150'
    S=base/'structure'
    V=base/'review'
    B=V/'band150'
    def run(path,*args):
        subprocess.run([sys.executable,'-IB',str(path),*map(str,args)],check=True)
    def lines(p):return p.read_text().splitlines()
    run(B/'recheck.py')
    low=sorted(p for p in (V/'band258').glob('*.log') if not p.name.startswith('prior'))
    upper=sorted((V/'band258').glob('prior*.log'))
    assert (len(low),len(upper))==(24,10)
    run(V/'cover.py',258,269,*low)
    run(V/'cover.py',270,279,*upper)
    run(V/'audit280.py')
    rows=lines(B/'selected.log')
    raw=Counter()
    paths=set()
    boxes=0
    for line in rows:
        path,*nums=line.split()
        paths.add(path)
        a,b,k,h,H,j,count=map(int,nums)
        raw.update((n,k,t,j) for n in range(a,b+1) for t in range(h,H+1))
        boxes+=count
    assert (len(rows),len(paths),boxes)==(2896,426,7257176)
    target={(n,k,h,j) for n in range(150,258)
            for k in range(4 if n<182 else 5 if n<210 else 6,12)
            for h in range(k,12 if n<210 else 13)
            if not (n<=168 and h==11 and k>=8)
            and not (169<=n<=186 and k==h==11)
            for j in (1,2,3)}
    spill={(n,4,h,j) for n in range(182,189) for h in range(4,12) for j in (1,2,3)}
    assert len(target)==9414 and len(spill)==168 and not target&spill
    assert raw==Counter(target|spill)
    print('Geometric intervals',len(target),'required plus',len(spill),'additional tuples')
    assert sum([9414,1296,1080,1840])==13630
    assert sum([boxes,2195210,1336042,2478228])==13266656

    bands=[(150,159,32,40),(160,169,30,40),(170,179,26,40),(180,199,25,34),
           (200,209,23,31),(210,219,22,31),(220,226,21,31),(227,247,20,31),(248,299,19,29)]
    first={(n,h) for n in range(150,300) for h in range((41,35,32,30,29,28)[(n-150)//25],n//2+2)}
    second={(n,h) for a,b,t,u in bands for n in range(a,b+1) for h in range(t,u+1)}
    pressure={(n,h) for a,b,t,u in bands for n in range(a,min(b,209)+1) for h in range(16,t)}
    rest={(n,h) for a,b,t,u in bands for n in range(max(a,210),b+1) for h in range(16,t)}
    assert [len(x) for x in (first,second,first&second,pressure,rest)]==[12225,1641,151,650,335]
    assert first|second|pressure|rest=={(n,h) for n in range(150,300) for h in range(16,n//2+2)}
    assert lines(high/'descents.log')==['medium 12225 below 1641 overlap 151','pressure 650 short 335 all 14700']
    assert lines(high/'short.log')[-1]=='passed 335 3350 14920'
    assert lines(high/'replay.log')[-2:]==['audited 650 18083 49680279 58431','Passed']
    fees={int(a):int(c) for a,b,c,*_ in map(str.split,lines(base/'pairs/medium-steps.log')) if b=='120'}
    widths=set()
    for row in lines(high/'window.log'):
        r,v,sep,z=row.split()
        assert sep=='<=' and int(v)<=int(z)==fees[int(r)]
        widths.add(int(r))
    assert widths==set(r for r in fees if r<=315)
    assert len(widths)==10
    contact=set()
    pairs=set()
    total=0
    for s in lines(B/'structural.log'):
        name,*groups,digest,count,nbox=s.split()
        if name=='report150':
            assert groups==['150','209','16','40']
            domain=pressure
        else:
            domain=set()
            for group in groups:
                a,b,t,u,w=map(int,group.split(','))
                assert w>0
                domain.update((n,h)for n in range(a,b+1) for h in range(t,u+1))
            assert not pairs&domain
            pairs.update(domain)
        assert re.fullmatch('[0-9a-f]{64}',digest)
        l=lines(S/(name+'.log'))
        assert l[-1]=='Passed' and len(l)==int(count)+2
        nseen=0
        found=[]
        for row in l[:-2]:
            n,h,c=map(int,re.fullmatch(r'board (\d+) (\d+) boxes (\d+) rules \d+ failures 0',row).groups())
            assert (n,h) in domain
            found.append((n,h))
            nseen+=c
        if name=='report150':assert Counter(found)==Counter(domain) and nseen==23531
        else:contact.update(found)
        assert nseen==int(nbox) and l[-2].startswith('boxes '+nbox+' ')
        total+=nseen
    assert (len(pairs),len(contact),total)==(229,176,43713)
    for name,a,b,t,u in [('dual12',199,209,12,12),('split13',210,257,13,13),('split14',210,257,14,16),('block11',150,168,11,11)]:
        expected={(n,h) for n in range(a,b+1) for h in range(t,min(u,15 if n>=240 else 16)+1)}
        found=[]
        for row in lines(S/(name+'.log')):
            m=re.fullmatch(r'No remaining targets (\d+) (\d+) (\d+)(?: (\d+))?',row)
            n,h,w=map(int,m.groups()[:3])
            found.append((n,h))
            if m[4]:
                start=(((n+1)**2//4-3)//w)+1
                assert int(m[4])>=start and (int(m[4])-start)%2==0
        assert Counter(found)==Counter(expected)
        if name!='block11':
            assert not pairs&expected
            pairs.update(expected)
    assert {(n,h) for n,h in pairs if h<=15}=={(n,h)for n in range(150,258) for h in range(12+(n>=210),16)}
    assert len(pairs)==414 and len(pairs&rest)==30
    for name,a,b in [('eleven',169,186),('twelve',210,257)]:
        boards=[]
        for s in lines(S/(name+'.log')):
            m=re.fullmatch(r'Passed (\d+) (\d+) (\{.*\})',s)
            boards.append(int(m[1]))
            assert int(m[2])==sum(ast.literal_eval(m[3]).values())>0
        assert boards==list(range(a,b+1))
    assert lines(base/'pairs/nextcheck.log')[-3:]==['150 157 12 78 passed','158 198 13 100 passed','199 244 14 120 passed']
    assert 'Second threshold 231 300 15 150 passed' in lines(base/'pairs/strong.log')
    assert lines(scalar/'scalar.log')[-1]=='PASS total triples 1732 cases 10392'
    assert lines(window/'highwindow.log')[-1]=='Verified 1950 choices using 9294 boxes'
    assert [int(s.split()[1])for s in lines(root/'agents/structure/four_packet/short.log') if s.startswith('PASS ')]==list(range(182,300))
    print('Receipt arithmetic passed for 14,700 high pairs, 384 middle pairs and 43,713 contact boxes')
    print('These checks do not reproduce the logged inequalities.')

if __name__=='__main__':
    hashes(HOME)
    direct=HOME/'proof/large'
    receipts(HOME,direct/'high',direct/'minima/window',direct/'minima/scalar')
