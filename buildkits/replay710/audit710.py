"""Validate the 710 upper-pivot slots and any selected records, without native calls."""
from collections import Counter
from pathlib import Path
import argparse, ast, hashlib, re, sys

if not __debug__:
    raise RuntimeError("Enable assertions")
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
import cases,checksix

HEADER='key required_h_modes state variant platform exit receipt_sha256 arithmetic_sha256'.split()
SPECIAL={(55,6,9,7,7):(2257,363,1491,1499),
         (56,6,9,7,6):(2339,377,1546,1554),
         (56,6,9,7,7):(2367,371,1554,1554)}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(root,rel):
    return (root/rel).read_bytes()

def arithmetic(data):
    rows=data.decode('ascii').splitlines()
    assert rows[0].startswith('base ') and rows[-1].startswith('PASS ')
    stripped=[rows[0]]
    for row in rows[1:]:
        front,t=row.rsplit(' ',1)
        assert 0<=float(t)<1e7 and front.endswith('}')
        stripped.append(front)
    return sha(('\n'.join(stripped)+'\n').encode('ascii'))

def active(k):
    n,L,H,p,K=k
    out={}
    for h,lo in [(6,54),(7,38),(8,49)]:
        if n<lo:continue
        assert L<=h<=H
        if K==7:
            out[h]=(0,71,72) if h==6 else (71,72)
        else:
            J=(20,30,41,42,43,51,52,53,54)
            out[h]=J if (n,h) in {(38,7),(39,7),(49,8)} else J+(62,63,64)
    return out

def describe(k):
    return '|'.join(str(h)+':'+','.join(map(str,j)) for h,j in active(k).items())

def keys():
    result=[]
    for n in range(38,60):
        L=7 if n<54 else 6
        H=7 if n<43 else 8 if n<53 else 9
        for K in ([6] if n<54 else [6,7]):
            for p in range((n+1)//2):
                k=(n,L,H,p,K)
                assert active(k)=={h:j for h,j in cases.modes(k).items()
                                   if (n,h) not in {(37,7),(48,8),(59,9)}}
                result.append(k)
    assert len(result)==len(set(result))==710
    assert Counter(k[-1] for k in result)=={6:539,7:171}
    assert len({(k[0],h) for k in result for h in active(k)})==39
    return result

def filename(k):
    return '_'.join(map(str,k))+'.log'

def parse(data):
    lines=data.decode('ascii').splitlines()
    assert lines[0].split('\t')==HEADER and len(lines)==711
    plan={}
    for k,line in zip(keys(),lines[1:]):
        key,desc,status,v,platform,rc,digest,normalized=line.split('\t')
        assert key==cases.keystring(k) and desc==describe(k),line
        if status=='OPEN':
            assert (v,platform,rc,digest,normalized)==('-',)*5
            plan[k]=None
        else:
            assert status=='RECORDED' and platform in ('Linux','Darwin') and rc=='0'
            assert all(re.fullmatch('[0-9a-f]{64}',x) for x in (digest,normalized))
            cases.validate_variant(v,k)
            plan[k]=(v,digest,normalized,platform)
    return plan

def interval_bound(k,base):
    n,L,H,p,K=k
    X=ast.literal_eval(base.split(maxsplit=9)[9])
    # Each stored height maximum is twice an upper bound on non-intervals.
    # The n=55,56 comparisons for h>=9 are separate reserve calculations.
    per_height=max(X[2+h] for h in active(k))
    cap=sum(j-i+1>=K for i in range(p+1) for j in range(p,n))
    B=n*(n-1)//2+(n+3)//4
    result=per_height,cap,per_height//2+cap,B
    return result

def check_log(path,k,v,expected,normalized):
    data=path.read_bytes()
    assert sha(data)==expected and arithmetic(data)==normalized,(k,'digest')
    found=checksix.verify(path,k,v)
    assert found['sha256']==expected
    trial_count=found['stats'].get('trials',0)
    bounds=interval_bound(k,data.decode('ascii').splitlines()[0])
    if v=='shore6' and k in SPECIAL:
        assert bounds==SPECIAL[k],(k,bounds)
    if not trial_count:
        assert bounds[2]<=bounds[3],(k,'zero trials require a base certificate',bounds)
    return trial_count,bounds

def fees(root,where=None,new=False):
    sys.path.insert(0,str(root/'fees'))
    import charges
    folder=where if where else root/'fees'
    cost=(folder/'cover59.log').read_text().splitlines()[-1]
    assert cost=='costs 59 ((0, 0), (2, 2), (3, 3), (6, 6), (8, 8))'
    pair=folder/'fixedpair59.log'
    rows=pair.read_text().splitlines()
    assert rows[-1].startswith('PASS two-unit pair charges, 59 positions')
    summary,=[s for s in rows if s.startswith('SUMMARY 4 ')]
    D=ast.literal_eval(summary.split(' possible gaps ')[0][10:])
    assert (D['minimal'],D['surviving'],D['patterns'])==(49908,9336,30)
    charges.verify(pair,59)
    if new:
        import count
        table=[(4,2,5,2,1,0,0),(4,2,5,2,1,1,0),(4,2,5,2,2,2,0),
               (4,2,5,2,3,3,1),(4,2,5,2,3,2,2)]
        for g in range(1,60):
            values=[0]*5
            for D in count.ideals(count.orders(g)):
                c=count.coarse(60,g,D,2)
                values=[max(x,c.get(j+5,0)) for j,x in enumerate(values)]
            assert values==[dict(zip((6,10,12,18,24,30,42),row)).get(g,0) for row in table]

def manifest(root,plan):
    required={'GUIDE.md','audit710.py','replay710.py','checksix.py','cases.py',
              'ledger.tsv','sources.tsv','local.tsv'}
    required.update('fees/'+p for p in ('count.py','charges.py','cover.py','fixed_pair59.py',
                                         'cover59.log','fixedpair59.log'))
    required.update('receipts/'+filename(k) for k,entry in plan.items() if entry)
    sources={}
    rows=(root/'sources.tsv').read_text().splitlines()
    assert rows[0]=='variant\tfile\toriginal_sha256\tpackaged_sha256'
    for row in rows[1:]:
        v,f,original,exported=row.split('\t')
        assert v in cases.VARIANTS and re.fullmatch(r'[A-Za-z0-9_]+\.(cpp|hpp|py|sh)',f)
        assert re.fullmatch('[0-9a-f]{64}',original)
        assert f in ('sound.py','build.sh') or original==exported
        rel=f'solvers/{v}/{f}'
        assert rel not in required and sha(read(root,rel))==exported
        sources.setdefault(v,set()).add(f)
        required.add(rel)
    assert set(sources)=={entry[0] for entry in plan.values() if entry}
    for v,files in sources.items():
        closure={'build.sh','sound.py'}
        def scan(name):
            if name in closure:return
            assert name in files
            closure.add(name)
            for inc in re.findall(r'^\s*#\s*include\s+(.*)$',(root/'solvers'/v/name).read_text(),re.M):
                assert re.fullmatch('"[A-Za-z0-9_]+.hpp"',inc)
                scan(inc[1:-1])
        scan('soft425.cpp')
        assert files==closure,(v,files^closure)
    local=(root/'local.tsv').read_text().splitlines()
    assert local[0]=='key\tvariant\texit\treceipt_sha256'
    assert local[1:]==['\t'.join((cases.keystring(k),v,'0',digest))
                        for k,x in plan.items() if x and x[-1]=='Darwin'
                        for v,digest,_,_ in [x]]
    hashes={}
    for row in (root/'SHA256SUMS').read_text().splitlines():
        digest,rel=row.split('  ')
        assert rel in required and rel not in hashes
        assert sha(read(root,rel))==digest,rel
        hashes[rel]=digest
    assert required==set(hashes)

def audit(root):
    plan=parse(read(root,'ledger.tsv'))
    manifest(root,plan)
    counts=Counter()
    trials=zero=base=0
    for k,x in plan.items():
        if x is None: continue
        v,digest,normalized,platform=x
        t,b=check_log(root/'receipts'/filename(k),k,v,digest,normalized)
        if k in SPECIAL: print(cases.keystring(k),'maximum, interval cap, sum, target',b)
        counts[k[-1]]+=1
        zero+=t==0
        trials+=t
        base+=b[2]<=b[3]
    fees(root)
    print('Recorded',sum(counts.values()),'of 710, K6',counts[6],'K7',counts[7])
    print('Recorded trials',trials,'base certificates',base,'zero trials',zero)
    print('Unresolved',710-sum(counts.values()))
    return plan

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--partial',action='store_true',help='allow open ledger slots')
    args=p.parse_args()
    if None in audit(ROOT).values() and not args.partial:
        raise SystemExit('Incomplete 710-key ledger.')
