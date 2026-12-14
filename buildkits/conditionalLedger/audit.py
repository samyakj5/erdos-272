"""Offline check of three supplemental conditional-grid certificates."""
from pathlib import Path
from hashlib import sha256
import argparse, re, sys
if not __debug__:raise RuntimeError('Enable assertions')
ROOT=Path(__file__).resolve().parent
# The values are the number of translated shapes, initial cases, strengthened
# cases, steps, minimum terminal margin, and digest of the complete log.
TARGETS={
 (43,7,8,18,6):(7316,5461,17,9355,3,'2f5801555ae0a65bee02a2bda1a926432fd1cea38804846b011501cf64799431'),
 (44,7,8,20,6):(7899,5720,260,15051,1,'596bb75db93a6dd2ebdc7ad9a4dbc7106c971e2957eb015bfbae10bc6aeea429'),
 (44,7,8,21,6):(7923,5720,311,15976,2,'4f7481dfcf8a7525a45f405a66c1cafba73e23827764b53b869bfa49d5eeaba0')}
SOURCE='bdf3a7cee77886c038239b70c35070ef8ffe491df2fff1db5535648d3da0a7fc'
SHAPES='e4da6b29e6cd5939e08608e75b1c5b5c5398bcee9c12170d6dc08bb8663c7717'
GENERATOR='491e081842fe97b300fda9d6c08f69fe7f308ee0bdbe98d419d1cb22bd439204'
PENTHOUSE='16d6b4d29c770d424b6c24e500eabaa978698d6860a739b666af45a3846bfc45'
BANNER='Size 6 core 4 supports 42 completions checked 28 14'
REGULAR='20,30,41,42,43,51,52,53,54,62,63,64'
def digest(data):
    return sha256(data).hexdigest()
def key(k):
    return ':'.join(map(str,k))
def stem(k):
    return f'conditional{k[0]}p{k[3]}'
def check_sources(root,raw):
    assert digest(raw)==SOURCE,'Changed conditional source manifest'
    expected={}
    for line in raw.decode('ascii').splitlines():
        sha,name=line.split('  ')
        assert not Path(name).is_absolute() and '..' not in Path(name).parts
        assert name not in expected and digest((root/name).read_bytes())==sha,name
        expected[name]=sha
    assert len(expected)==20 and expected['independent-shapes.txt']==SHAPES
    assert digest((root/'rank'/'shape_check.cpp').read_bytes())==GENERATOR
    return expected

def shape_count(raw,n,p):
    assert digest(raw)==SHAPES
    total=0
    for line in raw.splitlines():
        mask,length,v,one,g,split=map(int,line.split())
        if length<7:continue
        assert mask&1 and 7<=mask.bit_count()==length<=9 and 0<v<21
        width=mask.bit_length()
        total+=sum(a<=p<a+width for a in range(n+1-width))
    return total

def penthouse(data,rc,fresh=False):
    assert rc==b'0\n'
    if not fresh:assert digest(data)==PENTHOUSE
    lines=data.decode('ascii').splitlines()
    assert len(lines)==44 and lines.count(BANNER)==1
    assert re.fullmatch(r'Verified 42 [0-9.]+',lines[-1])
    entries={}
    for line in lines[:-1]:
        if line==BANNER:continue
        match=re.fullmatch(r'PASS (\d+) (\d+) \((\d+), (\d+)\) [0-9.]+',line)
        assert match,line
        n,h,b,t=map(int,match.groups())
        assert n not in entries and b>0
        entries[n]=h,b,t
    assert set(entries)==set(range(18,60))
    margins={}
    for n,b in [(43,5892),(44,5367)]:
        assert entries[n]==(8,b,0)
        reserve=(3*21+6)*(n+7)+20*(21-6)
        margins[n]=b-reserve
        assert margins[n]>0
    return margins

def check_log(data,rc,k,shapes):
    assert k in TARGETS and rc==b'0\n'
    n,L,H,p,K=k
    assert (L,H,K)==(7,8,6) and n in (43,44) and 8<=p<(n+1)//2
    expected=TARGETS[k]
    lines=data.decode('ascii').splitlines()
    assert len(lines)==n+3 and lines[0]==BANNER
    m=shape_count(shapes,n,p)
    assert m==expected[0] and lines[1]==f'shapes {n} {p} {m}'
    per=1+3*(n-1)
    rows=[]
    for c,text in enumerate(lines[2:-1]):
        match=re.fullmatch(r'root (\d+) (\d+) (\d+) cases (\d+) strengthened (\d+) steps (\d+) least (\d+)',text)
        assert match,text
        N,P,C,cases,strengthened,steps,least=map(int,match.groups())
        assert (N,P,C,cases)==(n,p,c,per) and 0<=strengthened<=cases
        assert steps>=cases+strengthened and 0<least<10**9
        rows.append((cases,strengthened,steps,least))
    summary=(m,sum(x[0] for x in rows),sum(x[1] for x in rows),sum(x[2] for x in rows),min(x[3] for x in rows))
    assert len(rows)==n and summary==expected[:-1],(k,summary)
    assert lines[-1]==f'PASS shortcut {n} 7 7 {p} 6 roots {n} cases {n*per}'
    assert digest(data)==expected[-1],(k,'changed log')
    return summary

def all_keys():
    return [(n,7 if n<54 else 6,7 if n<43 else 8 if n<53 else 9,p,K)
            for n in range(38,60) for K in ([6] if n<54 else [6,7]) for p in range((n+1)//2)]

def required(k):
    n,_,_,p,K=k
    parts=[]
    for h,lo in [(6,54),(7,38),(8,49)]:
        if n<lo:continue
        if K==7: m='0,71,72' if h==6 else '71,72'
        elif (n,h) in {(38,7),(39,7),(49,8)}:m='20,30,41,42,43,51,52,53,54'
        else:m=REGULAR
        parts.append(str(h)+':'+m)
    return '|'.join(parts)

def read_ledger(data):
    rows=data.decode('ascii').splitlines()
    assert len(rows)==711
    assert rows[0].split('\t')=='key required_h_modes state variant platform exit receipt_sha256 arithmetic_sha256'.split()
    accepted=set()
    for k,text in zip(all_keys(),rows[1:]):
        arg,description,status,v,platform,rc,sha,arithmetic=text.split('\t')
        assert (arg,description)==(key(k),required(k))
        if status=='RECORDED':
            assert platform in ('Darwin','Linux') and rc=='0' and re.fullmatch('[a-z0-9]+6',v)
            assert all(re.fullmatch('[0-9a-f]{64}',s) for s in (sha,arithmetic))
            accepted.add(k)
        else:
            assert status=='OPEN' and (v,platform,rc,sha,arithmetic)==('-',)*5
    return accepted

def combine(accepted,confirmed):
    scope=set(all_keys())
    assert len(scope)==710 and accepted<=scope and set(confirmed)<=set(TARGETS)<=scope
    assert all(summary==TARGETS[k][:-1] for k,summary in confirmed.items())
    for k in TARGETS:assert required(k)=='7:'+REGULAR
    added=set(confirmed)-accepted
    covered=accepted|added
    assert len(covered)==len(accepted)+len(added)
    return added,covered

def report(accepted,confirmed):
    added,covered=combine(accepted,confirmed)
    for k in TARGETS:
        status='STANDARD' if k in accepted else 'SUPPLEMENT' if k in added else 'OPEN'
        print(key(k),status,'supplement checked' if k in confirmed else 'supplement absent')
    print('Standard',len(accepted),'supplementary additions',len(added),
          'combined',len(covered),'of 710 remaining',710-len(covered))
    return added,covered

def verify(root):
    inputs=root/'receipts'
    check_sources(root,(inputs/'source.sha256').read_bytes())
    margins=penthouse((inputs/'penthouse5.log').read_bytes(),(inputs/'penthouse5.exit').read_bytes())
    confirmed={}
    shapes=(root/'independent-shapes.txt').read_bytes()
    for k in TARGETS:
        prefix=stem(k)
        confirmed[k]=check_log((inputs/(prefix+'.log')).read_bytes(),(inputs/(prefix+'.exit')).read_bytes(),k,shapes)
        print(key(k),'h7 shapes, cases, strengthened, steps, least',confirmed[k],'h8 margin at least',margins[k[0]])
    return confirmed

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ledger',type=Path,help='already audited standard 710-key ledger.tsv')
    args=parser.parse_args()
    confirmed=verify(ROOT)
    if args.ledger:report(read_ledger(args.ledger.read_bytes()),confirmed)
    else:print('Verified',len(confirmed),'supplements. No standard ledger supplied, no aggregate claimed.')
