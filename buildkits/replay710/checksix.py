"""Inspect five-field task keys, process statuses and all retained progress lines.

Use collate6.py for local logs and replay.py for a staged evidence packet.
Only the arithmetic program itself establishes a numerical bound.
"""
import ast,hashlib,sys
from collections import Counter
from pathlib import Path
if not __debug__:raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cases import (nominal, required, modes, keystring, VARIANTS, validate_variant, check_reduced_bound, SKIP_HIGH)
def stats(entry):
    data,t=entry.split('} ')
    result=Counter(ast.literal_eval(data+'}'))
    assert 0<=float(t)<1e7
    assert all(isinstance(k,str) and type(v)==int and v>=0 for k,v in result.items())
    assert result['hardstep']<=result['hard'] and result['altsuccess']<=result['alt']
    assert result['directstep']<=result['direct'] and result['witnessstep']<=result['witness']
    assert result['fleetstep']<=result['fleet']
    return result

def check_advance(variant,exact,old,nxt,s,B,prev,new):
    if old==nxt:
        return
    assert old<nxt<=B+1 and s<nxt
    area=new['area']>prev['area']
    if not exact:
        # Only the initial keel6 supply test can advance a nonexact
        # rectangle outside the recorded two-list bound. An exact-arm
        # direct alternative cannot justify this discrepancy.
        assert variant=='keel6' and area
        return
    advance_early=variant in SKIP_HIGH or variant=='foam6'
    assert (old<=s and new['altsuccess']>prev['altsuccess']) or ((old<=s or advance_early) and area)

def verify(path,key,variant=None):
    assert variant in VARIANTS and key[-1] in (6,7)
    validate_variant(variant,key)
    payload=path.read_bytes()
    lines=payload.decode('ascii').strip().splitlines()
    assert len(lines)>=2
    n,lo,hi,p,k=key; B=n*(n-1)//2+(n+3)//4
    for l in lines:assert tuple(map(int,l.split()[1:6]))==key,(path,l)
    def bound(frm):
        X=ast.literal_eval(frm)
        assert type(X)==tuple and len(X)==14 and all(type(x)==int for x in X)
        assert X[0]==max(X[8:12])>=0
        check_reduced_bound(variant,key,X)
        if variant in SKIP_HIGH and k==7:assert X[11]==0
        if X[0]:
            if variant=='ebb6' and X[1]==9:assert k==6 and X[5]in(20,30,41,42,43)
            assert lo<=X[1]<=hi
            assert X[0]==X[2+X[1]]==X[2]+X[3] and 0<=X[4]<n
            assert X[5] in (20,30,41,42,43,51,52,53,54,62,63,64) if k==6 else X[5] in (0,71,72)
        return X[0]//2
    tag,*body=lines[0].split(maxsplit=9)
    assert tag=='base'
    R,T,d=map(int,body[5:8]);assert B==T and d==B-R>=0
    assert bound(body[8])==R
    initial=ast.literal_eval(body[8])
    assert all(initial[2+h]>0 for h in modes(key)), (path,initial)
    prev=Counter()
    for i,l in enumerate(lines[1:-1],1):
        tag,*body=l.split(maxsplit=15)
        assert tag=='trial'
        a,A,t,T,s,q,z0,z,nxt=map(int,body[5:14])
        assert 1<=a<=A<=p+1 and 1<=t<=T<=n-p
        assert 1<=s<=A*T and 0<=z0<=z<=q==A*T-s
        assert z<=(A-1)*(T-1) and z<=q-min(a,k-1)-min(t,k-1)+1
        frm,stat=body[14].split(') ',1)
        old=B+1-bound(frm+')')
        new=stats(stat)
        assert new['trials']==100*i and not prev-new
        check_advance(variant,a==A and t==T,old,nxt,s,B,prev,new)
        prev=new
    end=lines[-1].split(maxsplit=6)
    assert end[0]=='PASS'
    data=stats(end[6])
    assert not prev-data and data['trials']//100==len(lines)-2
    return {'margin':d,'stats':dict(data),'sha256':hashlib.sha256(payload).hexdigest()}
