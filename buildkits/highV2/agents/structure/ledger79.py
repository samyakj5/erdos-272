"""Check coverage and linkage of the existing Heron and Summit transcripts."""
from collections import Counter, defaultdict
from pathlib import Path

def lines(src):
    for s in src.read_text().splitlines():
        if s.strip():yield s.split()

def jobs(src):
    out=[]; key=None
    for t in lines(src):
        if t[0]=='start':
            assert key is None and len(t) in (8,9),t
            n,h,k=map(int,(t[1],t[2],t[7]))
            mode=int(t[8]) if len(t)==9 else None
            key=n,h,k,mode
            rows=[]
        elif t[0]=='box':
            assert key is not None
            rows.append(tuple(map(int,t[1:])))
        else:
            assert t==['end'] and key is not None and rows
            out.append((key,rows))
            key=None
    assert key is None
    return out

def report(src,work,expected):
    index=count=0
    failed=[]
    done=passed=False
    remain=Counter()
    for t in lines(src):
        if t[0] in ('fail','board'):
            assert not done
            key,rows=work[index]
            n,h,k,mode=key
            assert [n,h]==[int(t[1]),int(t[2])]
            if t[0]=='fail':
                if not remain:remain=Counter(r[:3]+(r[6],) if len(r)>4 else r[:2] for r in rows)
                tag=int(t[3]),int(t[4])
                if mode is not None:assert mode==int(t[16]) and k==int(t[18])
                if len(t)>19:tag+=int(t[20]),int(t[22])
                assert remain[tag]>0,(src,t)
                remain[tag]-=1
                failed.append((*key,*tag))
            else:
                assert int(t[4])==len(rows) and int(t[-1])==len(failed),(src,t,len(rows),len(failed))
                index+=1; count+=len(rows)
                remain.clear()
        elif t[0]=='boxes':
            assert index==len(work) and count==int(t[1]) and len(failed)==int(t[-1])
            assert expected==(count,len(failed)),(src,count,len(failed))
            done=True
        else:
            assert t==['Passed'] and done and not failed
            passed=True
    assert done and passed==(not failed)
    return failed

def coverage(log,work,expect,multi=False):
    pairs=[tuple(map(int,t[3:5])) for t in lines(log) if t[0]=='No']
    sent={key for key,rows in work}
    assert len(sent)==len(work)
    if multi:
        visits=set((n,h,mode)for n,h,k,mode in sent)
        pairs.extend((n,h)for n,h,m in visits)
    else:
        pairs.extend(set((n,h) for n,h,k,m in sent))
    got=Counter(pairs)
    assert got==Counter(expect),(log,got-Counter(expect),Counter(expect)-got)

def refine(log,work,fail):
    indexrows=indexed(fail)
    need=defaultdict(set)
    for n,h,k,m,d,D in fail:need[n,h,m].add((d,D))
    tags=Counter(tuple(map(int,t[1:]))for t in lines(log) if t[0]=='refining')
    assert tags==Counter((*key,len(v))for key,v in need.items()),log
    coverage(log,work,[(n,h) for n,h,m in need],True)
    for (n,h,k,m),rows in work:
        for d,D,*_ in rows:
            assert any(n==u and h==v and k==j and m==p and a<=d<=D<=b for u,v,j,p,a,b in indexrows.get((n,h,k,m),[]))

def indexed(fail):
    out=defaultdict(list)
    for t in fail:out[t[:4]].append(t)
    return out

def verify79(directory=Path(__file__).resolve().parent):
    if not __debug__:raise RuntimeError('Assertions required')
    p=Path(directory)
    expect={(n,h)for n in range(70,80) for h in range(11,n//2+2)}
    assert (p/'prelim79.log').read_text().strip()=='Passed 10 second threshold tests at 12.'
    assert not (p/'over79.in').read_bytes()
    coverage(p/'over79.err',[],expect)
    high={i for i in expect if i[1]>=23}
    a=jobs(p/'attic79.in')
    coverage(p/'attic79.err',a,high)
    f=report(p/'attic79.res',a,(6086,5246))
    b=jobs(p/'hi79.in')
    stages=[0,1,4,8,12,16,24]
    coverage(p/'hi79.err',b,[x for x in {i[:2] for i in f} for _ in stages],True)
    first=indexed(f)
    for (n,h,k,m),boxes in b:
        assert m in stages
        for d,D,*_ in boxes:assert any(a<=d<=D<=z for *_,a,z in first[n,h,k,None])
    g=report(p/'hi79.res',b,(2058,1828))
    assert not (p/'heron79.in').read_bytes()
    refine(p/'heron79.log',[],g)
    c=jobs(p/'canal79.in')
    coverage(p/'canal79.log',c,[x for x in expect-high for _ in stages],True)
    assert all(m in stages and 3<=k<=6 for (n,h,k,m),_ in c)
    i=report(p/'canal79.res',c,(51454,10336))
    d=jobs(p/'summit79.in')
    refine(p/'summit79.log',d,i)
    j=report(p/'summit79.res',d,(59754,2))
    e=jobs(p/'summit79a.in')
    assert Counter(j)==Counter((*key,*r[:3],r[6])for key,rows in e for r in rows)
    original=Counter((key,r)for key,rows in d for r in rows)
    assert all(original[key,r]==1 for key,rows in e for r in rows)
    assert not report(p/'summit79a.res',e,(2,0))
    return expect

if __name__=='__main__':
    print('Verified transcript links for',len(verify79()),'pairs n,h.')
