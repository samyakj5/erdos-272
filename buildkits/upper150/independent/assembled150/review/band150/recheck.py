"""Check the selected leaves and optionally rerun some or all calculations."""
import argparse,sys,subprocess,itertools,importlib,os
from pathlib import Path
if not __debug__:raise SystemExit('Assertions are required.')
here=Path(__file__).resolve().parent
base=here.parent.parent
sys.path.insert(0,str(here))
import summarize as lib
from collections import Counter
modes={'checks':'center','k7':'launch','k68':'launch','remote':'march','rib':'ribbon','only':'atlas','retest':'atlas','low8':'atlas','lblade':'blade','two8':'blade','wing':'center'}

def normalize(path):
    p=Path(path)
    a=p.parent.name
    flags=['--simple']
    if a=='contour':flags.append('--round')
    if a=='dig' or (a=='only' and p.name.startswith('k10-')):flags.append('--spoke')
    if a=='only' and p.name.startswith('k11-'):flags.append('--just')
    return modes.get(a,a),flags

def read():
    rows=[]
    for ln in (here/'selected.log').read_text().splitlines():
        path,*v=ln.split()
        assert (here/path).resolve().is_relative_to(here)
        assert len(v)==7
        rows.append((path,*map(int,v)))
    return rows

def audit(rows):
    logs={p:set(lib.read(here/p)) for p in set(r[0] for r in rows)}
    cells=set();num=0
    for p,*r in rows:
        assert tuple(r) in logs[p],(p,r)
        a,b,k,h,v,z,count=r
        cells.update((n,k,t,z)for n in range(a,b+1) for t in range(h,v+1))
        num+=count
    required={c for n in range(150,258)for c in lib.need(n)}
    missing=required-cells
    assert not missing,sorted(missing)[:30]
    print('Coverage confirmed for',len(required),'required parameter combinations using',len(rows),'selected leaves in',len(logs),'records.')
    print('Boxes on these leaves',num)
    table=base/'structure'
    def lines(n):return (table/n).read_text().splitlines()
    import structural
    data=lines_for_structure=(here/'structural.log').read_text().splitlines()
    assert len(data)==len(structural.config())
    for s,(script,y,z) in zip(data,structural.config()):
        assert s.startswith(y+' '+z+' ')
        digest,count,boxes=s.split()[-3:]
        assert len(digest)==64 and int(digest,16)>0
        l=lines(y+'.log')
        assert l[-1]=='Passed'
        groups=[u.split()for u in l if u.startswith('board ')]
        assert int(count)==len(groups) and int(boxes)==sum(int(x[4])for x in groups)
        assert all(x[-2:]==['failures','0'] for x in groups)
    for name,items in [('block11',[(150,168,11,11)]),('dual12',[(199,209,12,12)]),('split13',[(210,257,13,13)]),('split14',[(210,239,14,16),(240,257,14,15)])]:
        expected={(n,h) for a,b,c,d in items for n in range(a,b+1)for h in range(c,d+1)}
        found={tuple(map(int,s.split()[3:5]))for s in lines(name+'.log')if s.startswith('No remaining targets ')}
        assert not expected-found,(name,sorted(expected-found)[:5])
    for name,a,b in [('eleven',169,186),('twelve',210,257)]:
        found={int(s.split()[1])for s in lines(name+'.log')if s.startswith('Passed ')}
        assert found==set(range(a,b+1)),name
    for f,needle in [('sixhigh','h=5..11 passed'),('lowfive','h=12..15 passed')]:
        assert needle in (base/'algebra'/(f+'.log')).read_text()
    print('Complementary report coverage confirmed. This audits records. It does not recompute their inequalities.')

def run(rows,idx,boost=False):
    p0=rows[idx[0]][0];method,options=normalize(p0)
    sys.path.insert(0,str(base/'algebra'))
    sys.argv[:]=['leaf',*options]+(['--boost'] if boost else [])
    driver=importlib.import_module(method)
    for i in idx:
        p,a,b,k,h,v,z,count=rows[i]
        assert normalize(p)==(method,options)
        if method in ('walk','corridor'):
            assert a==b and k==h==v==10 and z==1
            assert driver.sweep(a)==0
            continue
        board=driver.Slender if method in ('center','launch','march') else driver.march.Slender
        B=board(a,b,k,k,h,v,False,min(2,z),z==3)
        stats,f=driver.verifier.prove(B,maxboxes=max(200000,count*2+10))
        assert f is None,(i+1,B,stats,f)
        print('Recomputed',i+1,method,B,stats['boxes'],flush=True)
if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--line',type=int,help='One-based line number in selected.log')
    cli.add_argument('--all',action='store_true',help='Recompute all selected leaves. This is expensive.')
    cli.add_argument('--boost',action='store_true')
    cli.add_argument('--group',type=int,nargs='+',help=argparse.SUPPRESS)
    opt=cli.parse_args()
    rows=read()
    if opt.group:run(rows,opt.group,opt.boost)
    elif opt.line:
        assert 1<=opt.line<=len(rows)
        run(rows,[opt.line-1],opt.boost)
    else:
        audit(rows)
        if opt.all:
            for key,items in itertools.groupby(range(len(rows)),key=lambda i:normalize(rows[i][0])):
                group=list(items)
                for start in range(0,len(group),40):
                    subprocess.run([sys.executable,'-I','-B',str(Path(__file__).resolve()),*(['--boost'] if opt.boost else []),'--group',*map(str,group[start:start+40])],check=True)

