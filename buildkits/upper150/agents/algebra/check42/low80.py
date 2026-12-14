"""Direct one-board certificates for k=5,6 and k<=h<=10. See low80.tex."""
from pathlib import Path
import argparse,ast,importlib,sys,os,time,subprocess
from collections import Counter
from functools import lru_cache
if not __debug__:raise RuntimeError('Assertions required')
home=Path(__file__).resolve().parent
A=home.parent
S=A.parent/'structure'
T=A.parent.parent/'independent'/'next279'/'vault'/'algebra'
@lru_cache(None)
def shortfirst(n,k):
    # One possible pair, n−2 crooked members through c,d, and the short nonordinary regular members.
    return n-1+max(sum(max(0,min(i-u//d,2+(n-1)//d-i))
              for d in range(2,u+1) if u%d==0 for i in range(3,k))
              for u in range(1,n))
@lru_cache(None)
def formula(n,k,h,j):
    L=k+int(j!=1)
    if j==1:P=shortfirst(n,k)
    elif j==3:P=n
    elif h==k:P=min(n,1+k*(k-1))
    else:P=min(h,(n-1)//(k-1))
    long=sum(min(i,2+(n-1)//d-i)
             for d in range(2,1+(n-1)//(L-1))
             for i in range(L,2+(n-1)//d))
    return 4*(n*(n-1)//2+(n+3)//4-P-long)-(n+1)**2-int(n%2==1)

def target4(n,k,h,j,worker):
    return formula(n,k,h,j)+int(n%2==1 and worker in {'cape','cove','plane','pitch','row','planeplus','halves','joint','track','nearest','split','silt','tide','bay','double','delta','breakwater'})
def domain(n):
    return [(n,k,h,j)for k in (5,6)for h in range(k,11)for j in (1,2,3)]
def choose(n,cases):
    if not cases:return domain(n)
    chosen=[]
    for code in cases:
        k,hj=divmod(code,1000);h,j=divmod(hj,10)
        key=n,k,h,j
        assert key in domain(n) and key not in chosen,code
        chosen.append(key)
    return chosen
def methods():
    return dict(hull=(T,'archHigh',80,149),inside=(T,'step16',80,119),rapid=(S,'rapid80',70,91),trim=(S,'rapid80',70,91),clear=(home,'clear80',60,149),depth=(home,'depth80',60,149),group=(home,'group80',60,149),window=(home,'window80',60,149),apex=(home,'apex80',60,149),mark=(home,'mark80',60,149),ray=(home,'ray80',60,149),cover=(home,'cover80',60,79),sprint=(home,'sprint80',60,79),grain=(home,'grain80',60,79),orbit=(home,'orbit80',60,79),coast=(home,'coast80',60,79),shore=(home,'shore80',60,79),sea=(home,'sea80',60,79),strand=(home,'strand80',60,79),ocean=(home,'ocean80',60,79),expanse=(home,'expanse80',60,79),port=(home,'port80',60,79),sum=(home,'sum80',60,79),rim=(home,'rim80',60,79),cape=(home,'cape80',60,79),cove=(home,'cove80',60,79),plane=(home,'plane80',60,79),pitch=(home,'pitch80',60,79),row=(home,'row80',60,79),planeplus=(home,'planeplus80',60,79),halves=(home,'halves80',60,79),joint=(home,'joint61',60,79),track=(home,'track61',60,79),nearest=(home,'nearest61',60,79),split=(home,'split61',60,79),silt=(home,'silt61',60,79),tide=(home,'tide61',60,79),bay=(home,'bay61',60,79),double=(home,'double61',60,79),delta=(home,'delta61',60,79),breakwater=(home,'breakwater80',60,79))
def trial(worker,n,cases,budget):
    target=choose(n,cases)
    if worker in {'joint','track','nearest','split','silt','tide','bay','double','delta'}:
        assert all(h>k and j==1 for _,k,h,j in target)
    source,script,lo,hi=methods()[worker]
    assert lo<=n<=hi
    sys.path[:0]=[str(source)]
    sys.argv=['verify','--simple','--gap','--boost',*(['--side']if sys.platform=='darwin'else[])]
    M=importlib.import_module(script)
    Worker=M.march.Slender
    if worker in ('rapid','trim'):
        assert M.sweep.__globals__['gates'] is M.gates
    if worker in ('clear','depth','group','window','apex','mark','ray','cover','sprint','grain','orbit','coast','shore','sea','strand','ocean','expanse','port','sum','rim','cape','cove','plane','pitch','row','planeplus','halves','joint','track','nearest','split','silt','tide','bay','double','delta','breakwater') and n<=91:M.short_board()
    if worker in ('trim','clear','depth','group','window','apex','mark','ray','cover','sprint','grain','orbit','coast','shore','sea','strand','ocean','expanse','port','sum','rim','cape','cove','plane','pitch','row','planeplus','halves','joint','track','nearest','split','silt','tide','bay','double','delta','breakwater'):
        class Direct(Worker):
            @lru_cache(10000)
            def budget4(self):
                assert self.N==self.M and self.K==self.U and self.H==self.V and not self.through
                j=3 if self.pair else self.branch
                return target4(self.N,self.K,self.H,j,worker)
        Worker=Direct
    M.verifier.estimate=M.gates
    opened=[]
    total=0
    for _,k,h,j in target:
        B=Worker(n,n,k,k,h,h,False,min(j,2),j==3)
        safe=target4(n,k,h,j,worker)
        assert B.lower()==k+int(j!=1) and B.budget4()<=safe,(n,k,h,j,B.budget4(),safe)
        if j==1 and hasattr(M,'gain'):assert M.gain(B)==shortfirst(n,k)
        st=time.monotonic()
        data,rem=(M.prove if hasattr(M,"prove")and worker=="sprint"else M.verifier.prove)(B,maxboxes=budget)
        seconds=round(time.monotonic()-st,3)
        count=data['boxes']
        total+=count
        if rem is not None:
            opened.append(1000*k+10*h+j)
            print('OPEN',n,k,h,j,worker,count,seconds,rem,flush=True)
        else:
            assert count>0 or 4*B.cost(1)<=B.budget4()
            print('PASS',n,k,h,j,worker,count,seconds,dict(data,checked4=B.budget4()),flush=True)
    print('Sweep',n,worker,len(target)-len(opened),len(target),total,opened,flush=True)
    return int(bool(opened))*2
def audit(a,b,files,listing):
    cells={}
    for path in files:
        for line in Path(path).read_text().splitlines():
            if not line.startswith('PASS '):continue
            _,nn,kk,hh,jj,w,x,z,data=line.split(' ',8)
            n,k,h,j=map(int,(nn,kk,hh,jj))
            d=ast.literal_eval(data)
            assert (n,k,h,j) in domain(n) and int(x)>=0 and d.get('boxes',0)==int(x)
            _,_,lo,hi=methods()[w]
            assert lo<=n<=hi
            if 'checked4' in d:
                assert d['checked4']<=target4(n,k,h,j,w)
            elif j==2 and h>k and w not in ('rapid','hull','inside'):
                # An early driver could apply the bound h on k-members twice.
                continue
            cells.setdefault((n,k,h,j),(w,int(x)))
    req={y for n in range(a,b+1)for y in domain(n)}
    done=req&cells.keys();missing=req-done
    if listing:
        for key in sorted(done):print(*key,*cells[key])
    for n in range(a,b+1):
        rest=[1000*k+10*h+j for _,k,h,j in domain(n)if(n,k,h,j)in missing]
        if rest:print('Remaining',n,*rest)
    print('Covered',len(done),'of',len(req),'boxes',sum(cells[x][1]for x in done),'missing',len(missing))
    return int(bool(missing))*2
def main():
    p=argparse.ArgumentParser()
    p.add_argument('n',type=int,nargs='?')
    p.add_argument('cases',type=int,nargs='*')
    p.add_argument('--budget',type=int,default=100000)
    p.add_argument('--worker',choices=sorted(methods()),default='hull')
    p.add_argument('--first',type=int,default=80)
    p.add_argument('--last',type=int,default=149)
    p.add_argument('--read',nargs='+')
    p.add_argument('--listing',action='store_true')
    a=p.parse_args()
    if a.read:
        assert a.n is None and 60<=a.first<=a.last<=149
        return audit(a.first,a.last,a.read,a.listing)
    assert 60<=a.n<=149 and a.budget>0
    return trial(a.worker,a.n,a.cases,a.budget)
if __name__=='__main__':raise SystemExit(main())
