"""Integer checks for the direct four ranges and the recorded solver inputs."""
from pathlib import Path
from math import comb
from functools import cache

if not __debug__: raise RuntimeError('Keep Python assertions enabled')
tests=[
(82,11,4,80,403,444,(-74,-99,-14)),
(82,11,4,81,410,438,(-73,-96,-12)),
(82,12,0,82,389,408,(-170,-224,-160)),
(85,11,0,84,335,442,(-119,-175,-107))]

@cache
def arrangements(n,L):
    # All grid intervals of length >= L through a median grid point.
    k=(n-1)//2
    return sum(1 for x in range(k+1) for y in range(k,n) if y-x+1>=L)

@cache
def reg(n,h,p,c,L):
    if p==0:c=0
    total=0
    for step in range(2,n):
        size=(n-1)//step+1
        whole=arrangements(size,L)
        if p:
            through=sum(1 for left in range(c,-1,-step) for right in range(c,n,step)
                  if right>=c+p and right-left>=(L-1)*step)
            same=through+arrangements((n-c-1)//step,h)
            other=arrangements(size,h)
            whole=min(whole,max(same,other))
        total+=whole
    return total

def maximum(n,h,P,w,D):
    A=arrangements(n,3)-D
    assert A>0 and (P==0 or A>7*w)
    target=comb(n,2)+(n+3)//4
    E=3*((n-1)//4)+(n-1)//6
    u=n-h+1
    best=[-target]*3
    for p in ([0] if P==0 else range(4,8)):
        for l in range(w-p):
            r=w-1-l
            short=sum(1 for start in range(1,p+1) for end in range(p,r+1) if end-start+1<h)
            holes=(l+p+1)*(r-p+1)-short-A
            if holes<0:continue
            y=next(i for i in range(p,r+1) if (r-i)*(l+1)<=holes) if p else r
            outside=w-1
            lost=(n-w)*outside+comb(n-w,2)+holes+sum(range(y,r))
            for j,(T,L,U,b) in enumerate([(n-2,3,6*u,1),(0,4,7*u,0),(0,5,9*u-18,h)]):
                R=(lost+T+E)//2
                best[j]=max(best[j],A+R+U+b+max(reg(n,h,p,c,L) for c in range(l,l+n-w+1))-target)
    return tuple(best)

def filtered(S,prev,next_):
    unseen=set()
    for name in prev:
        for line in (S/name).read_text().splitlines():
            if not line.startswith('fail '):continue
            t=line.split()
            assert t[3]==t[4]
            cell=tuple(map(int,(t[1],t[2],t[18],t[16],t[20],t[3])))
            assert cell not in unseen
            unseen.add(cell)
    total=len(unseen)
    for line in (S/next_).read_text().splitlines():
        tag,*v=line.split()
        if tag=='start':
            n,h,q,s,lo,hi,k,P=map(int,v)
        if tag=='box':
            d,D,w,*_=map(int,v)
            assert d==D
            unseen.remove((n,h,k,P,w,D))
    print(next_,total,len(unseen))
    return unseen

def pairing(S,prefix,lo,hi,mh,Mh):
    filename='gate149.log' if prefix=='gate149' else prefix+'.err'
    expected={(n,h) for n in range(lo,hi+1) for h in range(mh,min(n//2+1,Mh)+1)}
    nall=len(expected)
    for line in (S/filename).read_text().splitlines():
        assert line.startswith('No remaining targets ')
        n,h,w,blocks=map(int,line.split()[3:])
        init=1+arrangements(n,3)//w
        assert blocks>=init and (blocks-init)%2==0
        expected.remove((n,h))
    groups=[]
    have=set()
    for line in (S/(prefix+'.in')).read_text().splitlines():
        if line.startswith('start '):
            n,h,q,s,a,b,k=map(int,line.split()[1:])
            have.add((n,h))
            assert a==0 and b==arrangements(n,3)
            intervals=0
            last=-1
        if line.startswith('box '):
            d,D,*_=map(int,line.split()[1:])
            assert last<d<=D<=b
            last=D;intervals+=1
        if line=='end':groups.append((n,h,intervals))
    assert expected==have
    if groups:
        lines=(S/(prefix+'.res')).read_text().splitlines()
        assert lines[-1]=='Passed'
        parsed=[]
        for line in lines[:-2]:
            tag,n,h,bt,q,rt,r,ft,z=line.split()
            assert tag=='board' and z=='0'
            parsed.append(tuple(map(int,(n,h,q))))
        assert parsed==groups
    print(prefix,nall,len(have),len(groups),sum(b for _,_,b in groups))

def direct():
    covered=set()
    for n,h,p,w,d,D,t in tests:
        vals=[]
        for deficit in range(d,D+1):
            covered.add((n,h,4,p,w,deficit))
            vals.append(maximum(n,h,p,w,deficit))
        maximums=tuple(map(max,zip(*vals)))
        print((n,h,p,w,d,D),maximums)
        assert maximums==t
    assert len(covered)==199
    domain={(n,k,h) for n in range(70,150) for h in range(11,n//2+2) for k in range(4,h+1)}
    assert len(domain)==115440
    assert len({(n,h) for n,k,h in domain if n>=120 and h>=31})==1140
    print('Checked 199 direct cells. The indicated domain has',len(domain),'triples.')
    return covered

def linkage(root,covered):
    S=root/'agents/structure'
    omitted=filtered(S,('s80.res','s84.res'),'fixA.in')|filtered(S,('s81.res',),'fixB.in')
    assert len(omitted)==169 and len(covered)==199 and omitted<=covered
    pairing(S,'over79',70,79,11,100)
    pairing(S,'over119',80,119,11,100)
    pairing(S,'attic119',80,119,23,100)
    pairing(S,'gate149',120,149,11,30)

    for name,line in (
        ('prelim79.log','Passed 10 second threshold tests at 12.'),
        ('prelim119.log','Passed 40 second threshold tests at 12.'),
        ('pre149.log','Passed 30 second threshold tests and 1140 first threshold tests')):
        assert (S/name).read_text().strip()==line
    for name in ('hi112','s90','lateA','lateB','summit79a'):
        assert (S/(name+'.res')).read_text().splitlines()[-1]=='Passed'
    K=root/'agents/algebra/check42'
    lines=(K/'hi113.in').read_text().splitlines()
    assert len(lines)==35
    for i,m in enumerate((0,1,4,8,12,16,24)):
        assert lines[5*i]==f'start 113 11 80 55 0 3246 6 {m}'
        assert [list(map(int,r.split()[1:3]))for r in lines[5*i+1:5*i+4]]==[[945,945],[946,946],[947,947]]
        assert lines[5*i+4]=='end'
    assert (K/'hi113.res').read_text().splitlines()[-2:]==['boxes 21 queries 155 iterations 2059 failures 0','Passed']
    print('Checked 169 omissions, initial pair sets and terminal passes.')

if __name__=='__main__':
    direct()
