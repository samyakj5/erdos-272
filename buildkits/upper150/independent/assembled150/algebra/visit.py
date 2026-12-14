from personal import *
def survey(path='sample160.log'):
 for s in open(path):
    if 'Joint(' not in s:continue
    b=eval(s[:s.index(') ')+1]);v=eval(s[s.index(') ')+2:]);g=v[-1]
    yield b,g,v
if __name__=='__main__':
 for b,g,v in survey():
    X=Geometry(b,g,2)
    m=(b.budget4()+g.minimum(b.N))//4
    W=[X.near(i) for i in range(1,(b.lower()-2)//3+1)]
    print(b.K,b.H,b.branch,'oz',g.hi,g.hz,'m',m,'excess',v[0],v[1],'W',W,'newex',localbill(b,g)[0]-m,flush=True)
