from step16 import *
import tilt
initial=gates
def clip(n,h,G,X):
 a=min(X.A,X.T)
 if a<h-1 or (a-h+2)**2<=G.hz or G.he>=h*(h-1)//2:return h
 j=(isqrt(1+8*G.hz)-1)//2
 if j+h-2>=a:return h
 return min(h,G.hi+j)
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 if B.H>B.K and B.H>=6 and level:
    X=Geometry(B,G,level)
    n=B.N;k=B.K;h=B.H
    goal=max(0,(B.budget4()+G.minimum(n))//4)
    w=clip(n,h,G,X)
    if w<h:
        U=Improved(n,n,k,k,h,h,True)
        Y=Geometry(U,G,level)
        nr=[Y.near(i)for i in range(1,(h-2)//3+1)]
        ways=[tilt.pocket(U,G,t,nr,G.hi,True)for t in range(2,min(3,h-2)+1)]
        ways+=[(mixed.avoided(B,t)+sum(nr[:t-1]))//t for t in range(1,2+(h-2)//3)]
        val=min(ways)+star(n,1,w)
        if dbg:print('clip',ways,goal,w,val)
        if val<=goal:return val,0,'clip'
 return initial(B,G,limit,level,refined,dbg,early)
import step16
step16.gates=gates
if __name__=='__main__':step16.run(*(int(v)for v in sys.argv if v.isdigit()))
