from dice26 import *
import peel28
previous=gates
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 val=previous(B,G,limit,level,refined,dbg,early)
 goal=(B.budget4()+G.minimum(B.N))//4
 if not level or val[0]<=goal:return val
 X=Geometry(B,G,level)
 p=peel28.peel(B.N,B.K,B.H,B.lower(),G.hi,G.hz,G.he,min(X.A,X.T))
 p=min(p,peel28.sail(B.N,B.lower(),G.hi,G.hz,G.he,min(X.A,X.T)))
 if dbg:print('peeling',B,G,p,goal)
 return min(val,(p,0,'peeled'))
step16.gates=gates

