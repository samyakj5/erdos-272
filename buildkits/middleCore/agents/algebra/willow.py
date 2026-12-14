from twig import *
import walnut

def fruit(B,X):
    n=B.N
    a=min(X.A,X.T)
    o=X.G.hi
    q=X.mid
    if o==0:return min(n-5,max(16,n-a+6))
    if o<3 or (2*a>5*(o-2) and a>q+3*((o-1)//2)):
        extra=2*q+1 if o>=3 else 0
        return min(n-5,max(16,n-a+9,extra))
    return n-5

def more(B,X,L,W,upper,given,goal,dbg=False):
    if upper<=goal:return upper
    loss=0
    for rep in range(10):
        allow=[(goal+given+loss+1)*t-w-1 for t,w in enumerate(W,1)]
        bound=ar.gridloss(B,L,allow)
        if bound>=upper-goal:return goal
        if rep==0 or bound<=loss:
            bound=max(bound,ar.central(B,X,L,allow,upper-goal))
        if bound>=upper-goal:return goal
        if bound<=loss:break
        loss=bound
    return max(goal,upper-loss)
walnut.short_limit=fruit
walnut.ordinary_subtract=more
