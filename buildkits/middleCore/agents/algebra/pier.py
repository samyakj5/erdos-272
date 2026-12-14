"""Use an extreme interval seeing two terms of a five-term support."""
from shelf import *
def seen(B,X):
    x,y=full_progress(B,X)
    n=B.N;o=X.G.hi;q=X.mid;a=min(X.A,X.T)
    if n-o>=3*((n-1)//4)and a>2*((o-1)//2)and a>q+2*((o-1)//3):
        y=min(y,max(16,2*q+1,n-a+9))
    return x,y
poppy.progress=seen
