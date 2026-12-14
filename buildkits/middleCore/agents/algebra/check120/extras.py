from ash8 import *
from audit17 import doubles,singles
from audit_prices import phi,A
assert __debug__
assert sum(phi[i]*A(8,i)for i in range(5,8))==22
assert singles(6)==11 and doubles(6)[0]==26
assert 36-2*(6//2)-7>=22
H,_=table9()
assert all(loss(7,-a,0)<=H[a] for a in range(1,7))
assert len(outside_pairs())==4
for n in range(80,150):
    for d in range(1,n):
        for t in (1,3,7):
            for E in (1,n//3,n-1,n):
                full=trim(n,d,0,0,0,0,t)
                assert 0<=full<=max(0,S.bnd(n,d)-2*t)
print('Ash price, four formal template pairs and trim check passed',doubles(6),[loss(7,-a,0) for a in range(1,7)])
