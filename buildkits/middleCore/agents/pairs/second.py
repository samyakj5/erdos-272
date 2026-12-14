from tworoot import *
def second(n,k,verbose=False):
  q=prices(k)[0]
  J=goal(n)-M(n)-(n-2)
  assert q>=bnd(n,2)-2
  delta,rho=gapcost(n,k,q)[k]
  D=m(n)
  worst=-100000
  while D>=0:
    p=budget(n,D)
    b=extra(n,k,D,q)
    new=(p+b-rho)//q-J-1
    worst=max(worst,new-D)
    if verbose:
        print("n,k,D,q,new,gap=",n,k,D,q,new,new-D,"J,delta,rho/q,budget/q,extra/q,one_labels,charges/q",J,delta,rho//q,p//q,b//q,one_label(n,k,D),charges12(n,k,D)//q)
    if new>=D:break
    D=new
  return worst
if __name__=='__main__':
  second(300,16,True)
  for n in (150,180,200,250,270,300,320,350,370,400):
    print(n,[(k,second(n,k)) for k in range(13,22) if prices(k)[0]>=bnd(n,2)-2])
