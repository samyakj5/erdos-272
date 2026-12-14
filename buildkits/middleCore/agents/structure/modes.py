from frames import *
from colorsample import *
def code(s):
 return sum(1<< (int(c,16)-1)for c in s)
def parse(s):return {code(a) for a in s.split()}
N0=parse('147 678 5678 45678 345678 6789 3456789 6789a 6789ab 56789ab 7ad')
mandatory={'l':L()-set().union(*(J(j) for j in range(1,6)),*(K(j) for j in range(1,4))), 'n':N0}
for i in range(1,6):mandatory['j'+str(i)]=J(i)-set().union(*(J(j)for j in range(1,6)if j!=i and (j-i)%2==0))
for i in range(1,4):mandatory['k'+str(i)]=K(i)-set().union(*(J(j) for j in range(1,6)if (j-i)%2==0), *(K(j) for j in range(1,4)if j!=i and (j-i)%2==0))
def present(H,m=3):return [s for s in range(1,8192) if s.bit_count()>=m and all(ok(s,t)for t in H)]
if __name__=='__main__':
 for keys in [('n',),('j1','j3'),('j1','j5'),('j3','l'),('j1','j3','j5'),('k1','k3'),('k1','l'),('k1','j1'),('k1','j3'),('k1','j5')]:
  S=set().union(*(mandatory[k] for k in keys))
  A=present(S)
  print(keys,len(A),chrom(A))
