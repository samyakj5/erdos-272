from colorsample import *
def stepdiff(s):
 low=s&-s
 high=1<<(s.bit_length()-1)
 return {s,s^low,s^high,s^low^high}
def jump(x,d,e):return stepdiff(seq(x,d,e//d+1))
def J(i):return jump(i,1,8)|jump(i,2,8)
def K(i):return jump(i,1,10)|jump(i,2,10)
def L():return jump(1,2,12)|jump(1,3,12)
def calc(H):
 A=[s for s in range(1,1<<n) if s.bit_count()>=2 and all(ok(s,h) for h in H)]
 return len(A),chrom(A)
if __name__=='__main__':
 for rows in [J(1),J(2),J(3),K(1),K(2),L()]: print(' '.join(map(name,rows)),calc(rows))
