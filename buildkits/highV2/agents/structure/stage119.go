//go:build ignore
// Primitive-grid reserve per ordinary union width and required ordinary count.
package main

import (
    "os"
    "fmt"
    "bufio"
)
const M=119
const INF=1<<30
var P [M+1][M+1]int
func gcd(i,j int)int {for j>0{i,j=j,i%j};return i}
func ind(a bool)int{if a{return 1};return 0}
func both(l,r int)int{return (P[l][l]+P[r][r]-ind(l>0)-ind(r>0))/2+P[l][r]}
func seg(a,b int)int{return (P[a][a]+P[b][b]-2*P[a][b])/2}
func m(w int)int{return max(0,(w+1)*(w+1)/4-3)}
const lanes=7
func stage(p int)int{
 if p==0{return 0}
 if p<=3{return 1}
 if p<=7{return 2}
 if p<=11{return 3}
 if p<=15{return 4}
 if p<=23{return 5}
 return 6
}
func main(){
 out:=bufio.NewWriter(os.Stdout);defer out.Flush()
 for i:=1;i<=M;i++{for j:=1;j<=M;j++{P[i][j]=P[i-1][j]+P[i][j-1]-P[i-1][j-1]+ind(gcd(i,j)==1)}}
 var A [lanes][M*M+1]int
 for w:=3;w<=M;w++{
   for j:=range A{for i:=0;i<=m(w);i++{A[j][i]=-INF}}
   for l:=0;l<w;l++{
     b:=w-l-1
     Z:=(l+1)*(b+1)-1-ind(l>0)-ind(b>0)
     A[0][Z]=max(A[0][Z],Z-both(l,b))
     for p:=1;p+10<=b;p++{
        R:=&A[stage(p)]
        for a:=1;a<=p;a++{
          x:=seg(a-1,p-1)
          for q:=max(p,a+10);q<=b;q++{
            G:=(p-a+1)*(b-q+1)
            Y:=x+seg(q,b)+P[p-1][b]-P[p-1][q]-P[a-1][b]+P[a-1][q]
            t0:=max(0,10-q+p); short:=t0*(t0+1)/2
            for v:=p;v<=b;v++{
              Z:=G+(l+1)*(v-p+1)-ind(p==1)
              t:=max(q,v)
              J:=x+seg(q,t)+P[p-1][t]-P[p-1][q]-P[a-1][t]+P[a-1][q]
              K:=Y+both(l,v)-J
              R[min(Z-short,m(w))]=max(R[min(Z-short,m(w))],Z-K)
            }
          }
        }
     }
   }
   for a:=1;a+w<=M;a++{
      b:=a+w-1
      for p:=a;p+10<=b;p++{
         R:=&A[stage(p)]
         for q:=max(p,a+10);q<=b;q++{
            Z:=(p-a+1)*(b-q+1)
            Y:=seg(a-1,p-1)+seg(q,b)+P[p-1][b]-P[p-1][q]-P[a-1][b]+P[a-1][q]
            t0:=max(0,10-q+p); short:=t0*(t0+1)/2
            R[min(Z-short,m(w))]=max(R[min(Z-short,m(w))],Z-Y)
         }
      }
   }
   p0:=m(w)
   for j:=range A{
       R:=&A[j]
       for i:=p0-1;i>=0;i--{R[i]=max(R[i],R[i+1])}
       fmt.Fprint(out,j," ",w)
       for i:=0;i<=p0;i++{fmt.Fprint(out," ",R[i])}
       fmt.Fprintln(out)
   }
 }
}
