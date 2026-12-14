//go:build ignore
// Direct upper tables on the cost of active steps in an aligned grid.
package main

import (
  "os"
  "fmt"
  "bufio"
)
const M = 118
var P [M+1][M+1]int
func gcd(i,j int)int { for j>0{i,j=j,i%j};return i }
func ind(a bool)int{if a{return 1};return 0}
func both(l,r int)int{return (P[l][l]+P[r][r]-ind(l>0)-ind(r>0))/2+P[l][r]}
func seg(a,b int)int{return (P[a][a]+P[b][b]-2*P[a][b])/2}
type Profiles [M+1][M+1][M+2]int
func mixed(t *Profiles,u int,w int) {
 for p:=1;p<=w;p++{
   var thru [M+1]int
   for v:=p;v<=w;v++{
      x:=-100*w*w
      for l:=0;l+v<=w;l++ {
          x=max(x,u*((l+1)*(v-p+1)-ind(p==1))-100*both(l,v))
      }
      thru[v]=x
   }
   prefix:=-100*w*w
   for q:=p;q<=w;q++{
     g:=q-p+1
     prefix=max(prefix,thru[q])
     for a:=1;a<=p;a++{
        first:=seg(a-1,p-1)
        sum:=max(0,prefix+100*first)
        for b:=q;b<=w;b++{
           active:=first+seg(q,b)+P[p-1][b]-P[p-1][q]-P[a-1][b]+P[a-1][q]
           sum=max(sum,thru[b]+100*active)
           x:=u*(p-a+1)*(b-q+1)-100*active+sum
           upper:=min(q-a+1,b-p+1)
           t[b][g][upper]=max(t[b][g][upper],x)
        }
     }
   }
 }
 for b:=1;b<=w;b++{
   for g:=1;g<=b;g++{
      for h:=b;h>=1;h-- {
        t[b][g][h]=max(t[b][g][h],t[b][g][h+1],t[b-1][g][h])
      }
   }
 }
}
func main(){
 out:=bufio.NewWriter(os.Stdout)
 defer out.Flush()
 for i:=1;i<=M;i++{for j:=1;j<=M;j++{
     P[i][j]=P[i-1][j]+P[i][j-1]-P[i-1][j-1]+ind(gcd(i,j)==1)
 }}
 for _,u:=range []int{110,111,112,113,114,115,116,117,118,119,120,121,122,123,124,125}{
   var free,forced [M+1]int
   for w:=0;w<=M;w++{
     if w>0{free[w]=free[w-1];forced[w]=forced[w-1]}
     for j:=0;j<=w;j++{
       r:=w-j
       free[w]=max(free[w],u*((j+1)*(r+1)-1-ind(j>0)-ind(r>0))-100*both(j,r))
       forced[w]=max(forced[w],u*((j+1)*r-1)-100*both(j,r))
     }
   }
   start:=1
   for _,top:=range []int{16,20,24,28,32,36,40,44,49,55,60,78,83,88,93,98,103,108,113,M}{
     var t Profiles
     if top<11{continue}
     mixed(&t,u,top)
     for w:=start;w<=top;w++{
       fmt.Fprint(out,u," ",w," ",free[w]," ",forced[w])
       for h:=11;h<=min(w,75);h++{
          best:=0
          for g:=1;g<=w;g++{
             l:=max(0,h-g)
             best=max(best,t[w][g][h]-(u-100)*l*(l+1)/2)
          }
          fmt.Fprint(out," ",best)
       }
       fmt.Fprintln(out)
     }
     start=top+1
   }
 }
}
