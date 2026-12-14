#include "color422.hpp"
#include "turn422.hpp"
static int N,A,T,L,R,P,Z,E,Q,H;
static W central,first,last;
static Price m[64][64];
static int keep(int*a,int w,int x){
  if(x<=a[w-1])return 0;
  int i=w-1;
  while(i>0&&a[i-1]<x){a[i]=a[i-1];--i;}a[i]=x;
  return 1;
}
static int paid(int*s,int n,int w,W mask,W must){
  int b[8]={},top=-1,sum=0;
  for(W t=mask;t;t&=t-1){
    int i=low(t),v=s[i];
    keep(b,w,v);
    if(bit(i)&must)top=mx(top,v);
  }
  for(int i=0;i<w;i++)sum+=b[i];
  return sum-mx(0,b[w-1]-mx(0,top));
}
static int list(int*s,int w,W mask,W old){
  int val=paid(s,N,w,mask,old&central?mask:central);
  if(!(old&first))val=mn(val,paid(s,N,w,mask,first));
  if(!(old&last))val=mn(val,paid(s,N,w,mask,last));
  return val;
}
// A twin block A meets the two witnesses A+D, A+E and has an avoider V.
static int check(int r,int diagnostics[2]){
 int d=5-r;
 int star[64][64]={},off[64][64]={},row[2][64]={};
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y){
    for(int i=0;i<r;i++)for(int j=0;j<5;j++)star[x][y]+=m[x][y].fee(i+j);
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)off[x][y]+=m[x][y].fee(r+i+j);
 }
 for(int x=0;x<N;x++){
   row[0][x]=paid(off[x],N,d,less(N)^bit(x),central);
   row[1][x]=paid(off[x],N,d,less(N)^bit(x),less(N));
 }
 int best=0;
 for(int a=0;a<N;a++)for(int g=1;a+(r-1)*g<N;g++){
   W A=ray[g][r]<<a,U=less(N)^A;int score[64]={};
   int mode=!!(A&central);
   for(W t=U;t;t&=t-1){
     int y=low(t);
     score[y]=star[a][y]+star[a+g][y]+(r==3?star[a+2*g][y]:0);
   }
   int firsthit=list(score,5,U,0)/(5*r);
   int second=paid(row[mode],N,2*d,U,mode?U:central)/(2*d*d);
   if(firsthit+second>best){
      best=firsthit+second;diagnostics[0]=firsthit;diagnostics[1]=second;
   }
 }
 return best;
}
extern "C" int soft430(int n,int h,int p,int a,int t,int z,int e,int q,int *tax,int*o){
    N=n;H=h;P=p;A=a;T=t;L=P-a+1;R=P+t-1;Z=z;E=e;Q=q;
    first=less(P+1);last=less(N)^less(P);
    bool whole=!a&&!t;
    central=less(N);
    init(n);color422::setup(P,L,R,Z,E,6);
    if(whole){
       for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)m[x][y]=m[y][x]={n-4+tax[y-x],1000,1000};
    }else{
       for(int i=1;i<=A;i++){
          int j=e/i+1;
          if(j<=T&&(A-i+1)*(T-j+1)<=z)j=q/i+1;
          if(j<=T&&i+j-1<pop(central))central=less(P+j)^less(P-i+1);
       }
       matrix(m,n,P,L,R,z,e,6,tax);
    }
    int c=color422::cap(n,L,R,P,Z,Q,6);
    int a2=check(2,o+6),a3=check(3,o+8);
    int raw=mx(a2+2*(n-1),a3+2*(n-2));
    o[0]=a2;o[1]=a3;o[2]=c;o[3]=color422::cls.count;o[4]=pop(central);
    return (raw+c)/2;
}
