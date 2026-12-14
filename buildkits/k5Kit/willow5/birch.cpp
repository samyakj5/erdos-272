#include "color422.hpp"
#include "turn422.hpp"
static inline int choose(int *a,int w,int x){
  if(x<=a[w-1])return 0;
  int i=w-1;
  while(i>0&&a[i-1]<x){a[i]=a[i-1];--i;}a[i]=x;
  return 1;
}
// Each ordered set of partners can be taken in any order. Averaging
// over all its orders preserves the decrement for earlier exclusions.
static int hits(Price *m,int n,int w,int extra,int avoid){
  if(!w)return 0;
  int a[16]={};
  for(int x=0;x<n;x++)if(x!=avoid){
    int score=0;for(int j=0;j<w;j++)score+=m[x].fee(extra+j);
    choose(a,w,score);
  }
  int v=0;for(int j=0;j<w;j++)v+=a[j];return v/w;
}
static int box(Price m[64][64],int n,int v,int w,int cap){
 // Joint first-hit classes for v x w batches, not excluding common points yet if requested.
 int out=0;
 if(!v)return 0;
 if(v==1){for(int x=0;x<n;x++)out=mx(out,hits(m[x],n,w,cap,x));return out;}
 if(v>=2&&v<=6){
   // Sum each pair of row sums. This bounds the general v by twice
   // the desired sum after a factor v-1. Average over all v! w! orders.
   int f[64][64];
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
     int r=0;for(int i=0;i<v;i++)for(int j=0;j<w;j++)r+=m[x][y].fee(cap+i+j);
     f[x][y]=f[y][x]=r;
   }
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
     int b[16]={};
     for(int u=0;u<n;u++)if(u!=x&&u!=y)choose(b,w,f[x][u]+f[y][u]);
     int r=0;for(int j=0;j<w;j++)r+=b[j];out=mx(out,r);
   }
   return out/(2*w);
 }
 return 100000;
}


extern "C" int remix(int rounds){
 using namespace color422;
 static W rows[Classes::Max];
 int best=cls.size;
 for(int pass=1;pass<=rounds;pass++){
    int a=0;
    for(int k=cls.size-1;k>=0;k--)for(int j=cls.head[k];j>=0;j=cls.back[j])rows[a++]=cls.vertex[j];
    if(a!=cls.count)__builtin_trap();
    cls.size=cls.count=cls.price=0;
    for(int u=0;u<a;u++)cls.add(rows[u],1);
    best=::mn(best,cls.size);
 }
 return best;
}
#include "project5.hpp"
extern "C" int birch(int n,int k,int p,int a,int t,int z,int e,int q,int*tax,int*out,int rounds){
 const int L=p+1-a,R=p+t-1;init(n);color422::setup(p,L,R,z,e,k);
 Price m[64][64];
 if(a&&t)matrix(m,n,p,L,R,z,e,k,tax);
 else for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)m[x][y]=m[y][x]={n-k+2+tax[y-x],1000,1000};
 if(k!=5||n>49||n<25)__builtin_trap();
 willow5::set(m,n,p,a,t,z,e,q);
 int cap=color422::cap(n,L,R,p,z,q,k);
 int mstar[7][7]={},charge[7]={};
 for(int i=0;i<k;i++){
    for(int v=1;v<=k;v++)for(int x=0;x<n;x++)mstar[i][v]=mx(mstar[i][v],hits(m[x],n,v,i,x));
    for(int v=2;v<=k;v++)mstar[i][v]=mx(mstar[i][v],mstar[i][v-1]);
    charge[i+1]=charge[i]+mstar[i][k];
 }
 auto duel=[&](int u,int w,int first)->int{
    int total=0;
    for(int j=first;j<u;j++)total=mx(total,charge[j]+box(m,n,u-j,w-j,j));
    return total;
 };
 int many=charge[2]+box(m,n,2,2,2);
 for(int b=1;b<=2;b++){
     int total=charge[b]+box(m,n,1,1,3);
     for(int i=b;i<3;i++)total+=mstar[i][k-b];
     many=mx(many,total);
 }
 int part=0;
 for(int b=2;b<=3;b++)for(int j=1;j<b;j++){
    int price=charge[j]+box(m,n,k-b,k-b,b);
    for(int u=j;u<b;u++)price+=mstar[u][k-j];
    part=mx(part,price);
 }
 out[11]=part;
 out[0]=rounds?remix(rounds):cap;
 out[1]=duel(2,k,1);out[2]=duel(3,k,1);out[3]=duel(4,k,1);out[4]=many;
 out[5]=duel(5,k,k==5?2:1);
 out[6]=duel(4,4,2);out[8]=charge[2]+box(m,n,2,2,2);out[9]=charge[2]+box(m,n,1,2,2);out[10]=charge[2]+box(m,n,1,1,2);
 willow5::finish(out);
 out[7]=color422::cls.count;
 return 1;
}
namespace trace5 {
using color422::setup;using color422::eligible;using color422::cls;
static int cnt;
static W a1[5000],a2[5000];
static int arms(int l,int r,W*a){
 int i=0;a[i++]=0;
 for(int x=l;x<=r;x++){
   a[i++]=bit(x);
   for(int d=1;x+d<=r;d++){
      W m=bit(x);
      for(int y=x+d;y<=r;y+=d){
          if(i>=5000)__builtin_trap();
          a[i++]=m|=bit(y);
      }
   }
 }
 return i;
}
extern "C" int asptrace(int n,int p,int l,int r,int z,int e,int q,int s,int target,int*out){
 setup(p,l,r,z,e,s);
 int u=arms(l,p,a1),v=arms(p,r,a2);
 W rest=less(l)|(less(n)^less(r+1));
 W P=bit(p);
 W reaches=less(p+1);
 cls.size=cls.price=cls.count=0;
 int base=0;
 int bucket[64][2][5000],w[64][2]={};
 for(int j=0;j<v;j++){
     int f=__builtin_popcountll(a2[j]&~P),g=!!(a2[j]&P);
     bucket[f][g][w[f][g]++]=j;
 }

 for(int len=0;len<=n;len++){
   if(len+__builtin_popcountll(rest)<s)continue;
   for(int i=0;i<u;i++){
      int rem=len-__builtin_popcountll(a1[i]),present=!!(a1[i]&P);
      if(rem<0)continue;
      for(int h=0;h<w[rem][present];h++){
      int j=bucket[rem][present][h];
      W x=a1[i],y=a2[j];
      if((x^y)&P)continue;
      W t=x|y;
      if(__builtin_popcountll(t)!=len||!eligible(t,p,l,r,z,q,false))continue;
      base++;
      for(W b=rest;;b=(b-1)&rest){
         W w=t|b;
         if(__builtin_popcountll(w)>=s&&(w&reaches)&&(w&~less(p))){
           if(!ap(w)||high(w)-low(w)+1>__builtin_popcountll(w)){
             cls.add(w,1);
             if(cls.size>target||cls.count>=100000){out[0]=base;out[1]=cls.count;return target+1;}
           }
         }
         if(!b)break;
      }
   }}
 }
 out[0]=base;out[1]=cls.count;
 return cls.price;
}

}

