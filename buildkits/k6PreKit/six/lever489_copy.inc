#include "color489.hpp"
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
#include "stacks487.hpp"
extern "C" int cumin53(int n,int k,int p,int a,int t,int z,int e,int q,int*tax,int*out,int rounds){
 const int L=p+1-a,R=p+t-1;init(n);color422::setup(p,L,R,z,e,k);
 static Price m[64][64]; memo::stamp(n,p,a,t,z,e,q);
 if(a&&t)matrix(m,n,p,L,R,z,e,k,tax);
 else for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)m[x][y]=m[y][x]={n-k+2+tax[y-x],1000,1000};
 int cap=color422::cap(n,L,R,p,z,q,k);
 if(k!=6||n<35||n>53)__builtin_trap();
 local487::start(m,n,p,a,t,z,e,q,tax);
 auto &mstar=local487::sr;
 int charge[7]={};
 for(int i=0;i<k;i++)charge[i+1]=charge[i]+mstar[i][k];
 int storage[7][7][7]={};
 auto tail=[&](int u,int v,int j)->int{
   int &ret=storage[u][v][j];
   if(ret)return ret;
   int best=box(m,n,u,v,j);
   if(u!=v)best=mn(best,box(m,n,v,u,j));
   for(int iter=0;iter<2;iter++){
      int val=0;
      for(int i=0;i<u;i++)val+=mstar[i+j][v];
      best=mn(best,val);
      int tmp=v;v=u;u=tmp;
   }
   return ret=best;
 };
 auto duel=[&](int u,int w,int first,int upto)->int{
    int total=0;
    for(int j=first;j<=upto;j++)total=mx(total,charge[j]+tail(u-j,w-j,j));
    return total;
 };
 auto part=[&](int u,int b)->int{
    int result=0;
    for(int j=1;j<b;j++){
       int price=charge[j]+tail(u-b,u-b,b);
       for(int v=j;v<b;v++)price+=mstar[v][k-j];
       result=mx(result,price);
    }
    return result;
 };
 out[0]=rounds?remix(rounds):cap;
 out[1]=mstar[0][6];
 out[2]=duel(4,6,1,2);
 out[3]=mx(duel(4,4,2,3),duel(4,5,2,3));
 out[4]=mx(local487::meet1(tail(4,5,1)),duel(5,6,2,3));
 out[5]=duel(5,5,2,3);
 out[6]=duel(5,5,4,4);
 out[7]=part(5,4);
 for(int b=2;b<=5;b++)out[6+b]=part(6,b);
 out[8]=mn(out[8],local487::meet2(tail(4,4,2)));
 out[12]=color422::cls.count;
 out[13]=duel(2,6,1,1);
 out[14]=duel(3,6,1,2);
 return 1;
}
