#include "color422.hpp"
using namespace color422;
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
extern "C" int trace422(int n,int p,int l,int r,int z,int e,int q,int s,int target,int*out){
 setup(p,l,r,z,e,6);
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
