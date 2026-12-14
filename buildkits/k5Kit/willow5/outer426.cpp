#include "color426.hpp"
using namespace color426;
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
extern "C" int outer426(int n,int p,int l,int r,int z,int e,int q,int s,int M,int J,int depth,int target,int*out){
 setup(p,l,r,z,e,J);
 int u=arms(l,p,a1),v=arms(p,r,a2);
 W rest=less(l)|(less(n)^less(r+1));
 W P=bit(p);
 W reaches=less(p+1);
 cls.size=cls.price=cls.count=0;
 int base=0;
 int ext=__builtin_popcountll(rest);
 W join[512]={};int cc=1;
 for(W b=rest;b;b&=b-1){
    if(depth>=2)join[cc++]=bit(low(b));
    if(depth>=3)for(W c=b&(b-1);c;c&=c-1)join[cc++]=bit(low(b))|bit(low(c));
 }
 for(int d=2;(M-1)*d<n;d++)for(int a=0;a+(M-1)*d<n;a++){
    W core=0;
    for(int b=a;b<n;b+=d){
        core|=bit(b);
        if(b-a<(M-1)*d||!eligible(core,p,l,r,z,q,true))continue;
        cls.add(core,1);cls.add(core,1);
    }
 }

 int bucket[64][2][5000],w[64][2]={};
 for(int j=0;j<v;j++){
     int f=__builtin_popcountll(a2[j]&~P),g=!!(a2[j]&P);
     bucket[f][g][w[f][g]++]=j;
 }

 for(int len=0;len<=n;len++){
   if(len+depth-1<s)continue;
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
      for(int idx=0;idx<cc;idx++){
         W b=join[idx],w=t|b;
         if(__builtin_popcountll(w)>=s&&(w&reaches)&&(w&~less(p))){
           if(!ap(w)){
             cls.add(w,1);cls.add(w,1);
             if(cls.size>target||cls.count>=100000){out[0]=base;out[1]=cls.count;return target+1;}
           }
         }

      }
   }}
 }
 // Complete only one-label rows with depth exterior hits.
 for(int d=1;(s-2)*d<n;d++)for(int a=0;a+(s-2)*d<n;a++){
    W core=0;
    for(int b=a;b<n;b+=d){
        core|=bit(b);if(b-a<(s-2)*d)continue;
        int occ=__builtin_popcountll(core&rest);
        if(occ<depth-1||occ>depth)continue;
        W allowed=less(n)&~core;
        if(a>=d)allowed&=~bit(a-d);
        if(b+d<n)allowed&=~bit(b+d);
        if(occ==depth-1)allowed&=rest;else allowed&=~rest;
        for(W v=allowed;v;v&=v-1){
            W u=core|bit(low(v));
            if(!eligible(u,p,l,r,z,q,true))continue;
            cls.add(u,1);
            if(cls.size>target||cls.count>=150000){out[0]=base;out[1]=cls.count;return target+1;}
        }
    }
 }
 out[0]=base;out[1]=cls.count;
 return cls.price;
}
