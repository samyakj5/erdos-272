// Deficits at rates 14, 15 and 16 by coloring geometry-admissible exceptional sets.
#include "triaudit16.cpp"
#include "color422.hpp"
namespace tririse{
using namespace color422;
constexpr int M=450000;
static W bits[M],primitive[200000];
static int loss[M],isone[M],first[M],prev[M],nrows,nprim,stats[30];
static void init(){
 if(nprim)return;
 nprim=triaudit::audit6(primitive,stats);
 for(int i=0;i<nprim;i++)if((triaudit::cat[i]?10:16)-triaudit::miss[i]>6)__builtin_trap();
 if(stats[29]!=16||nprim!=5482)__builtin_trap();
}
static bool setuprows(int n,int p,int a,int t,int z,int e,int q,int Q){
 init();
 int l=p+1-a,r=p+t-1;
 setup(p,l,r,z,e,6);
 nrows=0;
 for(int i=0;i<nprim;i++){
    W u=triaudit::missing[i];int d=high(u),one=triaudit::cat[i],c=triaudit::miss[i];
    if(!one&&c>=Q)continue;
    for(int k=1;k*d<n;k++){
       W b=0;for(W h=u;h;h&=h-1)b|=bit(low(h)*k);
       for(int g=mx(0,p-d*k);g<=p&&g+d*k<n;g++){
          W x=b<<g;
          if(a&&!eligible(x,p,l,r,z,q,true))continue;
          if(nrows>=M)return false;
          bits[nrows]=x;loss[nrows]=c;isone[nrows]=one;nrows++;
       }
    }
 }
 return true;
}
static int cap(int Q,int U){
 int nc=0,amount=0;
 for(int L=6;L>=1;L--)for(int i=0;i<nrows;i++){
   int w=(isone[i]?U:Q)-loss[i];if(w!=L)continue;
   int h=0;
   for(;h<nc;h++){
      int j=first[h];
      while(j>=0&&!ap(bits[i]&bits[j]))j=prev[j];
      if(j<0)break;
   }
   if(h==nc){amount+=L;first[nc++]=-1;}
   prev[i]=first[h];first[h]=i;
 }
 return amount;
}
extern "C" int rise6(int n,int p,int a,int t,int z,int e,int q,int Q,int *out){
 if(!setuprows(n,p,a,t,z,e,q,Q))return -1;
 for(int P=14;P<=Q;P++)for(int u=8;u<=10;u++)out[(P-14)*3+u-8]=cap(P,u);
 return nrows;
}
}
