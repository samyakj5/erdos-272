// Weighted clique cover of potential regular members and single-label exceptions.
// Positions 0..n-1. J=[L,R] (L>R means empty), common hull pivot P if pivot=true.
// Z bounds uncovered endpoint cells, Q bounds all missing cells including Z.
// K is minimum size of crooked rows being paid at threshold 2. M for nonordinary
// regular rows defaults to K. Process only one trial at a time.
namespace color422 {
using W=unsigned long long;
static inline W bit(int a){return W(1)<<a;}
static inline W less(int a){return bit(a)-1;}
static inline int low(W q){return __builtin_ctzll(q);}
static inline int high(W q){return 63-__builtin_clzll(q);}
static inline int mn(int a,int b){return a<b?a:b;}
static inline int mx(int a,int b){return a>b?a:b;}
static inline bool ap(W q){
 if(!q)return false;q>>=low(q);
 return q==1||!((q-1)&~(q<<low(q-1)));
}
static int demand[64][64],open[64][64],supply;
static void setup(int P,int L,int R,int Z,int E,int K){
  supply=Z;
  if(L>R){demand[0][0]=0;return;}
  int A=P-L+1,T=R-P+1,fixed=0;
  for(int i=0;i<A;i++)for(int j=0;j<T;j++){
     if((i==0||j==0||(A-i)*(T-j)>Z)&&i+j+1<K)fixed++;
  }
  for(int i=0;i<=A;i++){
    int used=fixed;
    for(int j=0;j<=T;j++){
       if(j){
          int lower=mx(0,K-j);
          int n=mx(1,A-Z/(T+1-j));
          used+=mx(0,(j==1?i:mn(i,n))-lower);
       }
       demand[i][j]=used>E;
       open[i][j]=mx(0,i*j);
    }
  }
}
static inline bool eligible(W q,int P,int L,int R,int Z,int Q,bool pivot){
 if(pivot&&(high(q)<P||low(q)>P))return false;
 if(L>R)return true;
 W t=q&(less(R+1)^less(L));
 if(!t)return (P-L+1)*(R-P+1)<=Q&&!demand[P-L+1][R-P+1];
 W l=t&less(P+1),r=t&~less(P);
 int i=l?P-high(l):P-L+1,j=r?low(r)-P:R-P+1;
 int vacancy=i*j;
 if(vacancy>Q||demand[i][j])return false;
 if(ap(t))return true;
 int a=low(t);t&=t-1;int b=low(t);t&=t-1;
 int prev=L-1,area=0;
 while(t){
    int c=low(t);t&=t-1;
    if(c-b!=b-a){
        if(a>=P||c<=P)return false;
        area+=(a-prev)*(R-c+1);prev=a;
        if(area>Z||area+vacancy>Q)return false;
    }
    a=b;b=c;
 }
 return true;
}
#include "filter.hpp"
struct Classes{
 static constexpr int Max=450000;
 W vertex[Max];int back[Max],head[Max];
 int count,price,size;
 inline void add(W v,int w){
    if(count==Max)__builtin_trap();
    int j=size;
    for(int i=0;i<size && j==size;i+=64){
      W b=quick.possible(i/64,v);
      for(;b;b&=b-1){
         int l=i+low(b);
         if(l>=size)break;
         int u=head[l];
         while(u>=0&&!ap(vertex[u]&v))u=back[u];
         if(u<0){j=l;break;}
      }
    }
    quick.add(j,v,j==size);
    if(j==size){head[j]=-1;size++;price+=w;}
    back[count]=head[j];head[j]=count;vertex[count++]=v;
 }
};
static Classes cls;
static int parity,third;
static W residue[3];
struct Candidate {W v; int step; W core;};
static Candidate all[450000];
static int total;
static void emit(W v,int d,W core=0) {
   if(total==450000)__builtin_trap();
   all[total++]={v,d,core};
}
static inline void put(int j,W v) {
    if(cls.count==cls.Max)__builtin_trap();
    if(j==cls.size){cls.head[j]=-1;cls.size++;cls.price++;}
    cls.back[cls.count]=cls.head[j];cls.head[j]=cls.count;cls.vertex[cls.count++]=v;
}
// All members of a block are obtained by adding one point to the
// same progression P. Distinct members cannot use the same class.
// For each class, remove in parallel all additions that would meet
// one of the old occupants in a nonempty progression.
static inline void block(W P,W extras){
   const int stop=cls.size;
   for(int j=0;j<stop&&extras;j++){
      W left=extras;
      for(int u=cls.head[j];u>=0&&left;u=cls.back[u]){
         W H=cls.vertex[u],D=H&P;
         if(!D){left&=~H;continue;}
         if(!(D&(D-1))){left=0;break;}
         if(ap(D)){
            left&=H;
            // For an AP of at least two terms, the only AP
            // extensions are appended terms and a pair's midpoint.
            if(!left)break;
            int a=low(D),d=low(D&(D-1))-a,z=high(D);
            if(a>=d)left&=~bit(a-d);
            if(z+d<64)left&=~bit(z+d);
            if(z==a+d&&!(d&1))left&=~bit(a+d/2);
         }
         // D crooked cannot be repaired by an extra outside P.
         // A putative repairing progression retains a consecutive
         // pair in D, so its step is a multiple of the step of P.
         // An interior deletion would also be in P.
      }
      if(left){
          W x=left&-left;
          put(j,P|x);extras^=x;
      }
   }
   for(;extras;extras&=extras-1)put(cls.size,P|(extras&-extras));
}
static void paint(int a,int b,int x=-1,int h=0,int four=-1) {
   const W even=0x5555555555555555ULL;
   cls.count=cls.price=cls.size=0;
   W P=0,extras=0;
   for(int i=0;i<total;i++){
      W v=all[i].v;int d=all[i].step;
      if(x>=0&&!(v&bit(x))&&__builtin_popcountll(v)<h)continue;
      if(four==0&&d&&d%4==0)continue;
      if(four>0&&!(v&(0x1111111111111111ULL<<(four-1))))continue;
      if(a==1&&d&&d%2==0)continue;
      if(a==2&&!(v&even))continue;
      if(a==3&&!(v&~even))continue;
      if(b==1&&d&&d%3==0)continue;
      if(b>=2&&!(v&residue[b-2]))continue;
      if(d){if(P)__builtin_trap();cls.add(v,1);cls.add(v,1);}
      else {
          if(P!=all[i].core){
              if(P)block(P,extras);
              P=all[i].core;extras=0;
          }
          if(extras&(v^P))__builtin_trap();
          extras|=v^P;
      }
   }
   if(P)block(P,extras);
}
static int cap(int n,int L,int R,int P,int Z,int Q,int K,int M=0,bool pivot=true){
 if(!M)M=K;
 if(n<5||n>60||K<4||M<3||P<0||P>=n||Z<0||Q<0||(L<=R&&(P<L||P>R||L<0||R>=n)))__builtin_trap();
 cls.count=cls.price=cls.size=0;
 total=0;
 for(W &r:residue)r=0;
 for(int i=0;i<n;i++)residue[i%3]|=bit(i);
 for(int layer=0;layer<=1;layer++){
    int need=layer?K-1:M;
    for(int d=2-layer;d*(need-1)<n;d++)for(int a=0;a+(need-1)*d<n;a++){
       W m=0;
       for(int b=a;b<n;b+=d){
          m|=bit(b);
          if(b-a<(need-1)*d)continue;
          if(!layer){
             if(eligible(m,P,L,R,Z,Q,pivot))emit(m,d);
             continue;
          }
          W possible=less(n)&~m;
          if(a>=d)possible&=~bit(a-d);
          if(b+d<n)possible&=~bit(b+d);
          if(pivot){
            if(a>P)possible&=less(P+1);
            if(b<P)possible&=~less(P);
          }
          for(W q=possible;q;q&=q-1){
             W v=m|bit(low(q));
             if(eligible(v,P,L,R,Z,Q,pivot))emit(v,0,m);
          }
       }
    }
 }
 return cls.price;
}
}
