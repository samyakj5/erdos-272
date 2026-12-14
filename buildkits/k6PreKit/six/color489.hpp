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
  if(L>R)return;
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
struct Classes{
 static constexpr int Max=450000;
 W vertex[Max];int back[Max],head[Max];
 int count,price,size;
 // The first three vertices in a class are stored transposed,
 // allowing simultaneous tests of classes whose representative
 // meets v in exactly one or two positions.
 static constexpr int Words=32,Levels=3;
 W cols[Words][Levels][64];int fill[Words*64];
 inline int locate(W v){
   int w=0;
   for(;w<Words&&64*w<size;w++){
      W candidates=size-64*w>=64?~W(0):less(size-64*w);
      for(int l=0;l<Levels&&candidates;l++){
         W a=0,b=0,c=0;
         for(W s=v;s;s&=s-1){
            W r=cols[w][l][low(s)];c|=b&r;b|=a&r;a|=r;
         }
         candidates&=~(a&~c);
      }
      while(candidates){
         int j=w*64+low(candidates);
         int u=head[j];
         while(u>=0&&!ap(vertex[u]&v))u=back[u];
         if(u<0)return j;
         candidates&=candidates-1;
      }
   }
   for(int j=Words*64;j<size;j++){
      int u=head[j];while(u>=0&&!ap(vertex[u]&v))u=back[u];
      if(u<0)return j;
   }
   return size;
 }
 inline void add(W v,int w){
    if(count==Max)__builtin_trap();
    int j=locate(v);
    if(j==size){
       if(j<Words*64){
          if(j%64==0)for(int h=0;h<Levels;h++)for(int i=0;i<64;i++)cols[j/64][h][i]=0;
          fill[j]=0;
       }
       head[j]=-1;size++;price+=w;
    }
    if(j<Words*64&&fill[j]<Levels){
       W *q=cols[j/64][fill[j]++];
       for(W s=v;s;s&=s-1)q[low(s)]|=bit(j%64);
    }
    back[count]=head[j];head[j]=count;vertex[count++]=v;
 }
};
static Classes cls;
static int cap(int n,int L,int R,int P,int Z,int Q,int K,int M=0,bool pivot=true){
 if(!M)M=K;
 if(n<5||n>60||K<4||M<3||P<0||P>=n||Z<0||Q<0||(L<=R&&(P<L||P>R||L<0||R>=n)))__builtin_trap();
 cls.count=cls.price=cls.size=0;
 for(int layer=0;layer<=1;layer++){
    int need=layer?K-1:M;
    for(int d=2-layer;d*(need-1)<n;d++)for(int a=0;a+(need-1)*d<n;a++){
       W m=0;
       for(int b=a;b<n;b+=d){
          m|=bit(b);
          if(b-a<(need-1)*d)continue;
          if(!layer){
             if(eligible(m,P,L,R,Z,Q,pivot)){cls.add(m,1);cls.add(m,1);}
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
             if(eligible(v,P,L,R,Z,Q,pivot))cls.add(v,1);
          }
       }
    }
 }
 return cls.price;
}
}
