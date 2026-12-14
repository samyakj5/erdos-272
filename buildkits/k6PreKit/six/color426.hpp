// Weighted clique cover of potential regular members and single-label exceptions.
// Positions 0..n-1. J=[L,R] (L>R means empty), common hull pivot P if pivot=true.
// Z bounds uncovered endpoint cells, Q bounds all missing cells including Z.
// K is minimum size of crooked rows being paid at threshold 2. M for nonordinary
// regular rows defaults to K. Process only one trial at a time.
namespace color426 {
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
 inline void add(W v,int w){
    if(count==Max)__builtin_trap();
    int j=0;
    for(;j<size;j++){
       int u=head[j];
       while(u>=0&&vertex[u]!=v&&!ap(vertex[u]&v))u=back[u];
       if(u<0)break;
    }
    if(j==size){head[j]=-1;size++;price+=w;}
    back[count]=head[j];head[j]=count;vertex[count++]=v;
 }
};
static Classes cls;
}
