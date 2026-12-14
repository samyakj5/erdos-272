#include "color422.hpp"
namespace clip477 {
static unsigned long long forbidden;
using W=unsigned long long;
static inline int low(W x){return __builtin_ctzll(x);}
static inline int high(W x){return 63-__builtin_clzll(x);}
static inline W bit(int x){return W(1)<<x;}
static inline W less(int x){return bit(x)-1;}
static inline int mn(int a,int b){return a<b?a:b;}
static inline int mx(int a,int b){return a>b?a:b;}
static inline int gc(int a,int b){while(b){int c=a%b;a=b;b=c;}return a<0?-a:a;}
static inline bool ap(W b){
 if(!b)return false;
 b>>=low(b);if(b==1)return true;
 const int d=low(b-1);
 // Every set bit other than the first must have its predecessor.
 return !((b-1)&~(b<<d));
}
static inline bool viable(W b,int p,int L,int R,int z,int e){

 if(high(b)<p||low(b)>p)return false;
 W left=b&less(p+1), right=b&~less(p);
 int i=left?mn(p-high(left),p-L+1):p-L+1;
 int j=right?mn(low(right)-p,R-p+1):R-p+1;
 // A cell not hitting b is absent, whether covered or not.
 if(i*j>z+e||color422::demand[i][j])return false;
 W t=b&(less(R+1)^less(L));
 if(!t)return true;
 if(ap(t))return true;
 // Each consecutive crooked triple forces a rectangle of uncovered cells.
 // Walk from left to right, adding exactly the new area at each change.
 int a=low(t);t&=t-1;int d=low(t);t&=t-1;
 int prev=L-1,area=0;
 while(t){
   int f=low(t);t&=t-1;
   if(d-a!=f-d){
     if(a>=p||f<=p)return false;
     int x=mn(p,a),y=mx(p,f);
     area+=(x-prev)*(R-y+1);
     prev=x;
     if(area>z)return false;
   }
   a=d;d=f;
 }
 return i*j+area<=e+z;
}

// joint lower bounds on the number of required positions in a pair class
static inline int pop(W x){return __builtin_popcountll(x);}
static int width(int g){
 int a[8]={},v=0;
 for(int d=1;d<=g;d++)if(g%d==0){
  int k=0,t=d;
  for(int q=2;q<=t;q++)while(t%q==0){k++;t/=q;}
  v=mx(v,++a[k]);
 }
 return v;
}
static int price[64][64][64], lastN;
struct Levy {W m;int bonus;};
static int cz[64][64],scaled[64][64][64];
static Levy charge[64][64][64],more[64][64][64];
static W ray[64][64];

struct Basis{W s,m,pm;int fee;};
static Basis basis[64][64][64];
static void spec(int n,int x,int y){
   int g=y-x,f[64]={},p[64]={},r=0;
   W div[64]={},pm=0,hits[64]={};
   for(int i=1;i<=g;i++)if(g%i==0){
      int gr=0;
      for(int j=2;j<i;j++)if(i%j==0){
          div[i]|=bit(j);if(pm&bit(j))gr++;
      }
      f[i]=gr;if(!gr&&i>1)pm|=bit(i);
      if(i>1)p[r++]=i;
   }
   for(int j=1;j<g;j++)hits[g/gc(g,j)]|=bit(x+j);
   int cnt=0;
   for(int a=0;a<(1<<r);a++){
     W s=bit(1),m=0;int fee=0;
     for(int j=0;j<r;j++)if(a&(1<<j))s|=bit(p[j]);
     bool ok=true;
     for(int j=0;j<r;j++){
        int d=p[j];
        if(s&bit(d)){
           if(div[d]&~s){ok=false;break;}
           m|=hits[d];
        }else if(f[d]>=2&&!(div[d]&~s))fee+=2;
     }
     if(!ok)continue;

     basis[x][y][cnt++]={s,m,pm,fee};
   }
   cz[x][y]=cnt;
}

// First exterior points that can still stop a finer trace.
static inline bool forced(int p,int L,int R,int z,int l,int r){
  if(l<L||r>R)return false;
  if(l>=p||r<=p)return true;
  return (l-L+1)*(R-r+1)>z;
}
static void restricts(int n,int p,int L,int R,int z,int x,int y){
   int g=y-x;
   const bool pure=forced(p,L,R,z,x,y);
   for(int i=0;i<cz[x][y];i++){
      const Basis &a=basis[x][y][i];
      W s=a.s, pm=a.pm;
      Levy A={a.m,pure?0:a.fee},B=A;int scale=3*A.bonus;
      for(W t=s;t;t&=t-1){
         int h=low(t),w=g/h;
         for(W b=pm;b;b&=b-1){
            int q=low(b),u=h*q;
            if(u>g||!(s&bit(u)))continue;
            int d=w/q;
            int l=x-w,r=y+w;
            while(l>=0&&forced(p,L,R,z,l,x+d))l-=w;
            while(r<n&&forced(p,L,R,z,y-d,r))r+=w;
            if(l>=0)A.m|=bit(l),A.bonus+=2,scale+=l>=w?6:4;
            if(r<n)A.m|=bit(r),A.bonus+=2,scale+=r+w<n?6:4;
            for(int j=0;j<2;j++,l-=w,r+=w){
               if(l>=0)B.m|=bit(l),B.bonus++;
               if(r<n)B.m|=bit(r),B.bonus++;
            }
         }
      }
      charge[x][y][i]=A;scaled[x][y][i]=scale;
      more[x][y][i]=B;
   }
}
static void init(int n){
 if(lastN==n)return;
 for(int i=1;i<n;i++)for(int j=1;(j-1)*i<n;j++)ray[i][j]=ray[i][j-1]|bit((j-1)*i);
 int wt[64];for(int i=1;i<n;i++)wt[i]=width(i);
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
   spec(n,x,y);int *v=price[x][y];v[0]=0;
   for(int t=0;t<n;t++)v[t+1]=v[t]+wt[gc(y-x,t-x)];
 }
 lastN=n;
}
static int ordinary(int n,int p,int L,int R,int z,int x,int y){
 int l=mn(p,x)-L+1,r=R-mx(p,y)+1;
 if(l<=0||r<=0||l*r<=z)return 2*n;
 int *v=price[x][y];int q=0;
 for(int i=0;i<l&&i*r<=z;i++){
    int j=x<p?mn(r-1,(z-i*r)/(l-i)):0;
    q=mx(q,v[L+i]+v[n]-v[R+1-j]);
    if(y<=p)break;
 }
 return q;
}

struct Price{
 int base,clip,top;
 int fee(int i)const{return mn(top,mn(base-i,mx(clip-i,0)));}
};
static inline int premium(int x,int y,W t,W required=0){
  int best=-100;
  for(int u=0;u<cz[x][y];u++){
     if(required&~basis[x][y][u].m)continue;
     Levy p=more[x][y][u];
     best=mx(best,p.bonus-pop(p.m|t));
  }
  return best;
}
static int gate[65][65];
static void intervals(int n,int A,int T,int z,int e){
  for(int a=0;a<=A;a++)for(int b=0;b<=T;b++)gate[a][b]=n;
  int num[65][65]={},cov[65][65]={};
  for(int w=1;w<n;w++){
    for(int i=1;i<=A;i++)for(int j=1;j<=T;j++){
      int u=mx(w-i+1,0);
      num[i][j]=num[i-1][j]+mn(j,u);
      int v=mx(0,T-z/(A-i+1));
      cov[i][j]=cov[i-1][j]+mn(mn(j,u),v);
      if(num[i][j]>e+z||cov[i][j]>e)gate[i][j]=mn(gate[i][j],w);
    }
  }
}
// Every mandatory inner interval avoiding the two anchors has a spanned hit
// or else all rows charged hit it using distinct private labels.

// A payment of weight 2 from three private labels, except for long AP cores.
static int inner(int x,int y,int n,int K,int a,int b,W obs){
  int g=y-x;
  int J=0;
  for(int d=1;d<=g;d++)if(g%d==0){
     int len=mx(K-2,1+g/d);
     int lo=mx(0,len-1-(n-1-x)/d),hi=mn(len-1-g/d,x/d);
     if(lo>hi)continue;
     W mask=(less(b+1)^less(a));
     if(pop((ray[d][len]<<(x-lo*d))&mask)<2||pop((ray[d][len]<<(x-hi*d))&mask)<2)return 1000;
     for(int s=1;s<d;s++)if(d%s==0)J++;
  }
  int best=0;
  W out=less(n)&~(less(b+1)^less(a))&~(bit(x)|bit(y));
  for(int j=0;j<cz[x][y];j++){
     Levy v=charge[x][y][j];W used=v.m|obs;
     int cost=3*v.bonus+2*(n-2-pop(used))+pop(out&~used)+2*J;
     best=mx(best,cost/3);
  }
  return best;
}

// For charges of three from two private labels, the cases |X-A_X|=1,2
// have all their private positions in the mask indexed by the ray of A_X.
static int shortmask(int n,int p,int L,int R,int z,int e,int x,int y,int K,W obs){
   W tail[64]={};
   const int g=y-x;
   W T=less(n)&~obs&~(bit(x)|bit(y));
   W center=less(R+1)^less(L);
   int maxw=0;
   for(int d=1;d<=g;d++)if(g%d==0){
      int h=g/d;
      W extra=0;
      int least=K-2;
      for(int a=x;a>=0;a-=d)for(int b=y;b<n;b+=d){
         int len=(b-a)/d+1;if(len<least)continue;
         W H=ray[d][len]<<a;if(H&forbidden)continue;
         W U=T&~H;
         if(a>=d)U&=~bit(a-d);
         if(b+d<n)U&=~bit(b+d);
         if(!U||(U&~extra)==0)continue;
         // An internal AP with four terms inside an actual ordinary member
         // cannot acquire even one private position there using two in all.
         for(int i=L,j=R+1;i<=p;i++){
            int r=R-z/(i-L+1);
            if(i==L)r=mx(r,p);
            if(r<p)continue;
            if(j<r||i==L){
                j=r;W q=less(r+1)^less(i);
                int c=pop(H&q);
                if(c>=4||(c>=3&&d%2)||(c>=2&&d%2&&d%3))U&=~q;
            }
         }
         for(int j=0;j<2;j++){
             W q=j?less(R+1)^less(p):less(p+1)^less(L);
             int c=pop(H&q);
             if(c>=4||(c>=3&&d%2)||(c>=2&&d%2&&d%3))U&=~q;
         }
         for(W q=U&~extra;q;q&=q-1){
            int u=low(q);W D=H|bit(u);
            if(len>=K-1&&viable(D,p,L,R,z,e)){extra|=bit(u);continue;}
            for(W t=U&~bit(u);t;t&=t-1)if(viable(D|bit(low(t)),p,L,R,z,e)){
               extra|=bit(u)|bit(low(t));break;
            }
         }
         if(extra==T)goto done;
      }
      done: tail[h]=extra;
   }
   int best=0;
   for(int i=0;i<cz[x][y];i++){
      W pp=0;
      for(W q=basis[x][y][i].s;q;q&=q-1)pp|=tail[low(q)];
      Levy A=charge[x][y][i];W U=T&~A.m;
      best=mx(best,(scaled[x][y][i]+2*pop(U&~more[x][y][i].m)+pop(U&pp))/3);
   }
   return best;
}
static void matrix(Price m[64][64],int n,int p,int L,int R,int z,int e,int K,int*t){
  int A=p-L+1,T=R-p+1;
  intervals(n,A,T,z,e);
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
    int g=y-x,r=R-mx(y,p)+1,l=mn(x,p)-L+1;
    restricts(n,p,L,R,z,x,y);
    int raw=n-K+2+t[g],base=raw,top=1000;
    int st=ordinary(n,p,L,R,z,x,y);
    // use the spent-label union and the separate ordinary antichain price
    W obs=0;
    if(!(g&1))obs|=bit(x+g/2);
    if(x>=g)obs|=bit(x-g);
    if(y+g<n)obs|=bit(y+g);
    if(l>0&&r>0&&(l*r>z||x>=p||y<=p)){
       int a=mn(p,x),b=mx(p,y);
       if(y<=p)a=L;else a=mn(a,L+z/r);
       if(x>=p)b=R;else b=mx(b,R-z/l);
       obs|=(less(b+1)^less(a))&~(bit(x)|bit(y));
    }
    top=mn(n-2+premium(x,y,obs),st);
    int last=T;
    for(int i=0;i<A;i++){
       int j=z/(i+1);
       if(j>=last)continue;
       last=j;
       top=mn(top,inner(x,y,n,K,L+i,R-j,obs));
    }
    if(top>n*2/3)top=mn(top,shortmask(n,p,L,R,z,e,x,y,K,obs));
    int ii=x>p?A:mn(A,p-(y<=p?y:x));
    int jj=y<p?T:mn(T,(x>=p?x:y)-p);
    if(gate[ii][jj]*2<mn(top,raw)){
      int cur=0;W bucket[130]={};
      for(int v=L;v<=R;v++)if(x!=v&&y!=v){
        int d=gc(g,v-x),a=mn(x,v),b=mx(y,v);
        W q=(ray[d][1+(b-a)/d]<<a)&~(bit(x)|bit(y));
        int f=n-2+premium(x,y,q,q&(less(y)^less(x+1)));
        if(f>=130)__builtin_trap(); if(f>=0)cur=mx(cur,f),bucket[f]|=bit(v);
      }
      W u=bit(x)|bit(y);
      for(int q=cur;q>=0;q--){
        int i=ii,j=jj;
        W a=u&less(p+1),b=u&~less(p);
        if(a)i=mn(i,p-high(a));if(b)j=mn(j,low(b)-p);
        int w=gate[i][j];
        if(w==n)break;
        top=mn(top,mx(w*2,q));
        if(q>=2*w+12)base=mn(base,q);
        u|=bucket[q];
      }
    }
    m[x][y]=m[y][x]={base,base,top};
  }
}

}
#include "color426.hpp"
using namespace color426;
static int cnt;
static W a1[5200],a2[5200];
static int arms(int l,int r,W*a){
 int i=0;a[i++]=0;
 for(int x=l;x<=r;x++){
   a[i++]=bit(x);
   for(int d=1;x+d<=r;d++){
      W m=bit(x);
      for(int y=x+d;y<=r;y+=d){
          if(i>=5200)__builtin_trap();
          a[i++]=m|=bit(y);
      }
   }
 }
 return i;
}
namespace shore {
using namespace color426;
static inline int pop(W w){return __builtin_popcountll(w);}
static inline int gcd(int a,int b){while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
constexpr int MX=160000,D=12;
static W masks[MX][2][D],record[MX];
static int total[MX][2],back[MX],head[MX],cells[64][64],nt,ns,words,tar[2],P,L,R,K,money,ceiling,issued,zone[7];
static W full,inter;
static int gate[64][64],ranked[64],companion[64][64],ord[64],tax[64];
static int prep[12][12][4096];static W possible[12][12][64];
static int NZ,NE;
static int pairfee(int i,int j,int mask){
  int x=ord[i],y=ord[j];if(x>y){int t=x;x=y;y=t;}
  int m=pop(full)-pop(mask);
  int key=prep[i][j][mask];if(key>0)return key-1;
  W block=0;for(int a=mask;a;a&=a-1)block|=bit(ord[low(a)]);
  W possibleShared=0;
  for(W t=full&~(bit(x)|bit(y)|block);t;t&=t-1){
     if(!(possible[i][j][low(t)]&block))possibleShared|=bit(low(t));
  }
  int fee=m-4+tax[y-x];
  int r=pop(possibleShared);
  if(r<4)fee=mn(fee,2*((m-2-r)/(4-r)));
  W Q=possibleShared&inter;
  W lt=Q&less(P+1),rt=Q&~less(P);
  int aa=lt?P-high(lt):P-L+1,bb=rt?low(rt)-P:R-P+1;
  fee=mn(fee,2*gate[aa][bb]);
  const int n=pop(full),g=y-x;
  W blocked=block;
  if((g&1)==0)blocked|=bit(x+g/2);
  if(x>=g)blocked|=bit(x-g);
  if(y+g<n)blocked|=bit(y+g);
  fee=mn(fee,n-2+clip477::premium(x,y,blocked));
  W bucket[128]={};int qhi=-1;
  for(W t=Q;t;t&=t-1){
      int v=low(t);
      W H=possible[i][j][v]&~(bit(x)|bit(y));
      int f=n-2+clip477::premium(x,y,blocked|H,H&(less(y)^less(x+1)));
      if(f>=128)__builtin_trap();
      if(f>=0){bucket[f]|=bit(v);qhi=mx(qhi,f);}
  }
  W pool=0;
  for(int qq=qhi;qq>=0;qq--){
      W lpos=pool&less(P+1),rpos=pool&~less(P);
      int a=lpos?P-high(lpos):P-L+1,b=rpos?low(rpos)-P:R-P+1;
      fee=mn(fee,mx(qq,2*gate[a][b]));
      pool|=bucket[qq];
      if(gate[a][b]==n)break;
  }
  if(fee*3>2*(m-2)&&pop(full&~inter)<=8){
      clip477::forbidden=block;
      fee=mn(fee,clip477::shortmask(n,P,L,R,NZ,NE,x,y,6,blocked));
  }
  prep[i][j][mask]=prep[j][i][mask]=fee+1;
  return fee;
}
static int fee(int n,int Z,int E,int Q,int mode,int*out){
  int o=0;
  for(W t=full&~inter;t;t&=t-1)ord[o++]=low(t);
  if(o>12)__builtin_trap();
  int all=(1<<o)-1;
  for(int x=0;x<n;x++)tax[x]=0;
  tax[6]=3;tax[10]=1;tax[12]=5;tax[18]=tax[30]=1;
  int A=P-L+1,T=R-P+1,shortage=0,cshort=0;
  for(int i=0;i<A;i++)for(int j=0;j<T;j++)if(i+j+1<K){
     shortage++;
     if(!i||!j||(A-i)*(T-j)>Z)cshort++;
  }
  tar[0]=Q-shortage;tar[1]=Z;
  for(int a=0;a<=A;a++)for(int b=0;b<=T;b++){
     int v=0,c=0,best=n;
     for(int w=K;w<=a+b-1;w++){
       int lo=mx(0,w-b),hi=mn(w-1,a-1);
       for(int i=lo;i<=hi;i++){
          int j=w-1-i;v++;
          if(!i||!j||(A-i)*(T-j)>Z)c++;
       }
       if(v>tar[0]||c>E-cshort){best=w;break;}
     }
     gate[a][b]=best;
  }
  int total=0,subset=0;
  for(int i=0;i<o;i++)for(int j=i+1;j<o;j++){
     int x=ord[i],y=ord[j];
     clip477::restricts(n,P,L,R,Z,x,y);
     for(int z=0;z<n;z++)if(z!=x&&z!=y){
        int d=gcd(y-x,z-x);W m=0;
        for(int k=mn(z,x);k<=mx(z,y);k+=d)m|=bit(k);
        possible[i][j][z]=possible[j][i][z]=m;
     }
     for(int a=0;a<=all;a++)prep[i][j][a]=prep[j][i][a]=0;
     total+=pairfee(i,j,0);
     subset+=pairfee(i,j,all^(1<<i)^(1<<j));
  }
  out[3]=total;out[4]=subset;
  if(mode==2){
     static int dp[4096],last[4096],single[12][4096],hit[12][4096];dp[0]=0;
     for(int i=0;i<o;i++){
        single[i][0]=0;
        for(int a=1;a<=all;a++)if(!(a&(1<<i))){
           int best=100000,idx=-1;
           for(int u=a;u;u&=u-1){
              int j=low(u),f=pairfee(i,j,all^a^(1<<i))+single[i][a^(1<<j)];
              if(f<best)best=f,idx=j;
           }
           single[i][a]=best;hit[i][a]=idx;
        }
     }
     for(int a=1;a<=all;a++){
        int best=100000,idx=-1;
        for(int t=a;t;t&=t-1){
            int i=low(t),b=a^(1<<i),f=dp[b]+single[i][b];
            if(f<best)best=f,idx=i;
        }
        dp[a]=best;last[a]=idx;
     }
     for(int a=all;a;a^=1<<last[a]){
        int i=last[a];ranked[ord[i]]=o-pop(a);
        for(int b=a^(1<<i);b;b^=1<<hit[i][b])companion[ord[i]][ord[hit[i][b]]]=o-pop(b);
     }
     return dp[all]*3;
  }
  if(mode==3)return total;
  if(mode==4)return total+2*subset;
  if(mode==5)return 2*total+subset;
  __builtin_trap();
}
static inline bool comp(int i,int j){
 if(!ap(record[i]&record[j]))return false;
 for(int k=0;k<2;k++){
    if(total[i][k]+total[j][k]<=tar[k])continue;
    int v=tar[k];
    for(int b=0;b<words;b++)v-=pop(masks[i][k][b]|masks[j][k][b]);
    if(v<0)return false;
 }
 return true;
}

constexpr int SMax=6800,ColMax=3600,Stride=(SMax+63)/64;
static W permit[SMax][Stride],seen[ColMax][Stride];
static int code[MX],uniq[SMax],ht[1<<15],size;
static bool comparable(int i,int j){
 for(int a=0;a<2;a++){
    if(total[i][a]+total[j][a]<=tar[a])continue;
    int b=tar[a];
    for(int k=0;k<words;k++)b-=pop(masks[i][a][k]|masks[j][a][k]);
    if(b<0)return false;
 }
 return true;
}
static bool collect(){
 size=0;
 for(int i=0;i<(1<<15);i++)ht[i]=0;
 for(int i=0;i<nt;i++){
   W v=0;
   for(int k=0;k<2;k++)for(int j=0;j<words;j++)v=(v^masks[i][k][j])*0x9e3779b97f4a7c15ULL;
   int idx=v>>49;
   while(ht[idx]){
     int h=uniq[ht[idx]-1];bool eq=true;
     for(int k=0;k<2;k++)for(int j=0;j<words;j++)if(masks[i][k][j]!=masks[h][k][j])eq=false;
     if(eq)break;
     idx=(idx+1)&((1<<15)-1);
   }
   if(!ht[idx]){
      if(size>=SMax)return false;
      uniq[size]=i;ht[idx]=++size;
   }
   code[i]=ht[idx]-1;
 }
 int w=(size+63)/64;
 for(int i=0;i<size;i++)for(int j=0;j<w;j++)permit[i][j]=0;
 for(int i=0;i<size;i++)for(int j=i;j<size;j++)if(comparable(uniq[i],uniq[j])){
     permit[i][j/64]|=bit(j%64);permit[j][i/64]|=bit(i%64);
 }
 return true;
}
static int tag[MX],scratch[MX],ranker[MX],sortMode;
static bool add(W x,int weight){
  if(nt>=MX||weight>issued)return false;
  issued=weight;
  int i=nt,s=0;
  for(int k=0;k<2;k++){
      for(int j=0;j<words;j++)masks[i][k][j]=0;
      total[i][k]=0;
  }
  for(int a=L;a<=P;a++)for(int b=P;b<=R;b++,s++){
      W t=x&(less(b+1)^less(a));
      if(ap(t))continue;
      for(int k=(b-a+1<K);k<=!!t;k++){
        masks[i][k][s/64]|=bit(s%64);
        if(++total[i][k]>tar[k])return true;
      }
  }
  record[i]=x;
  int pressure=total[i][0]+total[i][1];
  int scale=sortMode&3;
  if(scale==1)pressure=0;
  if(scale==2)pressure=1500-pressure;
  if(scale==3)pressure=total[i][1];
  tag[i]=(6-weight)*1536+pressure;
  nt++;return true;
}
static int given_q, span[MX][7],*table;
static bool order(){
 static int bins[11000];
 for(int i=0;i<11000;i++)bins[i]=0;
 for(int i=0;i<nt;i++)bins[tag[i]]++;
 int c=0;
 for(int i=0;i<11000;i++){
   int z=bins[i];bins[i]=c;c+=z;
 }
 for(int i=0;i<nt;i++)ranker[bins[tag[i]]++]=i;

 bool ready=nt>=500&&collect();
 int w=(size+63)/64;
 for(int h=0;h<nt;h++){
   int i=ranker[h],j=0,weight=6-tag[i]/1536;
   if(ready&&ns>=ColMax)ready=false;
   if(ready){
      W *allowed=permit[code[i]];
      int slot=code[i]/64;
      W flag=bit(code[i]%64);
      for(;j<ns;j++){
         if(!(seen[j][slot]&flag))break;
         int b=head[j];
         while(b>=0&&(!(allowed[code[b]/64]&bit(code[b]%64))||!ap(record[i]&record[b])))b=back[b];
         if(b<0)break;
      }
      if(j==ns)for(int k=0;k<w;k++)seen[j][k]=allowed[k];
      else for(int k=0;k<w;k++)seen[j][k]|=allowed[k];
   }else{
      for(;j<ns;j++){
        int b=head[j];while(b>=0&&!comp(i,b))b=back[b];if(b<0)break;
      }
   }
   if(j==ns){
      for(int r=1;r<=6;r++)span[ns][r]=given_q+1;
      head[ns++]=-1;money+=weight;zone[weight]++;
      if(money>ceiling)return false;
   }
   int req=given_q-tar[0]+total[i][0];
   W lt=record[i]&(less(P+1)^less(L)),rt=record[i]&(less(R+1)^less(P));
   int a=lt?P-high(lt):P-L+1,b=rt?low(rt)-P:R-P+1;
   req=mx(req,total[i][1]+a*b);
   for(int r=1;r<=weight;r++)span[j][r]=mn(span[j][r],req);
   back[i]=head[j];head[j]=i;
 }
 int freq[801]={};for(int j=0;j<ns;j++)for(int r=1;r<=6;r++)freq[span[j][r]]++;
 int val=0;for(int u=0;u<=given_q;u++)table[u]=(val+=freq[u]);
 if(val>money)__builtin_trap();
 return true;
}
static bool one(int ext,int inside,int scale,int mode){
 int n=pop(full);
 W rest=full&~inter;
 for(int d=1;4*d<n;d++)for(int a=0;a+4*d<n;a++){
    W core=0;
    for(int b=a;b<n;b+=d){
       core|=bit(b);if(b-a<4*d)continue;
       W hits=core&rest;
       int occ=pop(hits);
       if(mode==2?occ<2:occ!=ext-1+inside)continue;
       W possible=full&~core;
       if(a>=d)possible&=~bit(a-d);
       if(b+d<n)possible&=~bit(b+d);
       if(mode!=2)possible&=inside?inter:rest;
       else{
          int x=low(hits),k=100;
          for(W u=hits;u;u&=u-1)if(ranked[low(u)]<ranked[x])x=low(u);
          for(W u=hits^bit(x);u;u&=u-1)k=mn(k,companion[x][low(u)]);
          for(W u=possible&rest;u;u&=u-1)
             if(ranked[low(u)]<ranked[x]||companion[x][low(u)]<k)possible&=~bit(low(u));
       }
       for(W u=possible;u;u&=u-1){
          W x=core|bit(low(u));
          if(eligible(x,P,L,R,supply,tar[1]+tar[0]+15,true)&&!add(x,scale))return false;
       }
    }
 }
 return true;
}
static int solve(int n,int p,int l,int r,int z,int e,int q,int M,int J,int mode,int target,int*out){
 L=l;P=p;R=r;K=J;
 full=less(n);inter=less(r+1)^less(l);
 setup(p,l,r,z,e,J);color422::setup(p,l,r,z,e,J);NZ=z;NE=e;clip477::init(n);
 int arm1=arms(l,p,a1),arm2=arms(p,r,a2);
 W rest=full&~inter,pbit=bit(p),reaches=less(p+1);
 words=((P-L+1)*(R-P+1)+63)/64;
 if(words>D)__builtin_trap();
 ns=nt=money=0;issued=6;
 for(int i=0;i<7;i++)zone[i]=0;
 int baseline=fee(n,z,e,q,mode,out);out[2]=baseline;
 if(tar[0]<0)return 0;
 ceiling=target*6+5-baseline;
 if(ceiling<0)return target+1;
 for(int d=2;(M-1)*d<n;d++)for(int a=0;a+(M-1)*d<n;a++){
    W core=0;
    for(int b=a;b<n;b+=d){
        core|=bit(b);
        if(b-a<(M-1)*d||!eligible(core,p,l,r,z,q,true))continue;
        if(!add(core,6))return target+1;
    }
 }
 static int bucket[64][2][5200];int w[64][2]={};
 for(int j=0;j<arm2;j++){
    int f=pop(a2[j]&~pbit),g=!!(a2[j]&pbit);
    bucket[f][g][w[f][g]++]=j;
 }
 W join[512]={};int cc=1;
 for(W b=rest;b;b&=b-1)join[cc++]=bit(low(b));
 int stop=cc;
 if(mode==3)for(W b=rest;b;b&=b-1)for(W c=b&(b-1);c;c&=c-1)join[cc++]=bit(low(b))|bit(low(c));
 for(int pass=0;pass<=(mode==3);pass++){
   int v=pass?4:6,emax=pass?2:1;
   if(pass&&!one(2,1,5,mode))return target+1;
   for(int len=6-emax;len<=n;len++)for(int i=0;i<arm1;i++){
      int rem=len-pop(a1[i]),present=!!(a1[i]&pbit);
      if(rem<0)continue;
      for(int h=0;h<w[rem][present];h++){
         int j=bucket[rem][present][h];
         W t=a1[i]|a2[j];
         if(pop(t)!=len||!eligible(t,p,l,r,z,q,false))continue;
         for(int u=pass?stop:0;u<(pass?cc:stop);u++){
            W x=t|join[u];
            if(pop(x)>=6&&(x&reaches)&&(x&~less(p))&&!ap(x)&&!add(x,v))return target+1;
         }
      }
   }
 }
 if(mode!=3&&!one(2,1,3,mode))return target+1;
 if(mode==3||mode==4){
    if(!one(3,1,3,mode)||!one(3,0,1,mode))return target+1;
 }
 if(!order())return target+1;
 return (baseline+money)/6;
}
extern "C" int flare(int n,int p,int l,int r,int z,int e,int q,int s,int M,int J,int depth,int target,int*out){
 if(s!=6||q>=800||q<0)__builtin_trap();
 given_q=q;table=out+16;for(int i=0;i<=q;i++)table[i]=0;
 sortMode=depth/10;depth%=10;int answer=solve(n,p,l,r,z,e,q,M,J,depth,target,out);
 out[0]=ns;out[1]=nt;for(int i=0;i<=6;i++)out[5+i]=zone[i];
 return answer;
}
}

