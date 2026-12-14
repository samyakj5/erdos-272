// Joint charge allocation across all regular grids.
using W=unsigned long long;
static inline W bit(int x){return W(1)<<x;}
static inline int low(W x){return __builtin_ctzll(x);}
static inline int high(W x){return 63-__builtin_clzll(x);}
static inline int mn(int x,int y){return x<y?x:y;}
static inline int mx(int x,int y){return x>y?x:y;}
static inline int gcd(int x,int y){while(y){int r=x%y;x=y;y=r;}return x;}
static inline bool ap(W x){
 if(!x)return false;x>>=low(x);
 if(x==1)return true;
 return !((x-1)&~(x<<low(x-1)));
}
static int N,H,Q,T,C,P,S,B;
static constexpr int scale=16;
static int AW[64],A;
struct Lot{int a,b,w,m,d[10],v[10];};
static Lot lot[40000];
static int priced[16][64][64],end[16][64],forced[16][64][64];
static int count,highstep;
static void initialize(int n,int h,int q,int t,int c,int p,int minlen){
 N=n;H=h;Q=q;T=t;C=c;P=p;S=minlen;B=q*scale;
 highstep=(n-1)/(S-1);count=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(i+k!=2*j){
    int g=gcd(j-i,k-j);Lot&r=lot[count++];r.a=i;r.b=k;
    r.w=scale*(A+AW[i]+AW[j]+AW[k]);r.m=0;
    for(int d=1;d<=highstep;d++)if(g%d==0&&1+(n-1-i%d)/d>=S){
      r.d[r.m]=d;r.v[r.m++]=0;
    }
    if(!r.m||r.m>=10)__builtin_trap();
    // Put the initial weight on the finest divisor other than one, if present.
    if(r.m>1)r.v[0]=r.w/2,r.v[1]=r.w-r.v[0];
    else r.v[0]=r.w;
 }
}
static int grids(int d){
 int best=-1;
 int dp[64][64],ptr[64][64];
 for(int i=0;i<N;i++)end[d][i]=i;
 for(int r=0;r<d;r++){
   int n=1+(N-1-r)/d;
   for(int a=n-1;a>=0;a--){
      int x=r+d*a,t=0;
      dp[a][a]=0;
      for(int b=a+1;b<n;b++){
         int y=r+d*b;
         t-=priced[d][x][y];
         if(b-a+1>=S&&x<=P&&P<=y&&((y-x)/d+1>=H||(x<=C&&C<=y&&(C-x)%d==0))&&!forced[d][x][y])t+=B;
         dp[a][b]=t;
      }
      if(a+1<n){
         int z=-999999999,j=-1;
         for(int b=n-1;b>=a;b--){
            if(b>a&&dp[a+1][b]>z)z=dp[a+1][b],j=b;
            dp[a][b]+=z;ptr[a][b]=j;
         }
      }
   }
   int m=-999999999,i=-1;
   for(int j=0;j<n;j++)if(dp[0][j]>m)m=dp[0][j],i=j;
   if(m>best){
      for(int j=0;j<N;j++)end[d][j]=j;
      for(int j=0;j<n;j++){
        end[d][r+d*j]=r+d*i;
        if(j+1<n)i=ptr[j][i];
      }
      best=m;
   }
 }
 return best;
}
static int solve(int rounds,int*met){
 int best=999999999;
 for(int u=0;u<rounds;u++){
    for(int d=1;d<=highstep;d++)
      for(int i=0;i<N;i++)for(int j=i+d;j<N;j+=d)priced[d][i][j]=0;
    for(int i=0;i<count;i++){
       Lot&r=lot[i];
       for(int j=0;j<r.m;j++)priced[r.d[j]][r.a][r.b]+=r.v[j];
    }
    int t=0;for(int d=1;d<=highstep;d++)t+=grids(d);
    if(u==0)met[0]=t;
    if(t<best)best=t,met[1]=u;
    int delta=mx(1,scale*8/(8+u)),change=0;
    for(int i=0;i<count;i++){
       Lot&r=lot[i]; if(r.m<2)continue;
       int in[10],m=0,s=0;
       for(int j=0;j<r.m;j++){
          if(end[r.d[j]][r.a]>=r.b)in[m++]=j;
       }
       if(!m||m==r.m)continue;
       for(int j=0;j<r.m;j++)if(end[r.d[j]][r.a]<r.b){
          int b=mn(r.v[j],delta);
          r.v[j]-=b;s+=b;
       }
       if(!s)continue;
       for(int j=0;j<m;j++)r.v[in[j]]+=s/m+int(j<s%m);
       change++;
    }
    if(!change)break;
 }
 return best;
}

// Conditional short-member charge at a fixed pair C,D and optional compatible witness X.
static W good,off;
struct Mini{W m;int fee;};
static Mini single[64][5],zero[12];
static int len[64],nz;
static int shortfee(W x){
 int v=0;
 for(W a=x;a;a&=a-1)for(W b=a&(a-1);b;b&=b-1)for(W d=b&(b-1);d;d&=d-1){
    int i=low(a),j=low(b),k=low(d),g=gcd(j-i,k-i);
    for(int l=i+g;l<k;l+=g)if(!(x&bit(l))){
       v+=A+AW[i]+AW[j]+AW[k];
       break;
    }
 }
 return Q-v;
}
static void setpair(int d){
 W pair=bit(C)|bit(d);good=pair;off=(bit(N)-1)&~pair;nz=0;
 for(W a=off;a;a&=a-1)if(ap(pair|bit(low(a))))good|=bit(low(a));
 off&=~good;
 W free=good&~pair;
 for(W s=free;;s=(s-1)&free){
   if(__builtin_popcountll(s)<=2){
      W x=pair|s;if(low(x)<=P&&P<=high(x))zero[nz++]={x,shortfee(x)};
   }
   if(!s)break;
 }
 for(W a=off;a;a&=a-1){
    int i=low(a);W x=pair|bit(i);len[i]=0;
    if(low(x)<=P&&P<=high(x))single[i][len[i]++]={x,shortfee(x)};
    for(W b=free;b;b&=b-1){
       W t=x|bit(low(b));
       if(low(t)<=P&&P<=high(t))single[i][len[i]++]={t,shortfee(t)};
    }
 }
}
static int smallcap(W X,int d){
 int t=0,hits=0;W ok=0;int cash[64]={};int right=0;
 for(int i=0;i<nz;i++)if(!X||ap(zero[i].m&X))t+=zero[i].fee;
 int a=Q/2;int u=0,w=0;
 bool either=!X||X&(bit(C)|bit(d)),both=(X&bit(C))&&(X&bit(d));
 W rebate=0;
 if(both){
    int a=mn(C,d),b=mx(C,d);
    for(int r=1;r<=3;r++)if((b-a)%r==0){
       int g=(b-a)/r;
       for(int i=0;i+r<=3;i++){
          int x=a-i*g;
          if(x<0||x+3*g>=N)continue;
          W Z=bit(x)|bit(x+g)|bit(x+2*g)|bit(x+3*g);
          if(!(Z&~X))rebate|=Z;
       }
    }
 }
 for(W k=off;k;k&=k-1){
   int i=low(k),s=0;
   for(int j=0;j<len[i];j++)if(single[i][j].fee>s&&(!X||ap(X&single[i][j].m)))s=single[i][j].fee;
   u+=mx(2*s,both&&(X&bit(i))&&!(rebate&bit(i))?0:Q);
   if(either)w+=2*mx(s,Q);
   else w+=2*mx(s,(X&bit(i))?Q:0);
 }
 return t+mn(u,w)/2;
}

#include "forest.h"
