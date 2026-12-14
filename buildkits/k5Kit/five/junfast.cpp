#include "color422.hpp"
namespace basil {
using namespace color422;
static constexpr int M=135000,D=12;
static int minsize;
static int words,target[2];
static W masks[M][2][D],v[M];
static int total[M][2];
static inline bool comp(int u,int w){
    if(!ap(v[u]&v[w]))return false;
    for(int k=0;k<=1;k++){
       if(total[u][k]+total[w][k]<=target[k])continue;
       int lim=target[k];
       for(int j=0;j<words;j++)lim-=__builtin_popcountll(masks[u][k][j]|masks[w][k][j]);
       if(lim<0)return false;
    }
    return true;
}
static bool init(int u,W m,int P,int L,int R){
    v[u]=m;
    for(int k=0;k<=1;k++){
       for(int i=0;i<words;i++)masks[u][k][i]=0;
       total[u][k]=0;
    }
    int s=0;
    for(int i=L;i<=P;i++)for(int j=P;j<=R;j++,s++){
      W t=m&(less(j+1)^less(i));
      if(ap(t))continue;
      int k0=(j-i<minsize-1);
      for(int k=k0;k<=!!t;k++){
          masks[u][k][s/64]|=bit(s%64);
          total[u][k]++;
      }
    }
    return total[u][0]<=target[0]&&total[u][1]<=target[1];
}
namespace leaf {
using V=unsigned long long;
using color422::mn;using color422::mx;using color422::low;using color422::bit;using color422::ap;using color422::less;using color422::cls;
static constexpr int MAX=24000, stride=(MAX+63)/64, DEP=70;
static V adj[MAX][stride], left[stride],work[stride],live[DEP+1][stride],vertex[MAX];
static int order[DEP+1][MAX],offset[DEP+1][MAX+1];
static int depth,remaining,calls[DEP+1];
static void matrix(int n){
  int nblocks=(n+63)/64;
  for(int x=0;x<n;x++){
    V u=vertex[x];
    for(int j=0;j<nblocks;j++){
       V b=0;int hi=mn(n,64*j+64);
       for(int y=64*j;y<hi;y++)if(y!=x&&comp(u,vertex[y]))b|=bit(y%64);
       adj[x][j]=b;
    }
  }
}
static int paint(int words,int dep){
 int amount=0,t=0;
 int *ids=order[dep],*slot=offset[dep];
 for(int j=0;j<words;j++)left[j]=live[dep][j];
 for(int j=0;j<words;j++)while(left[j]){
    slot[amount++]=t;
    int y=64*j+low(left[j]);left[j]&=left[j]-1;ids[t++]=y;
    for(int b=j;b<words;b++)work[b]=left[b]&~adj[y][b];
    for(int b=j;b<words;b++)while(work[b]){
       int z=64*b+low(work[b]);work[b]&=work[b]-1;left[b]&=~bit(z%64);ids[t++]=z;
       for(int h=b;h<words;h++)work[h]&=~adj[z][h];
    }
 }
 slot[amount]=t;return amount;
}
static bool seek(int words,int dep,int target){
 if(--remaining<0)return false;
 calls[dep]++;
 int count=paint(words,dep);
 if(count<=target)return true;
 if(dep>=depth||target<=0)return false;
 int *ids=order[dep],*slot=offset[dep];V*now=live[dep],*next=live[dep+1];
 for(int j=count-1;j>=target;j--){
    for(int i=slot[j];i<slot[j+1];i++){int x=ids[i];now[x/64]&=~bit(x%64);}
    for(int i=slot[j];i<slot[j+1];i++){
       int x=ids[i];
       for(int b=0;b<words;b++)next[b]=now[b]&adj[x][b];
       if(!seek(words,dep+1,target-1))return false;
    }
 }
 return true;
}
static int bound(int target,int*info,int mode,int limit=30000){
  int n=info[0];if(n>MAX||target<=0||n<=target)return n;
  for(int j=0;j<n;j++)vertex[j]=info[j+1];
  matrix(n);
  remaining=limit;depth=mn(DEP,mode);
  for(int i=0;i<=DEP;i++)calls[i]=0;
  for(int j=0;j<(n+63)/64;j++)live[0][j]=~V(0);
  if(n%64)live[0][n/64]=less(n%64);
  bool good=seek((n+63)/64,0,target);
  
  return good?target:n;
}
}

static int divisor(int a,int b){while(b){int y=a%b;a=b;b=y;}return a;}
static int cnt;
static W a1[5500],a2[5500];
static int arms(int l,int r,W*a){
 int i=0;a[i++]=0;
 for(int x=l;x<=r;x++){
   a[i++]=bit(x);
   for(int d=1;x+d<=r;d++){
      W m=bit(x);
      for(int y=x+d;y<=r;y+=d){
          if(i>=5500)__builtin_trap();
          a[i++]=m|=bit(y);
      }
   }
 }
 return i;
}
extern "C" int junfast(int n,int p,int a,int t,int z,int e,int q,int rounds,int goal,int mod,int limit,int s,int *info){
 int l=p+1-a,r=p+t-1;
 setup(p,l,r,z,e,s);minsize=s;
 int base=goal+1;
 words=(a*t+63)/64;if(words>D)__builtin_trap();
 target[0]=q;target[1]=z;
 for(int i=l;i<=p;i++)for(int j=p;j<=r&&j<i+s-1;j++)target[0]--;
 if(target[0]<0)return 0;
 static int row[M],head[M],back[M];
 int u=arms(l,p,a1),v=arms(p,r,a2);
 W rest=less(l)|(less(n)^less(r+1));
 W P=bit(p);
 W reaches=less(p+1);
 int nn=0;
 int stems=0;
 static int bucket[64][2][5500]; int w[64][2]={};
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
      stems++;
      for(W b=rest;;b=(b-1)&rest){
         W w=t|b;
         if(__builtin_popcountll(w)>=s&&(w&reaches)&&(w&~less(p))){
           if(!ap(w)||high(w)-low(w)+1>__builtin_popcountll(w)){
             if(nn>=M){info[0]=stems;info[1]=nn;return goal+1;}
             if(init(nn,w,p,l,r))nn++;
           }
         }
         if(!b)break;
      }
   }}
 }
 info[0]=stems;info[1]=nn;info[2]=nn;
 static int bestrow[M+2];
 int ceiling=0;
 for(int u=0;u<mod;u++){
 int len=0;
 for(int i=0;i<nn;i++){
    W w=basil::v[i];
    if(ap(w)){int a=low(w),d=low(w&(w-1))-a;if((a-u)%divisor(d,mod))continue;}
    row[len++]=i;
 }
 int best=nn+1;
 for(int r=0;r<=rounds;r++){
    int nc=0;
    for(int i=0;i<len;i++){
       int x=row[i],j=0;
       for(;j<nc;j++){
          int h=head[j];while(h>=0&&!comp(x,h))h=back[h];if(h<0)break;
       }
       if(j==nc)head[nc++]=-1;
       if(nc>goal&&rounds==0&&!limit)return goal+1;
       back[x]=head[j];head[j]=x;
    }
    if(nc<=goal){best=nc;break;}
    int a=0;for(int j=nc-1;j>=0;j--)for(int h=head[j];h>=0;h=back[h])row[a++]=h;
    if(a!=len)__builtin_trap();if(nc<=best){best=nc;bestrow[0]=len;for(int t=0;t<len;t++)bestrow[t+1]=row[len-1-t];}
 }
 if(best>goal&&limit){if(bestrow[0]!=len)__builtin_trap();best=mn(best,leaf::bound(goal,bestrow,64,limit));}
 info[3+u]=best;ceiling=mx(best,ceiling);
 if(best>goal)return base;
 }
 return ceiling;
}
}

