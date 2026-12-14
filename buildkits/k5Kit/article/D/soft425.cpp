#include "color422.hpp"
#include "turn422.hpp"
static int n,p,a,t,s,hmax;
static W middle;
static Price fees[64][64],adjust[64][64];
// Remaining classes of size below h must have a member through c.
static int occupancy[10][64];
static void count(){
  auto &all=color422::cls;
  for(int h=5;h<=hmax;h++){
    int most=0;
    for(int x=0;x<n;x++)occupancy[h][x]=0;
    for(int j=0;j<all.size;j++){
       W v=0;
       for(int u=all.head[j];u>=0;u=all.back[u]){
          W y=all.vertex[u];
          if(pop(y)>=h){v=less(n);break;}
          v|=y;
       }
       if(v==less(n))most++;
       else for(;v;v&=v-1)occupancy[h][low(v)]++;
    }
    for(int x=0;x<n;x++)occupancy[h][x]+=most;
  }
}
static int root[10][64],bounds[8][6];
static void order(int x,Price* costs,int* seq){
  int u=0;
  for(int y=0;y<n;y++)if(y!=x){
    int i=u++;
    int gap=costs[y].base-costs[y].top;
    while(i>0 && costs[seq[i-1]].base-costs[seq[i-1]].top<gap)seq[i]=seq[i-1],i--;
    seq[i]=y;
  }
}
static void first(){
 for(int x=0;x<n;x++){
    auto* row=fees[x];int ids[64];order(x,row,ids);
    int dp[10][8];
    for(auto &v:dp)for(auto &w:v)w=-10000;
    dp[0][0]=0;
    for(int i=0;i<n-1;i++){
       int y=ids[i],g=bool(bit(y)&middle)+2*(y<=p)+4*(y>=p);
       for(int j=mn(i,hmax-1);j>=0;j--){
          int v=row[y].fee(j);
          for(int k=0;k<8;k++)dp[j+1][k|g]=mx(dp[j+1][k|g],dp[j][k]+v);
       }
    }
    for(int h=5;h<=hmax;h++)root[h][x]=mx(0,dp[h][7]);
 }
}
static int stars[64][3][3][8];
// stars[x][i][b][q] uses i prior exclusions, w=5-b, hits the q-mask.
static void after(int h,int *tax){
 for(auto& q:bounds)for(auto& v:q)v=0;
 for(int x=0;x<n;x++){
    int ids[64],d[6][6]={};
    auto row=adjust[x];
    for(int y=0;y<n;y++)if(y!=x){
       int b=mn(fees[x][y].base,n-h+2+tax[x<y?y-x:x-y]);
       row[y]={b,b,fees[x][y].top};
    }
    order(x,row,ids);
    int dp[3][6][8]={};
    for(auto& st:dp)for(auto &v:st)for(int &q:v)q=-10000;
    dp[1][0][0]=dp[2][0][0]=0;
    for(int i=0;i<n-1;i++){
        int y=ids[i];
        int u=bool(bit(y)&middle)+2*(y<=p)+4*(y>=p);
        Price pr=row[ids[i]];
        for(int e=1;e<=2;e++)for(int j=mn(4,i);j>=0;j--){
          int price=pr.fee(e+j);
          for(int a=0;a<8;a++)dp[e][j+1][a|u]=mx(dp[e][j+1][a|u],dp[e][j][a]+price);
        }
        for(int b=1;b<=4;b++)for(int j=mn(4,7-b);j>=0;j--)
           d[b][j+1]=mx(d[b][j+1],d[b][j]+pr.fee(b+j));
    }
    for(int e=1;e<=2;e++)for(int b=0;b<=2;b++)
      for(int m=0;m<8;m++){
        int v=0;
        for(int j=0;j<8;j++)if((j&m)==m)v=mx(v,dp[e][5-b][j]);
        stars[x][e][b][m]=v;
      }
    for(int b=1;b<=4;b++)for(int j=1;j<=5;j++)
       bounds[b][j]=mx(bounds[b][j],d[b][j]);
 }
}
static int meet(int r,int b,int left,int right){
    int ans=0;
    for(int k=1;k<r;k++)ans+=bounds[k][k<b?5:5-b];
    for(int k=0;k<left;k++)ans+=bounds[k+r][right];
    int other=0;
    for(int k=1;k<r;k++)other+=bounds[k][k<b?5:5-b];
    for(int k=0;k<right;k++)other+=bounds[k+r][left];
    return mn(ans,other);
}
#include "part.hpp"
static int limit(int h,int*o,int*tax){
   int u=0,cap=0;
   after(h,tax);
   for(int x=0;x<n;x++){
     int v=root[h][x]+occupancy[h][x];if(v>u)u=v,cap=x;
   }
   // Tail prices include the reserve for any rows below five.
   int short3=mx(meet(1,0,2,4),meet(2,0,1,3))+2*(n+8);
   int one4=mx(meet(3,0,1,2),mx(meet(1,0,3,4),meet(2,0,2,3)))+2;
   int many4=mx(mx(meet(2,0,2,2)+2*(n+4),meet(3,0,1,1)+10),mx(meet(3,1,1,1),meet(3,2,1,1))+2*(n-3));
   int part5=mx(meet(2,1,3,3),mx(meet(3,1,2,2),meet(3,2,2,2)));
   int ans=mx(u+mx(mx(short3,one4),many4),mn(u+part5,partial(h)));
   o[8+h-5]=ans;
   if(ans>o[0]){
      o[0]=ans;o[1]=h;o[2]=root[h][cap];o[3]=occupancy[h][cap];
      o[4]=short3;o[5]=one4;o[6]=many4;o[7]=part5;
   }
   return ans;
}
extern "C" int soft425(int n0,int h0,int p0,int a0,int t0,int z,int e,int q,int *tax,int *o){
   n=n0;p=p0;a=a0;t=t0;hmax=h0;
   int L=p-a+1,R=p+t-1;
   middle=less(n);
   init(n);
   color422::setup(p,L,R,z,e,5);
   {
      for(int i=1;i<=a;i++){
          int j=e/i+1;
          if(j<=t&&(a-i+1)*(t-j+1)<=z)j=q/i+1;
          if(j<=t&&i+j-1<pop(middle))middle=less(p+j)^less(p-i+1);
      }
      matrix(fees,n,p,L,R,z,e,5,tax);
   }
   static int global[10][64],gn=-1,gp=-1,gh=-1;
   bool base=!a, parity=base||o[15]>0;
   static int peak[10][64];
   for(auto &r:peak)for(int &v:r)v=0;
   if(base) {
      gn=n;gp=p;gh=hmax;
      for(auto &r:global)for(int &v:r)v=0;
   }
   int v=0;
   color422::cap(n,L,R,p,z,q,5);
   bool third=(o[15]>=2);
   for(int mode=parity?1:0;mode<=(parity?3:0);mode++)
   for(int m=third?1:0;m<=(third?4:0);m++) {
     color422::paint(mode,m);
     v=mx(v,color422::cls.size);
     count();
     for(int h=5;h<=hmax;h++)for(int x=0;x<n;x++)
        peak[h][x]=mx(peak[h][x],occupancy[h][x]);
   }
   for(int h=5;h<=hmax;h++)for(int x=0;x<n;x++){
      if(base)global[h][x]=peak[h][x];
      occupancy[h][x]=(n==gn&&p==gp&&hmax==gh)?mn(global[h][x],peak[h][x]):peak[h][x];
   }
   o[13]=v;o[14]=color422::cls.count;o[15]=pop(middle);
   first();
   int res=0;
   for(int h=5;h<=hmax;h++)res=mx(res,limit(h,o,tax+(h-5)*64));
   return res/2;
}
#include "trace.hpp"
