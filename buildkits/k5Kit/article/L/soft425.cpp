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
static int gamma4(int x,int y) {
   if(x>y)return gamma4(y,x);
   int a=mn(x,n-1-y),b=mx(x,n-1-y);
   switch(y-x){
     case 6:return ((a>=3&&b>=6)||b>=12)+(a>=3&&b>=12)+(a>=12);
     case 10:return a>=20;
     case 12:return ((a>=6&&b>=12)||b>=24)+(a>=6&&b>=24);
     case 18:return (a>=9&&b>=18);
   }
   return 0;
}
static Price stronger[64][64];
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
    for(int h=5;h<=hmax;h++)root[h][x]=mn(h*(n-3)-h*(h-1)/2+(n<=36?2:n<=48?3:4),mx(0,dp[h][7]));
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
       int b=mn(stronger[x][y].base,n-4+gamma4(x,y));
       row[y]={b,b,mn(stronger[x][y].top,fees[x][y].top)};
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
    for(int k=1;k<r;k++)ans+=bounds[k][(k<b||!b)?4:5-b];
    for(int k=0;k<left;k++)ans+=bounds[k+r][right];
    int other=0;
    for(int k=1;k<r;k++)other+=bounds[k][(k<b||!b)?4:5-b];
    for(int k=0;k<right;k++)other+=bounds[k+r][left];
    return mn(ans,other);
}
#include "part.hpp"
#include "forced5.hpp"
static int fullcost[10][64];
static void limit(int h,int*tax){
   after(h,tax);weighted();
   // Tail prices include the reserve for any rows below five.
   int short3=mx(meet(1,0,1,4)+2*(n+2),mx(meet(1,0,2,4),meet(2,0,1,3))+2*(n+1));
   int one4=mx(meet(3,0,1,2),mx(meet(1,0,3,4),meet(2,0,2,3)))+2;
   int many4=mx(mx(meet(2,0,2,2)+2*(n-2),meet(3,0,1,1)+10),mx(meet(3,1,1,1),meet(3,2,1,1))+2*(n-3));
   int part5=mx(meet(2,1,3,3),mx(meet(3,1,2,2),meet(3,2,2,2)));
   partial(h);
   for(int c=0;c<n;c++){
      int strong=mandatory(h,c);
      int low=mx(mn(short3,strong+2*(n+2)),mn(one4,strong+2));
      low=mx(low,mn(many4,strong+2*(n-2)));
      low=mx(low,mn(mn(part5,finer[c]),strong));
      fullcost[h][c]=root[h][c]+low;
   }
}
static int aggregate(int bounds[10][64],int *o){
    int best=0;
    for(int h=6;h<=hmax;h++){
        int v=0;
        for(int c=0;c<n;c++){
            int total=fullcost[h][c]+bounds[h][c];
            v=mx(v,total);
            if(total>best){
               best=total;
               o[0]=total;o[1]=h;o[2]=fullcost[h][c];o[3]=bounds[h][c];o[4]=c;
            }
        }
        o[8+h-5]=v;
    }
    return best;
}
extern "C" int soft425(int n0,int h0,int p0,int a0,int t0,int z,int e,int q,int *tax,int *o){
   n=n0;p=p0;a=a0;t=t0;hmax=h0;Z0=z;E0=e;Q0=q;
   int L=p-a+1,R=p+t-1;
   static int last[8]={};
   int key[8]={n,p,a,t,z,e,q,hmax};
   bool fresh=false;
   for(int i=0;i<8;i++){
       if(last[i]!=key[i])fresh=true;
       last[i]=key[i];
   }
   if(fresh){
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
      first();
      for(int h=6;h<=hmax;h++){
          int *b=tax+(h-5)*64;
          matrix(stronger,n,p,L,R,z,e,h,b);
          limit(h,b);
      }
   }
   static int global[10][64],gn=-1,gp=-1,gh=-1;
   bool base=!a, parity=base||o[15]>0;
   static int peak[10][64];
   for(auto &r:peak)for(int &v:r)v=0;
   if(base) {
      gn=n;gp=p;gh=hmax;
      for(auto &r:global)for(int &v:r)v=0;
   }
   int target=o[14];
   if(!base&&gn==n&&gp==p&&gh==hmax&&target>0){
       int best=aggregate(global,o);
       if(best<=target){o[6]=1;return best/2;}
       for(int j=0;j<14;j++)o[j]=0;
   }
   int v=0;
   static int saved[8];
   bool need=false;
   for(int i=0;i<8;i++){if(saved[i]!=key[i])need=true;saved[i]=key[i];}
   if(need){color422::setup(p,L,R,z,e,5);color422::cap(n,L,R,p,z,q,5);}
   bool third=(o[15]>=2&&o[15]!=4);
   for(int mode=parity?1:0;mode<=(parity?3:0);mode++)
   for(int m=third?1:0;m<=(third?4:0);m++) {
     color422::paint(mode,m);
     v=mx(v,color422::cls.size);
     if(base){
         static int best[10][64];
         auto &cls=color422::cls;
         static W extra[color422::Classes::Max];
         for(int j=0;j<(base?2:0);j++){
            count();
            for(int h=6;h<=hmax;h++)for(int x=0;x<n;x++)best[h][x]=j?mn(best[h][x],occupancy[h][x]):occupancy[h][x];
            int size=0;
            for(int l=cls.size-1;l>=0;l--)for(int u=cls.head[l];u>=0;u=cls.back[u])extra[size++]=cls.vertex[u];
            if(size!=cls.count)__builtin_trap();
            cls.size=cls.count=cls.price=0;
            for(int l=0;l<size;l++)cls.add(extra[l],1);
         }
         count();
         for(int h=6;h<=hmax;h++)for(int x=0;x<n;x++)occupancy[h][x]=mn(occupancy[h][x],best[h][x]);
     }else count();
     for(int h=5;h<=hmax;h++)for(int x=0;x<n;x++)
        peak[h][x]=mx(peak[h][x],occupancy[h][x]);
   }
   for(int h=5;h<=hmax;h++)for(int x=0;x<n;x++){
      if(base)global[h][x]=peak[h][x];
      occupancy[h][x]=(n==gn&&p==gp&&hmax==gh)?mn(global[h][x],peak[h][x]):peak[h][x];
   }
   if(o[15]>=3){
       for(int x=0;x<n;x++)for(int h=6;h<=hmax;h++){
          if(fullcost[h][x]+occupancy[h][x]<=target)continue;
          int Q=0,E=0;
          for(int u=0;u<a;u++)for(int r=0;r<t;r++)if(u+r+1<5||(u+r+1<h&&(x<p-u||x>p+r))){
             Q++;
             E+=!u||!r||(a-u)*(t-r)>z;
          }
          if(Q>q||E>e){occupancy[h][x]=-10000;continue;}
          int best=0;
          for(int i=1;i<=3&&best<occupancy[h][x];i++)for(int j=third?1:0;j<=(third?4:0);j++){
             color422::paint(i,j,x,h);
             best=mx(best,color422::cls.size);
          }
          occupancy[h][x]=mn(occupancy[h][x],best);
       }
   }
   if(base)for(int h=6;h<=hmax;h++)for(int x=0;x<n;x++)global[h][x]=occupancy[h][x];
   o[13]=v;o[14]=color422::cls.count;o[15]=pop(middle);
   return aggregate(occupancy,o)/2;
}

#include "trace.hpp"
