#include "orchid_foliage.cpp"
namespace grove {
static int lim[MaxC][16],tmp[MaxC],stats[24];
static W feasible[tree::blocks];
static int joinedgrid(int d,W x0,W x1){
 int best=0;
 for(int r=0;r<d;r++){
   int n=1+(N-1-r)/d;
   int dp[64]={},table[64];
   for(int a=n-2;a>=0;a--){
      int x=r+d*a,s=0;
      table[a]=dp[a+1];
      for(int b=a+1;b<n;b++){
          int y=r+d*b;
          W t=interval[d][x][y];
          s-=bestprice[d][x][y];
          if(!forced[d][x][y]&&y>=P&&x<=P&&b-a>=4&&(b-a+1>=H||(t&bit(C)))&&ap(t&x0)&&ap(t&x1))s+=B;
          table[b]=s+dp[b];
      }
      int z=-999999999;
      for(int b=n-1;b>=a;b--)dp[b]=z=mx(z,table[b]);
   }
   best=mx(best,dp[0]);
 }
 return best;
}
static int price(int nw,int x,W*allowed){
 using namespace tree;
 int answer=weight0[x];
 for(int b=0;b<nw;b++)pending[b]=allowed[b];
 for(int b=0;b<nw;b++)while(pending[b]){
    int k=64*b+low(pending[b]);
    answer+=weight0[k];
    for(int d=b;d<nw;d++)color[d]=pending[d]&~adj[k][d];
    color[b]&=~bit(k%64);pending[b]&=~bit(k%64);
    for(int j=b;j<nw;j++)while(color[j]){
       int u=64*j+low(color[j]);
       color[j]&=color[j]-1;pending[j]&=~bit(u%64);
       for(int d=j;d<nw;d++)color[d]&=~adj[u][d];
    }
 }
 return answer;
}
static int weigh(int len,int target,int level,int*out){
 using namespace tree;
 int nw=(len+63)/64;
 for(int j=0;j<nw;j++)mask[j]=0;
 for(int x=0;x<len;x++){
   order[x]=x;
   for(int b=0;b<nw;b++){
      W a=0;
      int top=mn(len,64*b+64);
      for(int y=64*b;y<top;y++)if(x!=y&&ap(ball[x]&ball[y]))a|=bit(y%64);
      adj[x][b]=a;
   }
 }
 for(int k=1;k<len;k++){
   int x=order[k],j=k;
   while(j&&times[order[j-1]]<times[x])order[j]=order[j-1],j--;
   order[j]=x;
 }
 int best=mx(budget0,target);
 for(int j=0;j<len;j++){
    int x=order[j];int t=times[x];
    for(int b=0;b<nw;b++)feasible[b]=mask[b]&adj[x][b];
    mask[x/64]|=bit(x%64);
    int e=price(nw,x,feasible);
    if(t+e<=best)continue;
    out[0]++;
    for(int d=0;d<=mn(level,highstep);d++){
       for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
          int y=64*b+low(a);
          if(!d){
             int score=0;
             for(int i=1;i<=highstep;i++)score+=mn(lim[x][i],lim[y][i]);
             tmp[y]=score;
          }else{
             tmp[y]+=joinedgrid(d,ball[x],ball[y])-mn(lim[x][d],lim[y][d]);out[6]++;
          }
       }
       for(;;){
         int removed=0;
         for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
           int y=64*b+low(a);
           if(tmp[y]/scale+e<=best){
               feasible[b]^=bit(y%64);removed++;
           }
         }
         if(!removed)break;
         int w=price(nw,x,feasible);
         if(w>=e)break;
         e=w;
         if(t+e<=best)break;
       }
       if(t+e<=best)break;
    }
    if(t+e>best){
       best=t+e;out[1]=j;out[2]=x;out[3]=e;out[4]=t;out[5]++;
    }
 }
 return best;
}
}
extern "C" int cones(int n,int h,int q,int c,int p,int rounds,int len,const W*x,const int*fees,int target,int level,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||rounds<=0)return -1;
 int grid=layout(n,h,q,c,p,rounds);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
   int t=0;
   for(int d=1;d<=highstep;d++)t+=grove::lim[j][d]=bestgrid(d,x[j]);
   times[j]=t/scale;
 }
 return grove::weigh(len,target,level,out+1);
}
