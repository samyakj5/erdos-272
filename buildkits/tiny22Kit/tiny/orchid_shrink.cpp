#include "forest.cpp"
static constexpr int MaxC=12000;
static int bestprice[16][64][64],bestend[16][64],budget0;
static W interval[16][64][64],ball[MaxC];
static int times[MaxC],weight0[MaxC],order[MaxC],next0[MaxC],classes[MaxC],pot[MaxC],head[MaxC],contrib[MaxC];
static int bestgrid(int d,W v){
 int best=0;
 for(int r=0;r<d;r++){
   int n=1+(N-1-r)/d;
   int dp[64]={},table[64];
   for(int a=n-2;a>=0;a--){
      int x=r+d*a,s=0;
      table[a]=dp[a+1];
      for(int b=a+1;b<n;b++){
          int y=r+d*b;
          s-=bestprice[d][x][y];
          if(!forced[d][x][y]&&y>=P&&x<=P&&b-a>=4&&(b-a+1>=H||(interval[d][x][y]&bit(C)))&&(!v||ap(interval[d][x][y]&v)))s+=B;
          table[b]=s+dp[b];
      }
      int z=-999999999;
      for(int b=n-1;b>=a;b--)dp[b]=z=mx(z,table[b]);
   }
   best=mx(best,dp[0]);
 }
 return best;
}
static int after(W row){
 int s=0;
 for(int g=1;g<=highstep;g++)s+=bestgrid(g,row);
 return s/scale;
}
static int layout(int n,int h,int q,int c,int p,int rounds){
 for(int i=0;i<n;i++)AW[i]=i==c?q-6:0;
 A=3;initialize(n,h,3*q,0,c,p,5);
 for(int g=1;g<=highstep;g++)for(int x=0;x<n;x++){
    W m=0;
    for(int y=x;y<n;y+=g)interval[g][x][y]=m|=bit(y);
 }
 int best=999999999;
 for(int i=0;i<rounds;i++){
    int met[3]={};
    int v=solve(1,met);
    if(v<best){
      best=v;
      __builtin_memcpy(bestprice,priced,sizeof(priced));
    }
 }
 budget0=after(0);
 if(budget0!=best/scale)__builtin_trap();
 return budget0;
}
static int bound(int len,W Z,int extra,int maxFee){
 int m=0,e=extra;
 for(int i=0;i<len;i++)if((!Z||ap(Z&ball[i]))&&times[i]+weight0[i]>=maxFee){
   int c=0;
   for(;c<m;c++){
      int t=head[c];
      while(t>=0&&!ap(ball[i]&ball[t]))t=next0[t];
      if(t<0)break;
   }
   if(c==m){head[m]=-1;m++;e+=weight0[i];}
   next0[i]=head[c];head[c]=i;
 }
 return e;
}
extern "C" int shrink(int n,int h,int q,int c,int p,int rounds,int len,const W*x,const int*fees,int threshold,int mode,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||rounds<=0)return -1;
 int grid=layout(n,h,q,c,p,rounds);
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];times[j]=after(x[j]);
 }
 int raw=bound(len,0,0,-1);out[0]=grid;out[1]=raw;out[2]=grid+raw;
 int best=grid;
 // Pick an actual exception giving smallest individual regular ceiling.
 // Others must be compatible with it and pay no more loss on regulars.
 for(int j=0;j<len;j++)order[j]=j;
 for(int k=1;k<len;k++){
   int i=k,j=order[k];
   while(i&&times[j]>times[order[i-1]])order[i]=order[i-1],i--;
   order[i]=j;
 }
 int m=0;
 for(int k=0;k<len;k++){
   int i=order[k];W Z=ball[i];int use=times[i];
   if(k>0&&use+raw<=best)break;
   int fee=weight0[i];
   if(!mode){
      if(!k||times[order[k-1]]!=use){
        int b=bound(len,0,0,use);
        best=mx(best,use+b);
        if(use+b>=out[3])out[3]=use+b,out[4]=k,out[5]=use,out[6]=b;
      }
      continue;
   }
   m=0;int e=fee;
   for(int j=0;j<len;j++)if(times[j]>=use&&ap(Z&ball[j])){
       int u=0;
       for(;u<m;u++){
          int v=head[u];
          while(v>=0&&!ap(ball[j]&ball[v]))v=next0[v];
          if(v<0)break;
       }
       if(u==m){head[m]=-1;m++;e+=weight0[j];}
       next0[j]=head[u];head[u]=j;
   }
   best=mx(best,use+e);
   if(use+e>=out[3])out[3]=use+e,out[4]=k,out[5]=use,out[6]=e;
 }
 return best;
}
