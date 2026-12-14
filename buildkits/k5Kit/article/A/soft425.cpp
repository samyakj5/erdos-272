#include "color422.hpp"
#include "turn422.hpp"
static int N,A,T,L,R,P,Z,E,Q,H;
static W central,first,last;
static Price m[64][64];
static int keep(int*a,int w,int x){
  if(x<=a[w-1])return 0;
  int i=w-1;
  while(i>0&&a[i-1]<x){a[i]=a[i-1];--i;}a[i]=x;
  return 1;
}
static int paid(int*s,int n,int w,W mask,W must){
  int b[8]={},top=-1,sum=0;
  for(W t=mask;t;t&=t-1){
    int i=low(t),v=s[i];
    keep(b,w,v);
    if(bit(i)&must)top=mx(top,v);
  }
  for(int i=0;i<w;i++)sum+=b[i];
  return sum-mx(0,b[w-1]-mx(0,top));
}
static int list(int*s,int w,W mask,W old){
  int val=paid(s,N,w,mask,old&central?mask:central);
  if(!(old&first))val=mn(val,paid(s,N,w,mask,first));
  if(!(old&last))val=mn(val,paid(s,N,w,mask,last));
  return val;
}
// A twin block A meets the two witnesses A+D, A+E and has an avoider V.
static int twin(int r,int diagnostics[2]){
 int d=5-r;
 int star[64][64]={},off[64][64]={},row[2][64]={};
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y){
    for(int i=0;i<r;i++)for(int j=0;j<5;j++)star[x][y]+=m[x][y].fee(i+j);
    for(int i=0;i<d;i++)for(int j=0;j<d;j++)off[x][y]+=m[x][y].fee(r+i+j);
 }
 for(int x=0;x<N;x++){
   row[0][x]=paid(off[x],N,d,less(N)^bit(x),central);
   row[1][x]=paid(off[x],N,d,less(N)^bit(x),less(N));
 }
 int best=0;
 for(int a=0;a<N;a++)for(int g=1;a+(r-1)*g<N;g++){
   W A=ray[g][r]<<a,U=less(N)^A;int score[64]={};
   int mode=!!(A&central);
   for(W t=U;t;t&=t-1){
     int y=low(t);
     score[y]=star[a][y]+star[a+g][y]+(r==3?star[a+2*g][y]:0);
   }
   int firsthit=list(score,5,U,0)/(5*r);
   int second=paid(row[mode],N,2*d,U,mode?U:central)/(2*d*d);
   if(firsthit+second>best){
      best=firsthit+second;diagnostics[0]=firsthit;diagnostics[1]=second;
   }
 }
 return best;
}
static int g[64][64],f[64][64],xstar[64],ystar[64];
static bool viable5(W b){return color422::eligible(b,P,L,R,Z,Q,true);}
static int costs[9][64],conditional[9][64],count0;
static int occupied(int n){
   int sum0=0;
   auto &c=color422::cls;
   for(int x=0;x<n;x++)for(int h=7;h<=8;h++)conditional[h][x]=0;
   int high=0;
   for(int h=7;h<=8;h++)for(int i=0;i<c.size;i++){
       W allowed=0;
       for(int j=c.head[i];j>=0;j=c.back[j]){
          W x=c.vertex[j];
          if(pop(x)>=h){allowed=less(n);break;}
          allowed|=x;
       }
       for(W t=allowed;t;t&=t-1){int a=low(t);high=mx(high,++conditional[h][a]);}
   }
   count0=c.size;
   return c.size-sum0-high;
}
static int stardp[9][64];
static void orderstars(int x){
  int r[64],u=0;
  int dp[9][8]={};
  for(int i=0;i<9;i++)for(int j=0;j<8;j++)dp[i][j]=-10000;
  dp[0][0]=0;
  for(int i=0;i<N;i++)if(i!=x){
      int j=u++;
      int v=m[x][i].base-m[x][i].top;
      while(j&&m[x][r[j-1]].base-m[x][r[j-1]].top<v){r[j]=r[j-1];j--;}
      r[j]=i;
  }
  for(int i=0;i<u;i++){
      int y=r[i];
      int h=1*bool(central&bit(y))+2*int(y<=P)+4*int(y>=P);
      for(int j=mn(i,H-1);j>=0;j--)for(int a=0;a<8;a++){
         int val=dp[j][a]+m[x][y].fee(j);
         dp[j+1][a|h]=mx(dp[j+1][a|h],val);
      }
  }
  for(int h=5;h<=H;h++)stardp[h][x]=mx(0,dp[h][7]);
}
static int fourbound(int x,int y,int c){
   int a[4]={};int value=-1;
   for(int t=0;t<N;t++)if(t!=x&&t!=y&&t!=c){
     int v=f[x][t]+(y>=0?f[y][t]:0);
     keep(a,4,v);
     if(bit(t)&central)value=mx(value,v);
   }
   if(!(bit(c)&central))a[3]=mn(a[3],mx(0,value));
   return a[0]+a[1]+a[2]+a[3];
}
static int few(int c){
  const bool forced=!(bit(c)&central);
  int t[64],best[8]={};
  for(int x=0;x<N;x++)if(x!=c){
      t[x]=fourbound(x,-1,c);
      keep(best,8,t[x]);
  }
  int bound=0;for(int i=0;i<8;i++)bound+=best[i];
  if(forced){
     int a[2]={-1,-1},index[2]={-1,-1};
     for(W u=central;u;u&=u-1){
       int x=low(u);
       if(t[x]>a[0])a[1]=a[0],index[1]=index[0],a[0]=t[x],index[0]=x;
       else if(t[x]>a[1])a[1]=t[x],index[1]=x;
     }
     if(a[1]<0)return 0;
     int b[6]={};
     for(int x=0;x<N;x++)if(x!=c&&x!=index[0]&&x!=index[1])keep(b,6,t[x]);
     bound=a[0]+a[1];
     for(int i=0;i<6;i++)bound+=b[i];
  }
  return bound/32;
}
static int check(int*o,bool global){
  for(int x=0;x<N;x++){
    xstar[x]=ystar[x]=0;orderstars(x);
    for(int h=5;h<=H;h++){
      int score[64]={};
      for(int y=0;y<N;y++)if(y!=x){
         for(int i=0;i<h;i++)score[y]+=m[x][y].fee(i);
      }
      int s=mn(list(score,h,less(N)^bit(x),0)/h,stardp[h][x]);
      if(h>=7)s-=count0-conditional[h][x];
      costs[h][x]=s;
      xstar[x]=mx(xstar[x],s+2*(h==5?6:2));
      ystar[x]=mx(ystar[x],s+2*(h==5?N:N-4));
    }
    for(int y=0;y<N;y++)if(y!=x){
       f[x][y]=g[x][y]=0;
       for(int i=0;i<4;i++)for(int j=0;j<4;j++){
          f[x][y]+=m[x][y].fee(i+j+1);
          if(i<3)g[x][y]+=m[x][y].fee(i+j+1);
       }
    }
  }
  int others=0;
  // For c outside the central interval each of D,E has to hit it.
  for(int mode=0;mode<2;mode++){
     if(!mode&&central==less(N))continue;
     int b[8]={};
     const W must=mode?less(N):central;
     for(int x=0;x<N;x++)keep(b,8,paid(f[x],N,4,less(N)^bit(x),must));
     int sum=0;
     for(int i=0;i<8;i++)sum+=b[i];
     int v=0;
     for(int x=0;x<N;x++)for(int y=x+1;y<N;y++){
        int s[64]={};
        for(int a=0;a<N;a++)s[a]=f[x][a]+f[y][a];
        v=mx(v,paid(s,N,4,less(N)^bit(x)^bit(y),must));
     }
     int c=mn(v/8,sum/32);
     int worst=0;
     int extra[64]={};
     for(int t=0;t<N;t++)if(bool(bit(t)&central)==bool(mode)){
          extra[t]=mn(c,few(t));
          worst=mx(worst,xstar[t]+extra[t]);
     }
     others=mx(others,worst);
     for(int D=3;D<=H;D++){
        int tops[32]={};
        for(int x=0;x<N;x++){
           int q[32]={},s=0;
           for(int y=0;y<N;y++)if(x!=y)keep(q,4*(D-1),f[x][y]);
           for(int i=0;i<4*(D-1);i++)s+=q[i];
           keep(tops,4*D,s);
        }
        int ful=0;for(int i=0;i<4*D;i++)ful+=tops[i];
        int bound=mn(c,ful/(16*D*(D-1)));
        for(int h=mx(5,D);h<=H;h++){
           int cap=h==5?1+5*(D-1):D;
           for(int x=0;x<N;x++)if(bool(bit(x)&central)==bool(mode))
               others=mx(others,costs[h][x]+2*cap+mn(bound,extra[x]));
        }
     }
  }
  int repeat=0;
  for(int d=1;3*d<N;d++)for(int a=0;a+3*d<N;a++){
     W core=ray[d][4]<<a;
     W labels=0;
     for(W u=less(N)^core;u;u&=u-1){
        int v=low(u);
        if(global||viable5(core|bit(v)))labels|=bit(v);
     }
     if(pop(labels)<2)continue;
     int extra=0;
     for(W u=labels;u;u&=u-1)for(W v=u&(u-1);v;v&=v-1)extra=mx(extra,m[low(u)][low(v)].fee(4));
     for(W u=core;u;u&=u-1){
        int c=low(u),score[64]={};
        for(W t=core^bit(c);t;t&=t-1){
           int x=low(t);
           for(int y=0;y<N;y++)score[y]+=g[x][y];
        }
        int bill=ystar[c]+list(score,4,less(N)^core,bit(c))/12+extra;
        repeat=mx(repeat,bill);
     }
  }
  int equivalent=mx(twin(2,o+7)+2*(N-1),twin(3,o+9)+2*(N-2));
  o[0]=others;o[1]=repeat;o[6]=equivalent;
  return mx(mx(others,repeat),equivalent);
}
extern "C" int soft425(int n,int h,int p,int a,int t,int z,int e,int q,int *tax,int*o){
    N=n;H=h;P=p;A=a;T=t;L=P-a+1;R=P+t-1;Z=z;E=e;Q=q;
    first=less(P+1);last=less(N)^less(P);
    bool whole=!a&&!t;
    central=less(N);
    init(n);color422::setup(P,L,R,Z,E,6);
    if(whole){
       for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)m[x][y]=m[y][x]={n-4+tax[y-x],1000,1000};
    }else{
       for(int i=1;i<=A;i++){
          int j=e/i+1;
          if(j<=T&&(A-i+1)*(T-j+1)<=z)j=q/i+1;
          if(j<=T&&i+j-1<pop(central))central=less(P+j)^less(P-i+1);
       }
       matrix(m,n,P,L,R,z,e,6,tax);
    }
    int c=color422::cap(n,L,R,P,Z,Q,6);
    o[5]=occupied(n);
    int raw=check(o,whole);
    o[2]=c;o[3]=color422::cls.count;o[4]=pop(central);
    return (raw+c)/2;
}
