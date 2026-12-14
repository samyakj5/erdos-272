// Conditional pricing for the six-member computation in Cumin.
namespace local487 {
static int N,mid;
static Price (*matrix)[64];
static int code[64],fee[64][64],sr[7][7],single[64],second[64][64];
static constexpr int big=1000000;
static constexpr int cover[7]={0,0,0,2,3,6,8};
static int gamma(int x,int y,int *tax){
 int g=y-x;
 if(g==10)return mn(x,N-1-y)>=20;
 int a=mn(x,N-1-y),b=mx(x,N-1-y);
 if(g==6)return ((a>=3&&b>=6)||b>=12)+(a>=3&&b>=12)+(a>=12);
 if(g==12)return ((a>=6&&b>=12)||b>=24)+(a>=6&&b>=24);
 return g==18&&a>=9&&b>=18;
}
// Largest w contributions, with optional necessary hits.
struct Ranked{
  int v[12]={},req[3]={};
  void take(int w,int y,int score){
     choose(v,w,score);
     int u=code[y];
     if(u&1)req[0]=mx(req[0],score);
     if(u&2)req[1]=mx(req[1],score);
     if(u&4)req[2]=mx(req[2],score);
  }
  int sum(int w,int prior)const{
    int total=0;
    for(int i=0;i<w-1;i++)total+=v[i];
    int last=v[w-1];
    for(int b=0;b<3;b++)if(!(prior&(1<<b)))last=mn(last,req[b]);
    return total+last;
  }
};
static int star(int x,int e,int w,int omit=-1){
 Ranked ordered,base,third;
 for(int y=0;y<N;y++)if(x!=y&&y!=omit){
   int r=0;for(int j=0;j<w;j++)r+=matrix[x][y].fee(e+j);
   ordered.take(w,y,r);
   int top=matrix[x][y].fee(e);
   int v=mn(top,N-e-w-3+fee[x][y]);
   base.take(w,y,v);
   third.take(w,y,2*v+top);
 }
 int prior=omit>=0?code[omit]:e?7:0;
 int val=mn(ordered.sum(w,prior)/w,third.sum(w,prior)/3);
 if(N<=53)val=mn(val,base.sum(w,prior)+cover[w]);
 return val;
}
// Values for a star on five partners omitting the first root.
// For every obligation the excluded position either fills it already,
// or is not a candidate hit. Thus req is independent of the omission.
static void secondaries(int y){
  Ranked r[3];int score[64][3];
  for(int x=0;x<N;x++)if(x!=y){
     int base=matrix[x][y].fee(1);
     int v=mn(base,N-9+fee[x][y]);
     int sum=0;for(int i=1;i<=5;i++)sum+=matrix[x][y].fee(i);
     score[x][0]=sum;score[x][1]=v;score[x][2]=2*v+base;
     for(int j=0;j<3;j++)r[j].take(6,x,score[x][j]);
  }
  for(int x=0;x<N;x++)if(x!=y){
    int b[3];
    for(int k=0;k<3;k++){
      auto &R=r[k];
      int sum=R.v[0]+R.v[1]+R.v[2]+R.v[3]+R.v[4];
      int hit=R.v[5];
      for(int j=0;j<3;j++)if(!(code[x]&(1<<j)))hit=mn(hit,R.req[j]);
      if(score[x][k]>=R.v[4])b[k]=sum-score[x][k]+hit;
      else b[k]=R.sum(5,code[x]);
    }
    second[x][y]=mn(sr[1][5],mn(b[0]/5,mn(b[1]+cover[5],b[2]/3)));
  }
}
// For each fixed root, maximize the best ordered payment over lists.
// The order is independent of the initial exclusion count e.
static void optimized(){
  int best[6][7]={};
  for(int x=0;x<N;x++){
     int perm[64],key[64],len=0;
     for(int y=0;y<N;y++)if(y!=x){
        auto &r=matrix[x][y];if(r.base>r.clip)__builtin_trap();
        int h=r.base-r.top;
        int v=len++;
        while(v>0&&key[v-1]<h){key[v]=key[v-1];perm[v]=perm[v-1];--v;}
        key[v]=h;perm[v]=y;
     }
     int dp[7][8],d[6][7]={};
     for(int l=0;l<7;l++)for(int m=0;m<8;m++)dp[l][m]=-big;
     dp[0][0]=0;
     for(int j=0;j<len;j++){
        int y=perm[j],hit=code[y];
        auto &r=matrix[x][y];
        for(int v=mn(j,5);v>=0;v--){
            int w=r.fee(v);
            for(int m=0;m<8;m++)
               dp[v+1][m|hit]=mx(dp[v+1][m|hit],dp[v][m]+w);
            for(int e=1;e<=5;e++)d[e][v+1]=mx(d[e][v+1],d[e][v]+r.fee(e+v));
        }
     }
     int first=0;
     for(int v=1;v<=6;v++){
        first=mx(first,dp[v][7]);best[0][v]=mx(best[0][v],first);
        for(int e=1;e<=5;e++){
            d[e][v]=mx(d[e][v],d[e][v-1]);
            best[e][v]=mx(best[e][v],d[e][v]);
        }
     }
     single[x]=mn(single[x],first);
     for(int y=0;y<N;y++)if(y!=x)second[y][x]=mn(second[y][x],d[1][5]);
  }
  for(int e=0;e<6;e++)for(int w=1;w<=6;w++)sr[e][w]=mn(sr[e][w],best[e][w]);
}
static void start(Price m[64][64],int n,int p,int a,int t,int z,int e,int q,int*tax){
 N=n;mid=p;matrix=m;
 W centre=less(n);
 for(int i=1;i<=a;i++){
   int j=e/i+1;
   if(j<=t&&(a-i+1)*(t-j+1)<=z)j=q/i+1;
   if(j<=t&&i+j-1<pop(centre))centre=less(p+j)^less(p-i+1);
 }
 for(int x=0;x<n;x++){
    code[x]=((centre&bit(x))?1:0)+(x<=p?2:0)+(x>=p?4:0);
    for(int y=x+1;y<n;y++){
       int b=gamma(x,y,tax);
       fee[x][y]=fee[y][x]=b;
       m[x][y].base=m[y][x].base=mn(m[x][y].base,n-4+b);
    }
 }
 for(int e=0;e<6;e++){
    int best=0;
    for(int w=1;w<=6;w++){
       for(int x=0;x<n;x++){
          int v=star(x,e,w);
          if(!e)single[x]=w==1?v:mx(single[x],v);
          best=mx(best,v);
       }
       sr[e][w]=mn(best,w*(n-4-e)-w*(w-1)/2+7);
    }
 }
 for(int y=0;y<n;y++)secondaries(y);
 optimized();
}
struct Cross{
 int raw[8];
 void add(int a,int b,int e,int mode){
   int x[64][64]={},y[64][8]={},y2[64][8]={};
   int den=mode==0?a*b:mode==1?3:4;
   int bias=mode==2?a*cover[b]+b*cover[a]:0;
   for(int i=0;i<N;i++)for(int j=i+1;j<N;j++){
      int r=0;
      if(mode==0){
         for(int s=0;s<a;s++)for(int t=0;t<b;t++)r+=matrix[i][j].fee(e+s+t);
      }else{
         int high=matrix[i][j].fee(e);
         int base=mn(high,N-e-a-b-2+fee[i][j]);
         r=base*(den-1)+high;
      }
      x[i][j]=x[j][i]=r;
   }
   for(int i=0;i<N;i++){
     Ranked v,w;
     for(int j=0;j<N;j++)if(i!=j){
        v.take(b,j,x[i][j]);
        w.take(a,j,x[i][j]);
     }
     for(int h=0;h<8;h++){y[i][h]=v.sum(b,h);y2[i][h]=w.sum(a,h);}
   }
   for(int h=0;h<8;h++){
     Ranked u,v,s;
     for(int i=0;i<N;i++){
        u.take(a,i,y[i][h]);v.take(b,i,y2[i][h]);
        s.take(a+b,i,mx(y[i][h],y2[i][h]));
     }
     int val=mn(mn(u.sum(a,h),v.sum(b,h)),s.sum(a+b,7)/2);
     raw[h]=mn(raw[h],(val+bias)/den);
   }
 }
 void setup(int a,int b,int e){
    for(int h=0;h<8;h++)raw[h]=big;
    add(a,b,e,0);add(a,b,e,1);
    if(N<=53)add(a,b,e,2);
 }
};
static Cross off1,off2;
static int meet1(int tail){
 int high=0;
 off1.setup(4,5,1);
 for(int x=0;x<N;x++)high=mx(high,mn(single[x],sr[0][6])+mn(tail,off1.raw[code[x]]));
 return high;
}
static int meet2(int tail){
 int high=0;
 off2.setup(4,4,2);
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y)
    high=mx(high,mn(single[x],sr[0][6])+second[x][y]+mn(tail,off2.raw[code[x]|code[y]]));
 return high;
}
}
