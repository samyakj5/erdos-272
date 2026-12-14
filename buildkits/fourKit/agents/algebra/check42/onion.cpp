using U=unsigned long long;
constexpr int Q=8, MAXN=32, BLOCKS=64, CAND=64*BLOCKS, GMAX=100, CMAX=1200, DEPTH=256;
static int max(int a,int b){return a>b?a:b;}
static int gcd(int a,int b){while(b){int z=a%b;a=b;b=z;}return a;}
int n,p,candidates,blocks;
int C(int k){ return k*(k-1)*(k-2)/6; }
int N(int k){ return C(k)-(k-1)*(k-1)/4; }
int H(int k){ return k-2-k%2; }
int b(int d){return (n+d-1)/d;}
int first(U mask){return __builtin_ctzll(mask);}
U low(U x){return x&-x;}
bool ap(U mask){
 if(!mask)return false;
 auto x=low(mask);mask-=x;
 if(!mask)return true;
 auto y=low(mask);
 int d=first(y)-first(x);
 while(mask){
  if(!(mask&y))return false;
  mask-=y;y<<=d;
 }
 return true;
}
U interval(int a,int z,int d){
 U m=0;
 for(int i=a;i<=z;i+=d)m|=U(1)<<i;
 return m;
}
int private_count(U mask){
 int f=0;
 for(U x=mask;x;x-=low(x))
  for(U y=x-low(x);y;y-=low(y))
   for(U z=y-low(y);z;z-=low(z)){
    int a=first(x),j=first(y),k=first(z),g=gcd(k-a,j-a);
    f+=bool(interval(a,k,g)&~mask);
   }
 return f;
}
struct Cell {U line; int cost; bool regular;};
struct Grid {int d,j,b;};
struct Candidate{U x; int wt,deg;};
struct Bag{
 U A[BLOCKS];
 bool any()const{
  for(int k=0;k<blocks;k++)if(A[k])return true;
  return false;
 }
 void set(int i){A[i>>6]|=U(1)<<(i&63);}
 void drop(int i){A[i>>6]&=~(U(1)<<(i&63));}
 void intersect(const Bag&B){for(int k=0;k<blocks;k++)A[k]&=B.A[k];}
};

static Candidate G[CAND];
static Bag adj[CAND];
static Cell cells[CMAX];
static Grid grids[GMAX];
static int gridCount,cellCount,need;
static unsigned char fit[CAND][CMAX];
static bool before(Candidate x,Candidate y){
 if(x.wt!=y.wt)return x.wt>y.wt;
 if(x.deg!=y.deg)return x.deg>y.deg;
 return x.x<y.x;
}
static bool init(){
 candidates=0;gridCount=0;cellCount=0;
 for(int k=5;k<=6;k++){
  U lim=U(1)<<n;
  for(U v=(U(1)<<k)-1;v<lim;){
   U m=v;
   U a=low(v),u=v+a;
   v=(((v^u)>>2)/a)|u;
   if(m<(U(1)<<p)||first(m)>p)continue;
   int r=private_count(m);
   if(0<r&&r<Q){if(candidates>=CAND)return false;G[candidates++]={m,Q-r,0};}
  }
 }

 blocks=(candidates+63)/64;
 for(int i=0;i<candidates;i++)
  for(int j=0;j<i;j++)if(ap(G[i].x&G[j].x))G[i].deg++,G[j].deg++;

 for(int i=0;i<candidates;i++){
  int j=i;auto v=G[i];
  while(j>0&&before(v,G[j-1])){G[j]=G[j-1];j--;}
  G[j]=v;
  adj[i]=Bag{};
 }
 for(int i=0;i<candidates;i++)
  for(int j=0;j<i;j++)if(ap(G[i].x&G[j].x))adj[i].set(j),adj[j].set(i);
 int sz=0;
 for(int d=1;d*4<n;d++)for(int j=0;j<d;j++){
  int w=b(d);w=(n+d-1-j)/d;
  if(w<5)continue;
  Grid grid{d,j,w};
  int rate=d==1?4:(d==2||d==3||d==5||d==7)?5:0;
  for(int x=w-2;x>=0;x--)for(int y=x+1;y<w;y++){
    int a=j+d*x,z=j+d*y;
    if(sz>=CMAX)return false;cells[sz]={interval(a,z,d),rate*H(y-x+1),y-x>=4&&a<=p&&p<=z};
    sz++;
  }
  if(gridCount>=GMAX)return false;grids[gridCount++]=grid;
 }

 cellCount=sz;
 for(int i=0;i<candidates;i++)
   for(int k=0;k<sz;k++)fit[i][k]=cells[k].regular&&ap(cells[k].line&G[i].x);
 need=5*(Q*(n*(n-1)/2+(n+3)/4+1)-N(n));
 const int primes[4]={2,3,5,7};
 for(int d:primes)for(int e:primes)if(d<e)need-=5*N(b(d*e));
 return true;
}
static int basic(const unsigned char *M){
 int active[MAXN]={};
 int k=0;
 for(int w=0;w<gridCount;w++){ const auto&g=grids[w];
  int dp[MAXN]={};
  for(int x=g.b-2;x>=0;x--){
   for(int i=g.b-2;i>x;i--)dp[i]=max(dp[i],dp[i+1]);
   dp[x]=dp[x+1];
   int fee=0;
   for(int y=x+1;y<g.b;y++){
    const auto &a=cells[k];
    fee+=(M[k]?5*Q:0)-a.cost;
    dp[y]+=fee;
    k++;
   }
  }

  for(int r=0;r<g.b;r++)active[g.d]=max(active[g.d],dp[r]);
 }
 int r=0;
 for(int d=1;4*d<n;d++)r+=active[d];
 return r;
}

static int ord[MAXN*MAXN][6];
static void cells0(){
 int k=0;
 for(int x=n-2;x>=0;x--)for(int y=x+1;y<n;y++){
   int gap=y-x;
   for(int t=0;t<6;t++){
    int v=H(gap+1)*99;
    if(x%2==y%2&&x%2==t%2)v-=100*H(gap/2+1);
    if(x%3==y%3&&x%3==t%3)v-=100*H(gap/3+1);
    if(x%6==y%6&&x%6==t)v+=100*H(gap/6+1);
    ord[k][t]=v;
   }
   k++;
 }
}
static int value(const unsigned char *M){
 int active[6][6]={};
 int k=n*(n-1)/2;
 for(int w=1;w<gridCount;w++){
  auto g=grids[w];
  int dp[MAXN]={};
  for(int x=g.b-2;x>=0;x--){
   for(int y=g.b-2;y>x;y--)dp[y]=max(dp[y],dp[y+1]);
   dp[x]=dp[x+1];
   int acc=0;
   for(int y=x+1;y<g.b;y++){
    acc+=(M[k]?5*Q:0)-cells[k].cost;
    dp[y]+=acc;
    k++;
   }
  }
  for(int i=0;i<g.b;i++)active[g.d][g.j]=max(active[g.d][g.j],dp[i]);
 }
 int step5=0;
 for(int i=0;i<5;i++)step5=max(step5,active[5][i]);
 int table[MAXN][6]={};
 k=0;
 for(int x=n-2;x>=0;x--){
   for(int y=n-2;y>x;y--)for(int j=0;j<6;j++)table[y][j]=max(table[y][j],table[y+1][j]);
   for(int j=0;j<6;j++)table[x][j]=table[x+1][j];
   int row[6]={};
   for(int y=x+1;y<n;y++){
     int earn=M[k]?100*Q:0;
     for(int j=0;j<6;j++){
      row[j]+=earn-ord[k][j];
      table[y][j]+=row[j];
     }
     k++;
   }
 }
 int best=0;
 for(int j=0;j<6;j++){
   int w=0;
   for(int a=0;a<n;a++)w=max(w,table[a][j]);
   int z=active[2][j%2]+active[3][j%3]+max(active[4][j%2],active[4][2+j%2])+step5;
   best=max(best,w/20+z);
 }
 return best;
}
static int visitCount,limit;
static int freq[DEPTH];
static unsigned char allowed[DEPTH][CMAX];
struct Entry{int idx,total;};
static Entry sequence[DEPTH][CAND];
static int threshold;
static int limits[DEPTH][CAND];
static int steps[DEPTH][CAND];
static bool walk(Bag avail,int bill,int goal,int depth){
 if(depth>=DEPTH-1)return false;
 ++visitCount;freq[depth]++;
 if(visitCount>limit||5*bill>=goal)return false;
 Entry* order=sequence[depth]; int k0=0;
 auto M=allowed[depth];
 Bag pending=avail;
 int sum=0;
 while(pending.any()){
  Bag color=pending;
  bool initial=true;
  for(int b=0;b<blocks;b++){
   while(color.A[b]){
    int i=64*b+first(color.A[b]);
    if(initial){sum+=G[i].wt;initial=false;}
    order[k0++]={i,sum};
    pending.drop(i);color.drop(i);
    for(int k=b;k<blocks;k++)color.A[k]&=~adj[i].A[k];
   }
  }
 }
 if(5*(bill+sum)<goal)return true;
 if(depth<threshold){
   int* L=limits[depth];
   int* R=steps[depth];
   for(int z=0;z<k0;z++){
    int i=order[z].idx;
    auto A=allowed[depth+1];
    for(int k=0;k<cellCount;k++)A[k]=M[k]&fit[i][k];
    L[i]=need-value(A);
    int j=z;
    while(j>0&&L[R[j-1]]<L[i]){R[j]=R[j-1];--j;}
    R[j]=i;
   }
   int upper=sum;
   for(int z=0;z<k0;z++){
    int i=R[z];avail.drop(i);
    if(5*(bill+upper)<L[i])continue;
    Bag sub=avail;sub.intersect(adj[i]);auto A=allowed[depth+1];
    for(int k=0;k<cellCount;k++)A[k]=M[k]&fit[i][k];
    if(!walk(sub,bill+G[i].wt,L[i],depth+1))return false;
   }
   return true;
 }
 for(int z=k0-1;z>=0;z--){
  auto [i,upper]=order[z];
  if(5*(bill+upper)<goal)break;
  avail.drop(i);
  auto A=allowed[depth+1];
  for(int k=0;k<cellCount;k++)A[k]=M[k]&fit[i][k];
  int val=need-value(A);
  if(5*(bill+upper)<val)continue;
  Bag subset=avail;subset.intersect(adj[i]);
  if(!walk(subset,bill+G[i].wt,val,depth+1))return false;
 }
 return true;
}

extern "C" int scaffold(int a,int b,int cap,int*out){
 n=a;p=b;limit=cap;visitCount=0;
 if(n<18||n>24||p<0||p>=n||limit<=0||limit>1000000000||!init())return -1;
 for(int i=0;i<DEPTH;i++)freq[i]=0;
 Bag root{};
 for(int i=0;i<candidates;i++)root.set(i);
 for(int k=0;k<cellCount;k++)allowed[0][k]=cells[k].regular;
 need-=5*out[1];cells0();int val=need-value(allowed[0]);
 threshold=out[0];bool ok=walk(root,0,val,0);
 out[0]=candidates;out[1]=val;out[2]=visitCount;
 for(int i=0;i<DEPTH;i++)out[3+i]=freq[i];
 return int(ok);
}
