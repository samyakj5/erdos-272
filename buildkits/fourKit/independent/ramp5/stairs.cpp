namespace mark {
using W=unsigned long long;
static inline int low(W x){return __builtin_ctzll(x);}
static inline int high(W x){return 63-__builtin_clzll(x);}
static inline W bit(int x){return W(1)<<x;}
static inline W less(int x){return bit(x)-1;}
static inline int mn(int a,int b){return a<b?a:b;}
static inline int mx(int a,int b){return a>b?a:b;}
static inline int gc(int a,int b){while(b){int c=a%b;a=b;b=c;}return a<0?-a:a;}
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
static int cz[64][64];
static Levy charge[64][64][64];
static W ray[64][64];
static void plan(int n,int x,int y){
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
     for(W t=s;t;t&=t-1){
       int d=low(t),cost=0,w=g/d;
       for(W q=pm;q;q&=q-1){int k=d*low(q);if(k<=g&&s&bit(k))cost+=2;}
       if(!cost)continue;
       if(w<=x)m|=bit(x-w),fee+=cost;
       if(y+w<n)m|=bit(y+w),fee+=cost;
     }
     charge[x][y][cnt++]={m,fee};
   }
   cz[x][y]=cnt;
}
static int hullmark(int x,int y,int n,int k,W marks,int tax){
   if(!marks)return tax;
   int best=tax,g=y-x;W fixes=bit(x)|bit(y);
   for(int d=1;d<=g;d++)if(g%d==0){
      int len=mx(k-1,g/d+1);
      if(d*(len-1)>=n)continue;
      int lo=mx(0,len-1-(n-1-x)/d);
      int hi=mn(len-1-g/d,x/d);
      if(lo>hi)continue;
      W b=(ray[d][len]<<(x-hi*d));
      for(int i=hi;i>=lo;i--,b<<=d){
        if(!(marks&~b))continue;
        W t=b&~fixes;
        int r=pop(marks&~b);
        for(int u=0;u<cz[x][y];u++){
           Levy v=charge[x][y][u];
           int q=v.bonus-pop(v.m|t)+r-pop((marks&~b)&v.m);
           best=mx(best,q);
        }
      }
   }
   return best;
}
static int mandatory(int x,int y,int n,int k,W marks,W obs){
   marks&=~obs;
   int best=-999,g=y-x;W fixes=bit(x)|bit(y);
   for(int u=0;u<cz[x][y];u++){
      Levy v=charge[x][y][u];
      best=mx(best,v.bonus-pop(v.m|obs));
   }
   if(!marks)return best;
   for(int d=1;d<=g;d++)if(g%d==0){
      int len=mx(k-1,g/d+1);
      if(d*(len-1)>=n)continue;
      int lo=mx(0,len-1-(n-1-x)/d);
      int hi=mn(len-1-g/d,x/d);
      if(lo>hi)continue;
      W b=(ray[d][len]<<(x-hi*d));
      for(int i=hi;i>=lo;i--,b<<=d){
        if(!(marks&~b))continue;
        W t=(b&~fixes)|obs;
        int r=pop(marks&~b);
        for(int u=0;u<cz[x][y];u++){
           Levy v=charge[x][y][u];
           int q=v.bonus-pop(v.m|t)+r-pop((marks&~b)&v.m);
           best=mx(best,q);
        }
      }
   }
   return best;
}
static void init(int n){
 if(lastN==n)return;
 for(int i=1;i<n;i++)for(int j=1;(j-1)*i<n;j++)ray[i][j]=ray[i][j-1]|bit((j-1)*i);
 int wt[64];for(int i=1;i<n;i++)wt[i]=width(i);
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
   plan(n,x,y);int *v=price[x][y];v[0]=0;
   for(int t=0;t<n;t++)v[t+1]=v[t]+wt[gc(y-x,t-x)];
 }
 lastN=n;
}
}
using W=unsigned long long;int max(int x,int y){return x<y?y:x;}int min(int x,int y){return x<y?x:y;}
int mn(int a,int b,int c){return min(a,min(b,c));}int mx(int a,int b,int c){return max(a,max(b,c));}
W bit(int x){return 1ULL<<x;}W less(int x){return bit(x)-1;}W rng(int x,int y){return less(y+1)^less(x);}
int card(W x){return __builtin_popcountll(x);}int low(W x){return __builtin_ctzll(x);}int high(W x){return 63-__builtin_clzll(x);}
int C(int n){return n*(n-1)/2;}
bool ap(W s){if(!s)return false;s>>=low(s);if(s==1)return true;int d=low(s-1);return ((s-1)&~(s<<d))==0;}
int eta(int K,int x,int y,int n,int c){
  if(y<x)return eta(K,y,x,n,c);
  int g=y-x;
  if(x<g||n-1-y<g)return 0;
  if((K==4||K==5)&&(g==6||g==12||g==18))return 1;
  if(K==6&&g==12)return 1;
  return 0;
}
struct Ledger {
   W row,al[2],al3[3];int spec,spec3,a,b,d,delta,before,after,i1,j1,i2,j2,i3,j3,offset,end,point;
};
static int headP[64][64],predP[5000000],refP[5000000];static W ordinaryObs[64][64];
static Ledger outside[500000];static int numB;
static Ledger labels[200000],lists[60000],triple[64][64];
static int loc[5000000],active[60000],nl,ny,pos;
struct Save { W marks,obs;int x,y,n,k,hull,fixed; };
static Save cache[262144];


struct Board{
 int d3max,d3new,d3res;W grid3,admit3,oblige3;
 int d2max,d2new,d2res;W baseGrid,admit,oblige;
 int n,h,c,p,goal,ct,limit;const int* guard;
 int Left[64],Right[64],lB[64],rB[64],S[64][64],Q[64][64];
 int possible[64],stack[64],left[64],right[64],free[64][64],allow[64][64],cost[64][64],hit[64][4],rows[64][4],inside[64],through[64],exception[64],open[64][64],owed[64][64];
 int bad[64],degree[64],height[64];int worst[16];
 int area(int x,int y){return x<0||y>=n?0:S[min(x,p)][max(y,p)];}
 int uncovered(int x,int y){return x<0||y>=n?0:Q[min(x,p)][max(y,p)];}
 int largest(int x,int y){return right[min(x,y)];}
 int smallest(int x,int y){return left[max(x,y)];}
 int pairfree(int x,int y){return largest(x,y)>=max(x,y)&&smallest(x,y)<=min(x,y);}
 void init(){
   for(int i=0;i<=p;i++)for(int j=n-1;j>=p;j--){
      int d=j-i+1;int e=d>=4&&((i<=c&&j>=c)||d>=h);
      S[i][j]=e+area(i-1,j)+area(i,j+1)-area(i-1,j+1);
   }
 }
 bool set(int r,int a,int b){return a>=0&&b<n&&pairfree(a,b)&&smallest(a,b)<=r&&r<=largest(a,b);}
 bool may(W a){
   if(low(a)>p||high(a)<p)return false;
   if(ap(a))return true;
   int x=low(a);a&=a-1;int y=low(a);a&=a-1;
   for(;a;a&=a-1) {
      int z=low(a);
      if(y-x!=z-y&&right[x]>=z)return false;
      x=y;y=z;
   }
   return true;
 }
 void add(W s,int x){
    if(!may(s))return;
    if(x!=c&&s&bit(c))return;
    exception[x]++;
 }
 void setup(int i,int* vals,int* top){
   for(int j=0;j<i;j++){
      int a=vals[j];
      for(int k=0;k<3;k++)if(a>top[k]){int b=top[k];top[k]=a;a=b;}
   }
 }
 int rootrate(int x,int count){
   int k=0,result=0;
   for(int i=0;i<count;i++){
      int t=0;
      for(int y=0;y<n;y++)if(y!=x&&(x==c||y!=c)){
         int pay=min(cost[x][y],allow[x][y]-i);
         int j=k++;
         while(j>0&&stack[j-1]<pay){stack[j]=stack[j-1];j--;}
         stack[j]=pay;
      }
      result+=stack[0];k=0;
   }
   return result;
 }
 int singles(int x,int j){
   int target=x==c?h:3;
   int total=0,k=0;
   for(int y=0;y<n;y++)if(y!=x&&(x==c||y!=c)) {
       if(allow[x][y]<=0)continue;
       int s=0;
       for(int v=0;v<target;v++)s+=min(cost[x][y],allow[x][y]-j-v);
       int i=k++;
       while(i>0&&stack[i-1]<s){stack[i]=stack[i-1];i--;}
       stack[i]=s;
   }
   for(int i=0;i<target;i++)total+=stack[i];
   return total/target;
 }
 int miss(int i,int j){
    int m=mn(c,i,j),M=mx(c,i,j);
    if(m>p||M<p)return n*n;
    if(i==p||j==p||c==p)return 0;
    int a=mn(c>p?c:n,i>p?i:n,j>p?j:n),b=mx(c<p?c:-1,i<p?i:-1,j<p?j:-1);
    // Eligible candidates with b<left<=p and p<=right<a.
    return uncovered(p,p)-uncovered(b,p)-uncovered(p,a)+uncovered(b,a);
 }
 int merit;int needs[64][64];
 int cover(){
   W used[64]={};
   int t=0;
   for(int d=1;3*d<n;d++){
      int count=0,maxreg=0;
      if(d==1){
        for(int i=0;i<=min(p,c);i++)for(int j=max(c,p);j<n-Right[i];j++)if(j-i>=3){
           int x=i==c?j-1:i,y=j==c?i+1:j;
           if(right[min(x,c)]>=max(y,c))continue;
           W m=bit(x)|bit(c)|bit(y);
           if(!(m&~baseGrid)||!(m&~grid3))continue;
           used[x]|=bit(y);t++;
        }
        continue;
      }
      int r=c%d;
      int s=stages[d][r],e=ends[d][r];
      if(d==2&&d2res>=0){
          if(d2res!=r||d2new==0)continue;
          s=e-d2new;
      }
      else if(d==3&&d3res>=0){
          if(d3res!=r||d3new==0)continue;
          s=e-d3new;
      }
      else {
          for(int i=0;i<d;i++)if(i!=r)maxreg=max(maxreg,ends[d][i]-stages[d][i]);
      }
      int quota=e-s-maxreg;
      for(int i=s;i<e&&count<quota;i++){
         W cell=grids[i];if(!(cell&bit(c)))continue;
         int a=low(cell),b=high(cell),x=a==c?b-d:a,y=b==c?a+d:b;
         W m=bit(x)|bit(c)|bit(y);
         if((used[x]&bit(y))||right[min(x,c)]>=max(y,c)||!(m&~baseGrid)||!(m&~grid3))continue;
         used[x]|=bit(y);t++;count++;
      }
   }
   return t;
 }
 int eval(int baseline){
   for(int x=0;x<n;x++){left[x]=n;right[x]=-1;exception[x]=0;}
   for(int i=0;i<=p;i++)if(Left[i]<n-p){
       right[i]=n-1-Left[i];
       int y=right[i];
       for(int j=p;j<=y;j++)left[j]=min(left[j],i);
   }
   for(int i=0;i<=p;i++)left[i]=left[p];
   for(int j=p;j<n;j++)right[j]=right[p];
   for(int x=0;x<n;x++){
     int avo=x!=c;
     int free=C(n-1-avo);
     for(int y=0;y<n;y++)if(y!=x&&(!avo||y!=c)){
        int i=min(x,y),j=max(x,y);
        int lim=n*2;
        if(pairfree(i,j)){
            int a=left[j],b=right[i];
            lim=n-1-b+a-(avo&&(c<a||c>b))+guard[i*n+j];
            int t=max(0,b-y)-int(x>y&&x<=b)-int(avo&&c>y&&c<=b);
            free-=t;
        }
        cost[x][y]=lim;allow[x][y]=n-(avo?h:3)+eta(avo?h:4,x,y,n,c);
     }
     for(int d=-n/2;d<=n/2;d++)if(d&&x+d>=0&&x+d<n&&x+2*d>=0&&x+2*d<n){
        W z=bit(x)|bit(x+d)|bit(x+2*d);
        if(x-2*d>=0&&x-2*d<n)add(z|bit(x-2*d),x);
        if(x+4*d>=0&&x+4*d<n){
           int m=exception[x];W q=z|bit(x+4*d);
           add(q,x);
           if(exception[x]==m&&(avo?h:4)<=6&&x+6*d>=0&&x+6*d<n)add(q|bit(x+3*d)|bit(x+6*d),x);
        }
     }
     if(baseGrid&bit(x)){
       W yy=baseGrid&~bit(x)&(avo?~bit(c):~W(0));
       for(;yy;yy&=yy-1){
          int y=low(yy);
          for(W zz=yy&(yy-1);zz;zz&=zz-1){
             int z=low(zz);
             if(right[min(x,y)]<max(x,z))free--;
          }
       }
     }
     if(grid3&bit(x)){
       W yy=grid3&~bit(x)&(avo?~bit(c):~W(0));
       for(;yy;yy&=yy-1){
          int y=low(yy);
          for(W zz=yy&(yy-1);zz;zz&=zz-1){
             int z=low(zz);
             if(right[min(x,y)]<max(x,z)&&((bit(x)|bit(y)|bit(z))&~baseGrid))free--;
          }
       }
     }
     inside[x]=(free+exception[x])/2;
     if(x==c){
       merit=free+exception[x];
       through[x]=min(inside[x],singles(x,0));
       through[x]=min(through[x],h*(n-3)-C(h)+(n<=24?1:h));
     }else{
       degree[x]=min(inside[x],singles(x,0));
       height[x]=min(inside[x],singles(x,1));
     }
   }
   int base=0,grid=0;
   for(int x=0;x<n;x++)if(x!=c){
      base=max(base,degree[x]);
      int v=0,w=0;
      for(int y=0;y<n;y++)if(y!=c&&y!=x){
         int a=cost[x][y],b=allow[x][y];
         int q=min(a,b-1)+2*min(a,b-2)+min(a,b-3);
         if(q>=v){w=v;v=q;}else w=max(w,q);
      }
      grid=max(grid,(v+w)/2);
   }
   int best=base+grid;
   for(int i=0;i<=p;i++)for(int j=n-1;j>=p;j--){
      int d=j-i+1;int e=d>=4&&((i<=c&&j>=c)||d>=h)&&n-1-j>=Right[i];
      Q[i][j]=e+uncovered(i-1,j)+uncovered(i,j+1)-uncovered(i-1,j+1);
   }
   for(int j=p;j<n;j++) {
      int k=-1;
      for(int i=0;i<=p;i++)if(right[i]>=p&&uncovered(i,j)==0)k=max(k,right[i]);
      needs[0][j]=k<0;needs[p+1][j]=1;
      for(int i=0;i<p;i++)needs[i+1][j]=k<0||uncovered(i,k)>0;
   }
   int v=through[c]+best+baseline-goal;
   if(v>0){merit-=cover();v=min(v,merit+2*(best+baseline-goal)-1);}
   worst[0]=v;worst[1]=through[c];worst[5]=best;worst[6]=baseline;
   return v;
 }
 static int duo(int x,int y){int a=x,b=y;while(b){int t=a%b;a=b;b=t;}return a<0?-a:a;}
 static bool spanned(int i,int j,int z,W X){
    int d=duo(i-j,i-z);
    for(int a=mn(i,j,z);a<=mx(i,j,z);a+=d)if(!(X&bit(a)))return false;
    return true;
 }
 int phi;const int *tax,*clip;
 int app(int n,int j){return n<4?0:n==4?1:(n+1)*(n+1)/4-6;}
 int total[64][64],rates[64][64][4];
 W use[64][64];
 static int edges(int v){return v*(v-1)/2;}
 int charge(int i,int j,int pos){
    int a=min(i,j),b=max(i,j);
    return min(min(cost[i][j],allow[i][j]-pos),(total[a][b]-pos)/2);
 }
 int lost(int a,int b){
    if(a==p||b==p)return 0;
    return uncovered(p,p)-uncovered(a,p)-uncovered(p,b)+uncovered(a,b);
 }
 int debit(const Ledger& o){
    if(o.delta>=n*n||d2res<0)return o.delta;
    if(oblige&&!(o.al[d2res]&oblige))return n*n;
    int r=o.delta-o.spec+d2new-card(o.al[d2res]&admit);
    if(d3res<0)return r;
    if(oblige3&&!(o.al3[d3res]&oblige3))return n*n;
    return r-o.spec3+d3new-card(o.al3[d3res]&admit3);
 }
 bool ok(const Ledger& o,int budget) {
    if(o.delta>=n*n||!needs[o.before+1][o.after])return false;
    int extra=debit(o);
    if(extra>budget)return false;
    int debt=lost(o.before,o.after);
    return debt+extra<=budget &&
      (o.i1<0||right[o.i1]<o.j1) &&
      (o.i2<0||right[o.i2]<o.j2) &&
      (o.i3<0||right[o.i3]<o.j3);
 }
 int tightened(int room,int baseline,int maxcost){
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
       total[i][j]=0;use[i][j]=0;headP[i][j]=-1;
    }
    int twice[64][64]={};
    for(int k=0;k<nl;k++){
       const Ledger& o=labels[k];
       if(!ok(o,room))continue;
       W z=bit(o.point);
       for(int w=o.offset;w<o.end;w++){
          int d=loc[w],a=d>>7,b=(d>>1)&63;
          if(d&1)twice[a][b]++;
          else {use[a][b]|=z;predP[w]=headP[a][b];refP[w]=k;headP[a][b]=w;}
       }
    }
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++) {
       int k=(x==c||y==c)?4:h;
       int m=(x==c||y==c)?n:n-1;
       W marks=use[x][y];

       W occupied=(x==c||y==c)?0:bit(c);
       if((baseGrid&bit(x))&&(baseGrid&bit(y)))occupied|=baseGrid;
       if((grid3&bit(x))&&(grid3&bit(y)))occupied|=grid3;
       if(pairfree(x,y))occupied|=rng(left[y],right[x]);
       if((y-x)%2==0)occupied|=bit((x+y)/2);
       if(2*x>=y)occupied|=bit(2*x-y);
       if(2*y-x<n)occupied|=bit(2*y-x);
       occupied&=~(bit(x)|bit(y));ordinaryObs[x][y]=occupied;
       W hash=marks*879674581ULL+occupied*15485863ULL+unsigned(317*x+7919*y);
       auto& entry=cache[(hash^(hash>>18)^(hash>>36))&262143];
       if(entry.n!=n||entry.k!=k||entry.x!=x||entry.y!=y||entry.marks!=marks||entry.obs!=occupied){
           entry={marks,occupied,x,y,n,k,mark::hullmark(x,y,n,k,marks,tax[n*x+y]),mark::mandatory(x,y,n,k,marks,occupied)};
       }
       total[x][y]=min(card(marks)+m-k+2+clip[n*k+y-x]+twice[x][y],m-2+entry.hull);
       int room=(n-2+entry.fixed)/2;
       if(y!=c)cost[x][y]=min(cost[x][y],room);
       if(x!=c&&y!=c)cost[y][x]=min(cost[y][x],room);
       else if(y==c)cost[c][x]=min(cost[c][x],room);

    }
    for(int x=0;x<n;x++)if(x!=c)for(int y=0;y<n;y++)if(y!=c&&x!=y){
       for(int k=0;k<4;k++)rates[x][y][k]=charge(x,y,k);
    }
    int adj[64];int len=0;
    for(int x=0;x<n;x++)if(x!=c){
       int m=0;for(int k=0;k<h;k++)m+=charge(c,x,k);
       adj[x]=m;int a=len++;while(a>0&&stack[a-1]<m){stack[a]=stack[a-1];a--;}stack[a]=m;
    }
    int bill=0;for(int a=0;a<h;a++)bill+=stack[a];
    through[c]=min(through[c],bill/h);
    int ans=0,fs[64]={},ts[64]={};
    for(int i=0;i<ny;i++){
      const Ledger& o=lists[i];
      if(ok(o,room))active[ans++]=i;
    }
    for(int x=0;x<n;x++)if(x!=c){
        int best=0;
        for(int i=0;i<ans;i++){
           const Ledger& o=lists[active[i]];
           if(o.row&bit(x))continue;
           int a=o.a,b=o.b,d=o.d;
           int v=0;
           for(int t=0;t<3;t++)v+=rates[x][a][t]+rates[x][b][t]+rates[x][d][t];
           best=max(best,v/3);
        }
        degree[x]=min(degree[x],best);
        height[x]=min(height[x],best);
    }
    for(int x=0;x<n;x++)if(x!=c)savedAdj[x]=adj[x];savedRoom=room;activeCount=ans;int base=through[c],baseNet=0,baseR=0;
    for(int i=0;i<=p;i++)if(i!=c)for(int j=p;j<n;j++)if(j!=c&&((i==p)==(j==p))){
       int d=lost(i,j);
       if(d>room||!needs[i+1][j])continue;
       W ok=less(n)&~bit(c)&~rng(i,j);
       if(i!=j&&pairfree(i,j)){
          if(i<c&&c<j){} // No other point between consecutive terms.
          int step=j-i;
          W mask=0;
          for(int y=i-step;y>=left[j]&&y!=c;y-=step)mask|=bit(y);
          for(int y=j+step;y<=right[i]&&y!=c;y+=step)mask|=bit(y);
          ok&=~rng(left[j],right[i])|mask;
       }
       if((baseGrid&&!(baseGrid&(ok|bit(i)|bit(j))))||(grid3&&!(grid3&(ok|bit(i)|bit(j)))))continue;
       int cnt=h-(i==j?1:2);
       if(card(ok)<cnt)continue;
       int t=0,v=adj[i]+(i==j?0:adj[j]);
       for(W z=ok;z;z&=z-1){
          int r=adj[low(z)],a=t++;
          while(a>0&&stack[a-1]<r){stack[a]=stack[a-1];a--;}
          stack[a]=r;
       }
       for(int q=0;q<cnt;q++)v+=stack[q];
       int u=min(base,v/h);
       baseNet=max(baseNet,u-d);baseR=max(baseR,u);
    }
    through[c]=min(through[c],baseR);
    int best=-100000,rawBest=-100000;
    int nb[64]={},ff[64][1024],ss[64][1024],dd[64][1024];
    int fee[64][64],top[64][64],first[64][64],second[64][64],third[64][64];
    for(int x=0;x<n;x++)if(x!=c)for(int y=0;y<n;y++)if(y!=x&&y!=c){
         int *f=rates[x][y];
         fee[x][y]=f[1]+2*f[2]+f[3];
    }
    for(int x=0;x<n;x++)if(x!=c)for(int y=x+1;y<n;y++)if(y!=c){
        int a=0,b=0,d=0;
        for(int z=0;z<n;z++)if(z!=x&&z!=y&&z!=c) {
          int q=fee[x][z]+fee[y][z];
          if(q>=a){d=b;b=a;a=q;}
          else if(q>=b){d=b;b=q;}
          else d=max(d,q);
        }
        first[x][y]=a;second[x][y]=b;third[x][y]=d;
    }
    for(int i=0;i<ans;i++){
       auto& o=lists[active[i]];
       int v[3]={o.a,o.b,o.d};
       int debt=debit(o)+lost(o.before,o.after);
       for(int j=0;j<3;j++){
          int x=v[j],y=v[j==0?1:0],z=v[j==2?1:2];
          int t=nb[x]++;if(t>=1024)__builtin_trap();ff[x][t]=y;ss[x][t]=z;dd[x][t]=debt;
       }
    }
    for(int i=0;i<ans;i++){
       auto& o=lists[active[i]];
       int v[3]={o.a,o.b,o.d};
       int debt=debit(o)+lost(o.before,o.after);
       for(int j=0;j<3;j++){
          int x=v[j],y=v[j==0?1:0],z=v[j==2?1:2];
          int u=first[y][z]+second[y][z]+min(0,third[y][z]-fee[y][x]-fee[z][x]);
          int q=degree[x]+u/4;
          if(d2res>=0&&q>best){
              for(int i=0;i<nb[x];i++){
                 int a=ff[x][i],b=ss[x][i];
                 if(a<=y||a==z||b==z)continue;
                 int S=fee[y][a]+fee[y][b]+fee[z][a]+fee[z][b];
                 int v=degree[x]+S/4;
                 int ax=max(debt,dd[x][i]);
                 rawBest=max(rawBest,v);
                 if(v-ax>best){best=v-ax;worst[2]=x;worst[3]=10*y+100*z;worst[4]=a*100+b;}
              }
              continue;
          }
          if(q>rawBest)rawBest=q;
          if(q-debt>best){best=q-debt;worst[2]=x;worst[3]=y;worst[4]=z;}
       }
    }
    int meritBest=best;
    best=min(best,rawBest+baseNet-through[c]);
    if(numB&&through[c]+best+baseline>goal&&d3res>=0){
        int root=0,net=0;
        for(int i=0;i<numB;i++){
           auto& o=outside[i];
           if(!ok(o,room))continue;
           int debt=debit(o)+lost(o.before,o.after);
           int x=0;for(W q=o.row;q;q&=q-1)x+=adj[low(q)];
           int s=min(through[c],x/h);
           root=max(root,s);net=max(net,s-debt);
        }
        through[c]=root;
        best=min(meritBest,rawBest+min(baseNet,net)-root);
    }
    worst[1]=through[c];worst[5]=best;
    // best already deducted the loss of a proposed witness.
    int deficit=through[c]+best+baseline-goal;
    deficit=min(deficit,merit+meritBest+rawBest+2*(baseline-goal)-1);
    worst[0]=deficit;worst[7]=min(through[c]+rawBest+baseline-goal,merit+2*(rawBest+baseline-goal)-1);
    return deficit;
 }

 W grids[4096];
 int stages[64][64],ends[64][64];
 int extra(W s, Ledger& o) {
    int loss=0;
    for(int d=2;3*d<n;d++) {
       int best=0;
       for(int i=0;i<d;i++) {
          int v=0;if(d>3&&ends[d][i]-stages[d][i]<=best)continue;
          for(int j=stages[d][i];j<ends[d][i];j++)if(ap(grids[j]&s)){v++;if(d==2)o.al[i]|=bit(j-stages[d][i]);if(d==3)o.al3[i]|=bit(j-stages[d][i]);}
          best=max(best,v);
       }
       if(d==2)o.spec=d2max-best;if(d==3)o.spec3=d3max-best;
       loss+=app((n-1)/d+1,d)-best;
    }
    return loss-phi;
 }
 Ledger create(W s) {
    Ledger o={};o.delta=n*n;
    o.row=s;
    if(low(s)>p||high(s)<p)return o;
    o.before=high(s&less(p+1));o.after=low(s&~less(p));o.delta=extra(s,o);
    o.i1=o.i2=o.i3=-1;
    int a=low(s);s&=s-1;int b=low(s);s&=s-1;
    for(;s;s&=s-1) {
       int d=low(s);
       if(d-b!=b-a){
          if(o.i1<0){o.i1=a;o.j1=d;}
          else if(o.i2<0){o.i2=a;o.j2=d;}
          else {o.i3=a;o.j3=d;}
       }
       a=b;b=d;
    }
    return o;
 }
 bool prep(){
   int k=0;nl=ny=pos=0;numB=0;
   for(int d=2;3*d<n;d++)for(int i=0;i<d;i++){
      stages[d][i]=k;
      for(int a=i;a<=p;a+=d){
         W mask=0;
         for(int b=a;b<n;b+=d){
            mask|=bit(b);
            if(b<p||b-a<3*d||(!(mask&bit(c))&&b-a<(h-1)*d))continue;
            if(k>=4096)return false;
            grids[k++]=mask;
         }
      }
      ends[d][i]=k;
   }
   d2max=0;
   for(int i=0;i<2;i++){
      int s=stages[2][i],e=ends[2][i];
      if(e-s>63)return false;
      d2max=max(d2max,e-s);
      for(int j=s;j<e;j++)for(int k=j+1;k<e;k++)if(card(grids[k])>card(grids[j])){
         W temp=grids[k];grids[k]=grids[j];grids[j]=temp;
      }
   }
   d3max=0;d3res=-1;grid3=0;
   for(int i=0;i<3;i++){
      int s=stages[3][i],e=ends[3][i];
      if(e-s>63)return false;
      d3max=max(d3max,e-s);
      for(int j=s;j<e;j++)for(int k=j+1;k<e;k++)if(card(grids[k])>card(grids[j])){
         W temp=grids[k];grids[k]=grids[j];grids[j]=temp;
      }
   }
   d2res=-1;baseGrid=0;
   if(n<=25&&h<=6){
      for(W S=less(h);S<bit(n);){
         if(!(S&bit(c))&&low(S)<=p&&high(S)>=p){
            if(numB>=500000)return false;
            outside[numB++]=create(S);
         }
         W k=S&-S,t=S+k;
         S=t|(((t^S)>>2)/k);
      }
   }
   for(int x=0;x<n;x++)if(x!=c)for(int y=x+1;y<n;y++)if(y!=c){
      W a=bit(c)|bit(x)|bit(y);triple[x][y]=triple[y][x]=create(a);
      for(int z=y+1;z<n;z++)if(z!=c) {
         W b=a|bit(z);
         if(low(b)>p||high(b)<p)continue;
         if(ny>=60000)return false;
         Ledger& o=lists[ny++];o=create(b);o.a=x;o.b=y;o.d=z;
      }
   }
   for(int d=1;2*d<n;d++)for(int i=0;i+2*d<n;i++){
      W mask=0;
      for(int j=i;j<n;j+=d){
         mask|=bit(j);
         bool root=mask&bit(c);
         if(j-i<(root?2:h-2)*d)continue;
         for(W q=less(n)&~mask&~bit(c);q;q&=q-1){
           int z=low(q);W X=mask|bit(z);
           if(low(X)>p||high(X)<p||ap(X))continue;
           if(nl>=200000)return false;
           Ledger& o=labels[nl++];o=create(X);o.point=z;o.offset=pos;
           for(W q=mask;q;q&=q-1)for(W w=q&(q-1);w;w&=w-1){
              int a=low(q),b=low(w);
              if(root&&a!=c&&b!=c)continue;
              if(pos>=5000000)return false;
              loc[pos++]=(a<<7)+(b<<1)+spanned(a,b,z,X);
           }
           o.end=pos;
         }
      }
   }
   return true;
 }

 int activeCount,savedAdj[64],savedRoom;
 int tertiary(int x,int y,int t,W omit,W Y,W Z,W T){
   int d=duo(x-y,x-t);
   int a=mn(x,y,t),b=mx(x,y,t);
   W hull=0;
   for(int k=a;k<=b;k+=d)hull|=bit(k);
   if(hull&omit)return 1;
   for(int i=0;i<3;i++){
      W q=i==0?Y:i==1?Z:T;
      W hit=hull&q;
      if(card(hit)==3&&!ap(hit))return 1;
   }
   int n0=n-card(omit),K=max(h,card(hull)+1);
   if(n0<K)return 1;
   int val=n0-K+2;
   for(W i=hull;i;i&=i-1)for(W j=i&(i-1);j;j&=j-1){
      int r=low(i),s=low(j);
      val=min(val,n0-K+1+eta(K,r,s,n,c));
      val=min(val,charge(r,s,card(omit)-1));
   }
   return max(1,val);
 }
 int cells(int y,int z,W omit,W Y,W Z,W T){
    int v=charge(y,z,card(omit)-1);
    if(T&(bit(y)|bit(z)))return v;
    int s=0;
    for(W q=T&~omit;q;q&=q-1){
       int t=low(q);
       s+=tertiary(y,z,t,omit,Y,Z,T);
       if(s>=v)return v;
       omit|=bit(t);
    }
    return s;
 }

 // Index of the required nonordinary progressions at steps 4+ for a permitted row.
 struct Late { W mask[14][14]; };
 static inline void clear(Late& m){for(int d=4;d<=13;d++)for(int r=0;r<d;r++)m.mask[d][r]=0;}
 void later(Late& l,W row){
    clear(l);
    for(int d=4;3*d<n;d++)for(int r=0;r<d;r++)
     for(int j=stages[d][r];j<ends[d][r];j++)
       if(ap(row&grids[j]))l.mask[d][r]|=bit(j-stages[d][r]);
 }
 int lateLoss(Late* a,Late* b,Late* f){
    int s=0;
    for(int d=4;3*d<n;d++){
      int pos=0,best=0;
      for(int r=0;r<d;r++){
        pos=max(pos,ends[d][r]-stages[d][r]);
        best=max(best,card(a->mask[d][r]&b->mask[d][r]&f->mask[d][r]));
      }
      s+=pos-best;
    }
    return s;
 }
 int joint(const Ledger& a,const Ledger& b,const Ledger& t){
    int cost=d2new-card(admit&a.al[d2res]&b.al[d2res]&t.al[d2res])
            +d3new-card(admit3&a.al3[d3res]&b.al3[d3res]&t.al3[d3res]);
    int i=0,j=n-1;
    int x=lost(a.before,a.after)+lost(b.before,b.after)+lost(t.before,t.after)
       -lost(max(a.before,b.before),min(a.after,b.after))
       -lost(max(a.before,t.before),min(a.after,t.after))
       -lost(max(b.before,t.before),min(b.after,t.after))
       +lost(max(max(a.before,b.before),t.before),min(min(a.after,b.after),t.after));
    return cost+x;
 }

 struct Budget {
    W y,z,t,h,s2,s3; int slack;
    bool allowed(Ledger& o) const {
       W m=o.row;
       return ((m==y||ap(m&y))&&(m==z||ap(m&z))&&(m==t||ap(m&t))&&(m==h||ap(m&h)));
    }
 };
 int innerCap(int a,int b,W omit,const Budget& r){
    int x=min(a,b),y=max(a,b);W m=0;
    W o=ordinaryObs[x][y]|omit;
    W orig=use[x][y]&~o;
    for(int v=headP[x][y];v>=0&&m!=orig;v=predP[v]){
       auto& q=labels[refP[v]];
       W f=bit(q.point);
       if(!(orig&f)||(m&f)||(q.row&omit))continue;
       if(card(r.s2&~q.al[d2res])+card(r.s3&~q.al3[d3res])>r.slack)continue;
       if(!r.allowed(q))continue;
       m|=f;
    }
    int bill=mark::mandatory(x,y,n,4,m,o);
    return min(charge(a,b,card(omit)-int(a!=c&&b!=c)),(n-2+bill)/2);
 }
 int stepsCap(int x,W set,W omit,const Budget& b){
    int cost=0;
    for(W u=set;u;u&=u-1){
       int y=low(u);
       cost+=innerCap(x,y,omit,b);
       omit|=bit(y);
    }
    return cost;
 }
 bool survival(const Ledger& y,const Ledger& z,const Ledger& t,const Ledger& h,W allow2,W allow3,
               int root,int deg,int grid,int slack){
    Budget b{y.row,z.row,t.row,h.row,allow2,allow3,slack};
    int base=stepsCap(c,h.row,0,b);
    if(base<root-slack)return false;
    slack-=max(0,root-base);
    int x=low(y.row&z.row&~bit(c));
    b.slack=slack;
    int highbill=stepsCap(x,t.row&~bit(c),bit(c),b);
    if(highbill<deg-slack)return false;
    slack-=max(0,deg-highbill);
    b.slack=slack;
    W X=bit(x)|bit(c),a=y.row&~X,d=z.row&~X;
    int u[2]={low(a),high(a)},v[2]={low(d),high(d)};
    for(int i=0;i<2;i++)for(int j=0;j<2;j++){
       int cost=innerCap(u[i],v[j],X,b)
               +innerCap(u[1-i],v[j],X|bit(u[i]),b)
               +innerCap(u[i],v[1-j],X|bit(v[j]),b)
               +innerCap(u[1-i],v[1-j],X|bit(u[i])|bit(v[j]),b);
       if(cost<grid-slack)return false;
    }
    return true;
 }

 struct RootOption {int ix,score,net;};
 static int min2(int a,int b){return a<b?a:b;}
 int extraUnion(const Ledger& a,const Ledger& b,const Ledger& t,const Ledger& h){
    int x=0;
    for(int m=0;m<8;m++){
       int i=h.before,j=h.after;
       if(m&1)i=max(i,a.before),j=min(j,a.after);
       if(m&2)i=max(i,b.before),j=min(j,b.after);
       if(m&4)i=max(i,t.before),j=min(j,t.after);
       x+=(card(m)%2?-1:1)*lost(i,j);
    }
    return x;
 }
 bool enough(const Ledger& a,const Ledger& b,const Ledger& t,int delta,Late& A,Late& B,Late& T,int need,bool& ready,int deg,int grid) {
    if(!numB)return true;
    static RootOption pool[500000];static int count;
    if(!ready){
       ready=true;count=0;
       for(int i=0;i<numB;i++){
          auto& o=outside[i];
          if(!ok(o,savedRoom))continue;
          int score=0;
          for(W x=o.row;x;x&=x-1)score+=savedAdj[low(x)];
          score=min(through[c],score/h);
          int net=score-debit(o)-lost(o.before,o.after);
          pool[count++]={i,score,net};
       }
    }
    W mask2=admit&a.al[d2res]&b.al[d2res]&t.al[d2res];
    W mask3=admit3&a.al3[d3res]&b.al3[d3res]&t.al3[d3res];
    int share=joint(a,b,t);
    for(int i=0;i<count;i++){
       auto p=pool[i];
       if(p.net<need||p.score<need+delta)continue;
       auto& H=outside[p.ix];
       if(!ap(H.row&a.row)||!ap(H.row&b.row)||!ap(H.row&t.row))continue;
       int d=share+card(mask2&~H.al[d2res])+card(mask3&~H.al3[d3res]);
       if(p.score<need+d)continue;
       d+=extraUnion(a,b,t,H);
       if(p.score<need+d)continue;
       for(int k=4;3*k<n&&p.score>=need+d;k++){
          int mx=0,cap=0;
          for(int r=0;r<k;r++){
             cap=max(cap,ends[k][r]-stages[k][r]);
             W z=A.mask[k][r]&B.mask[k][r]&T.mask[k][r];
             int v=0;for(;z;z&=z-1)v+=ap(H.row&grids[stages[k][r]+low(z)]);
             mx=max(mx,v);
          }
          d+=cap-mx;
       }
       if(p.score>=need+d&&survival(a,b,t,H,mask2&H.al[d2res],mask3&H.al3[d3res],p.score,deg,grid,p.score-need-d))return true;
    }
    return false;
 }
 bool trim(int A) {
   bool ready=false;
   static Late lut[60000];static unsigned char loaded[60000];
   for(int i=0;i<activeCount;i++)loaded[i]=0;
   int need=goal-A-through[c]+1;
   int nb[64]={},idx[64][1024],debt[60000];
   for(int i=0;i<activeCount;i++){
     auto& row=lists[active[i]];
     debt[i]=debit(row)+lost(row.before,row.after);
     for(W s=row.row&~bit(c);s;s&=s-1){
        int x=low(s);
        if(nb[x]>=1024)__builtin_trap();idx[x][nb[x]++]=i;
     }
   }
   for(int x=0;x<n;x++)if(x!=c)for(int a=0;a<nb[x];a++)for(int b=0;b<a;b++){
      int ia=idx[x][a],ib=idx[x][b];
      W Y=lists[active[ia]].row,Z=lists[active[ib]].row;
      if(card(Y&Z)!=2)continue;
      int dy=max(debt[ia],debt[ib]);
      W X=bit(x)|bit(c),r=Y&~X,v=Z&~X;
      int y[2]={low(r),high(r)},z[2]={low(v),high(v)};
      int maxgrid=4*n;
      for(int u=0;u<2;u++)for(int w=0;w<2;w++){
        int bill=0;
        for(int i=0;i<2;i++)for(int j=0;j<2;j++)
           bill+=rates[y[i^u]][z[j^w]][1+i+j];
        maxgrid=min(maxgrid,bill);
      }
      if(maxgrid+degree[x]<need+dy)continue;
      for(int t=0;t<activeCount;t++){
        auto& row=lists[active[t]];
        W T=row.row;if(T&bit(x))continue;
        int delta=max(dy,debt[t]);
        if(maxgrid+degree[x]<need+delta)continue;
        if(!ap(T&Y)||!ap(T&Z))continue;
        int share=joint(lists[active[ia]],lists[active[ib]],row);
        if(maxgrid+degree[x]<need+share)continue;
        if(!loaded[ia])later(lut[ia],Y),loaded[ia]=1;
        if(!loaded[ib])later(lut[ib],Z),loaded[ib]=1;
        if(!loaded[t])later(lut[t],T),loaded[t]=1;
        delta=max(delta,share+lateLoss(&lut[ia],&lut[ib],&lut[t]));
        if(maxgrid+degree[x]<need+delta)continue;
        int v[3]={row.a,row.b,row.d};int deg=degree[x];
        for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(j!=i)
            deg=min(deg,rates[x][v[i]][0]+rates[x][v[j]][1]+rates[x][v[3-i-j]][2]);
        if(deg+maxgrid<need+delta)continue;
        int target=need+delta-deg,refGrid=maxgrid;
        for(int u=0;u<2;u++)for(int w=0;w<2;w++){
           int bill=0;
           for(int i=0;i<2;i++)for(int j=0;j<2;j++){
              W omit=X|(i?bit(y[u]):0)|(j?bit(z[w]):0);
              bill+=cells(y[i^u],z[j^w],omit,Y,Z,T);
           }
           if(bill<target)goto further;
           refGrid=min(refGrid,bill);
        }
        if(!enough(lists[active[ia]],lists[active[ib]],row,delta,lut[ia],lut[ib],lut[t],goal-A-deg-refGrid+1,ready,deg,refGrid))continue;
        worst[2]=x;worst[3]=(y[0]*100+y[1])*10000+z[0]*100+z[1];worst[4]=v[0]*10000+v[1]*100+v[2];
        return false;
        further: ;
      }
   }
   return true;
 }
 bool third(int A,int upper){
    for(int r=-1;r<3;r++){
       int l=r<0?0:stages[3][r],e=r<0?1:ends[3][r];
       for(int j=l;j<e;j++){
          int lost=r<0?d3max:d3max-e+j;
          if(lost>=upper)break;
          grid3=r<0?0:grids[j];d3res=r<0?0:r;d3new=d3max-lost;
          if(grid3&&baseGrid&&!(baseGrid&grid3))continue;
          oblige3=r<0?0:bit(j-l);admit3=r<0?0:~less(j-l);
          int a=A-lost;
          int req=eval(a); req=min(req,upper-lost);
          bool pass=req<=0;
          for(int z=0;!pass&&z<12;z++){
             if(tightened(req-1,a,req)<=0){pass=true;break;}
             if(worst[7]>=req)break;
             req=worst[7];
          }
          if(!pass&&!trim(a)){worst[6]=a;worst[2]+=100*(100+100*r+j-l);grid3=0;d3res=-1;return false;}
       }
    }
    grid3=0;d3res=-1;return true;
 }
 bool branch(int A,int upper){
    for(int r=-1;r<2;r++){
       int l=r<0?0:stages[2][r],e=r<0?1:ends[2][r];
       for(int j=l;j<e;j++){
          int lost=r<0?d2max:d2max-e+j;
          if(lost>=upper)break;
          baseGrid=r<0?0:grids[j];d2res=r<0?0:r;d2new=d2max-lost;
          oblige=r<0?0:bit(j-l);admit=r<0?0:~less(j-l);
          int a=A-lost;
          int req=eval(a); req=min(req,upper-lost);
          bool pass=req<=0;
          for(int z=0;!pass&&z<12;z++){
             if(tightened(req-1,a,req)<=0){pass=true;break;}
             if(worst[7]>=req)break;
             req=worst[7];
          }
          if(!pass&&!third(a,req)){worst[2]+=100000*(100+100*r+j-l);baseGrid=0;d2res=-1;return false;}
       }
    }
    baseGrid=0;d2res=-1;return true;
 }
 int rec(int* hold){
    if(++ct>limit){for(int i=0;i<=p;i++){hold[i]=Left[i];hold[i+32]=Right[i];}return 0;}
    int avail=0,weight=0;
    for(int i=0;i<=p;i++)avail+=Right[i];
    int A=area(p,p);
    for(int i=0;i<=p;i++){
       int j=n-Right[i];
       if(j<n)A-=area(i,j)-area(i-1,j);
    }
    int ret=eval(A);if(ret<=0)return 1;
    int undecided=0;
    for(int i=0;i<=p;i++)undecided+=Left[i]-Right[i];
    for(int k=0;k<(undecided>=32?2:undecided>=8?4:8);k++){
        if(tightened(ret-1,A,ret)<=0)return 1;
        if(worst[7]>=ret)break;
        ret=worst[7];
    }
    int previous[64];bool any=false;int row=0;
    for(int i=0;i<=p;i++){
       previous[i]=Left[i];
       if(Left[i]<n-p&&!uncovered(i,n-1-Left[i])){
           for(int a=0;a<i;a++)Left[a]=previous[a];
           return 1;
       }
       while(Left[i]>Right[i]&&uncovered(i,n-Left[i])>=ret){Left[i]--;any=true;row++;}
    }
    if(any){
       int z=rec(hold);for(int i=0;i<=p;i++)Left[i]=previous[i];return z;
    }
    if(undecided<=22&&branch(A,ret))return 1;
    int x=-1,y=-1;
    for(int i=0;i<=p;i++)for(int j=Right[i];j<Left[i];j++) {
       int a=0,b=0;
       for(int k=0;k<=i;k++)a+=max(0,min(Left[k],j+1)-Right[k]);
       for(int k=i;k<=p;k++)b+=max(0,Left[k]-max(j,Right[k]));
       int fee=mn(a+b,2*min(a,b)+5,n*n);

       if(fee>weight){weight=fee;x=i;y=j;}
    }
    if(x<0){for(int j=0;j<7;j++)hold[j]=worst[j];for(int j=0;j<=p;j++)hold[7+j]=Left[j];return -1;}
    int buff[64];
    for(int i=0;i<=p;i++)buff[i]=Left[i];
    for(int i=x;i<=p;i++)Left[i]=min(Left[i],y);
    int z=rec(hold);
    for(int i=0;i<=p;i++)Left[i]=buff[i];
    if(z!=1)return z;
    for(int i=0;i<=p;i++)buff[i]=Right[i];
    for(int i=0;i<=x;i++)Right[i]=max(Right[i],y+1);
    z=rec(hold);
    for(int i=0;i<=p;i++)Right[i]=buff[i];
    return z;
 }
};
extern "C" int stair(int n,int h,int c,int p,int g,int limit,const int *guard,int *hold,int phi,const int* tax,const int* clip){
 if(n>31||n<22||h!=4||p<0||p>=n||c<0||c>=n)return -2;
 mark::init(n);Board b;b.n=n;b.h=h;b.c=c;b.p=p;b.ct=0;b.goal=g;b.guard=guard;b.limit=limit;b.init();b.phi=phi;b.tax=tax;b.clip=clip;if(!b.prep())return -3;
 for(int i=0;i<=p;i++){b.Left[i]=n-p;b.Right[i]=0;}
 int a=b.rec(hold);hold[79]=b.ct;
 return a;
}

