// Consecutive-triple and quadruple charge. All positions are indexed from zero.
namespace {
int mn(int a,int b){return a<b?a:b;}
int mx(int a,int b){return a>b?a:b;}
void put(int *p,int k,int v){
    for(int i=0;i<k;i++)if(v>p[i]){int t=p[i];p[i]=v;v=t;}
}
struct Count{
 int n,A,T,o,Q,z,e,h,k,p,l,r;
 bool poss[70][70]={};
 int mmax[36][36],tmax[36][36];
 int total[70],pairs[70][70];
 int val[70][70],base[70][70],delta[70][70],jump[70][70];
 void prep(){
    for(int a=1;a<=Q;a++)for(int b=1;b<=Q;b++){
        if(a*b<=e){mmax[a][b]=tmax[a][b]=n;continue;}
        int t=0;
        for(int i=0;i<a;i++){
            int left=a-i;
            int right=(a*b-e+left-1)/left;
            if(right<=b)t=mx(t,i+b-right+1);
        }
        tmax[a][b]=t;
        int j=0;
        for(int i=1;i<=a+b-1;i++){
            j+=mn(i,a)-mx(0,i-b);
            if(j>e){mmax[a][b]=i;break;}
        }
    }
 }
 bool central(int x,int w,int y){
    if(x>=p||y<=p)return true;
    int a=mn(Q,p-x),b=mn(Q,y-p);
    int loss=w<p?mn(a,p-w)*b:mn(b,w-p)*a;
    return loss<=e;
 }
 bool candidate(int x,int w,int y){
    return x>=0&&y<n&&x<w&&w<y&&x+y!=2*w&&poss[x][y]&&central(x,w,y);
 }
 bool extension(int x,int w,int y){
    if(o>0)return true;
    if(2*x-w>=0||2*y-w<n)return true;
    for(int u=0;u<x;u++)if(candidate(u,x,w))return true;
    for(int u=y+1;u<n;u++)if(candidate(w,y,u))return true;
    return false;
 }
 void setup(){
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++){
       if(x<l||y>r)continue;
       if(x>=l&&y<=r){
          if(x>=p||y<=p)continue;
          if((x-l+1)*(r-y+1)>z)continue;
       }
       poss[x][y]=true;
    }
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++)if(poss[x][y]){
       int d=y-x,three=0,four=0,supply=0;
       bool used[70]={};
       for(int c=x+1;c<y;c++)if(candidate(x,c,y)&&extension(x,c,y)){
           three++;used[c]=true;
       }
       bool both=(d%4==0&&candidate(x+d/4,x+d/2,y)&&candidate(x,x+d/2,y-d/4));
       for(int b=1;2*b<d;b++)if(3*b!=d){
          if(candidate(x+b,x+2*b,y)){
             four++;used[x+b]=true;used[x+2*b]=true;
          }
          if(candidate(x,y-2*b,y-b)){
             four++;used[y-b]=true;used[y-2*b]=true;
          }
       }
       for(int c=x+1;c<y;c++)supply+=used[c];
       int limit=n;
       if(x<p&&p<y){
           int a=mn(Q,p-x),b=mn(Q,y-p);
           limit=mmax[a][b]+both;
           three=mn(three,tmax[a][b]);
       }
       if(x<d&&y+d>=n)three=mn(three,n-1-d);
       limit=mn(limit,mn(three+four,(supply+both+three)/2));
       int lo=mn(limit,k+(int)both),hi=mn(limit,h+(int)both);
       bool reaches=x-d>=0&&x%d<l;
       int tail=x+(n-1-x)/d*d;
       reaches=reaches||tail>r;
       int correction=mn(o,three);
       int B=mn(limit,2+(int)both);
       B+=mn(B,reaches?three:correction);
       lo+=mn(lo,reaches?three:correction);
       hi+=mn(hi,reaches?three:correction);
       limit+=mn(limit,reaches?three:correction);
       jump[x][y]=B;base[x][y]=lo;delta[x][y]=hi-lo;val[x][y]=limit-hi;
    }
 }
 int rooted(int rate,int type){
    int cols[70]={},rem=z,cap=0,out[70]={},extra=0;
    for(int x=0;x<n;x++){
       total[x]=0;
       for(int y=0;y<n;y++)pairs[x][y]=0;
    }
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++)if(poss[x][y]){
       int upper=base[x][y]+delta[x][y];
       int standard=mn(upper,jump[x][y]);
       int risk=mn(val[x][y],rate);
       int add=upper-standard+val[x][y]-risk;
       if(x>=l&&y<=r)cols[standard]++;else extra+=standard;
       if(!add&&!risk)continue;
       int d=y-x,a=x%d;
       for(int u=a;u<n;u+=d){
           out[u]+=add;total[u]+=risk;
           for(int v=a;v<n;v+=d)if(v!=u)pairs[u][v]+=risk;
       }
    }
    for(int t=6;t>0&&rem;t--){int u=mn(rem,cols[t]);cap+=u*t;rem-=u;}
    int both[2]={},ex=0;
    for(int u=0;u<n;u++){
       int best[11]={};
       for(int v=0;v<n;v++)put(best,h,pairs[u][v]);
       int b=0;for(int i=0;i<h;i++)b+=best[i];
       int score=out[u]+mn(total[u],b);
       put(both,2,score);
       if(u<l||u>r)ex=mx(ex,score);
    }
    return cap+extra+both[0]+(type==2?mn(both[1],ex):both[1]);
 }
 int run(int low,int rate){
    int ledger[140]={},exterior=0;
    for(int x=0;x<n;x++){
       total[x]=0;
       for(int y=0;y<n;y++)pairs[x][y]=0;
    }
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++)if(poss[x][y]){
       int price=base[x][y]+(low?0:delta[x][y]);
       int risk=val[x][y]+(low?delta[x][y]:0);
       price+=mx(0,risk-rate);
       risk=mn(rate,risk);
       if(x>=l&&y<=r)ledger[price]++;else exterior+=price;
       if(!risk)continue;
       int d=y-x,a=x%d;
       for(int u=a;u<n;u+=d){
           total[u]+=risk;
           for(int v=a;v<n;v+=d)if(v!=u)pairs[u][v]+=risk;
       }
    }
    int cap=0,rem=z;
    for(int v=2*n-1;v>=0&&rem;v--){
       int used=mn(rem,ledger[v]);
       cap+=used*v;rem-=used;
    }
    int top[12]={},incl[12]={};
    int inner=0;
    for(int u=0;u<n;u++){
       int best[11]={};
       if(!low)for(int v=0;v<n;v++)put(best,h,pairs[u][v]);
       int b=0;
       for(int i=0;i<h;i++)b+=best[i];
       int term=low?total[u]:mn(total[u],b);
       put(top,h+1,term);
       if(p-Q<u&&u<p+Q)inner=mx(inner,term);
       if(u!=p)put(incl,h,term);
    }
    int pay=0;
    if(e<Q*Q)incl[h-1]=mn(incl[h-1],inner);
    for(int i=0;i<(low?k:h);i++)pay+=low?top[i]:mn(top[i+1],incl[i]);
    // Compare two independent witnesses, avoiding the largest position or avoiding p.
    if(!low){
       int pp=0,qq=0;
       for(int i=0;i<h;i++){pp+=top[i+1];qq+=incl[i];}
       pay=mn(pp,qq);
    }
    if(!low){
        int c[70][11]={},order[70];
        for(int u=0;u<n;u++){
            int best[11]={};
            for(int v=0;v<n;v++)put(best,h,pairs[u][v]);
            for(int j=1;j<=h;j++)c[u][j]=mn(total[u],c[u][j-1]+best[j-1]);
            int t=u;
            while(t&&c[order[t-1]][h]<c[u][h]){order[t]=order[t-1];t--;}
            order[t]=u;
        }
        // A small member omitting the largest-fee vertex exists, and has a greatest-fee
        // point omitted by a second small member. Both members hit every expensive lattice.
        int best=0;
        for(int t=1;t<h;t++){
            const int k=h-t;
            int dp[11][11];
            for(int a=0;a<=t;a++)for(int b=0;b<=k;b++)dp[a][b]=a+b?-1000000:0;
            for(int i=1;i<n;i++){
                int u=order[i];
                for(int a=t;a>=0;a--)for(int b=k;b>=0;b--){
                    int val=dp[a][b];
                    if(a&&b)val=mx(val,dp[a-1][b]+c[u][h]);
                    if(b)val=mx(val,dp[a][b-1]+c[u][k]);
                    dp[a][b]=val;
                }
            }
            int temp[21]={},same[11]={};
            for(int i=0;i<n;i++){
                int u=order[i];put(temp,2*k,c[u][k]);
                if(i>1)put(same,t,c[u][h]);
            }
            int mix=0;
            for(int i=0;i<k*2;i++)mix+=temp[i];
            for(int i=0;i<t;i++)mix+=2*same[i];
            best=mx(best,mn(dp[t][k],mix/2));
        }
        pay=mn(pay,best);
    }
    return cap+exterior+pay;
 }
 int result(int through){
    prep();setup();
    if(through)return rooted(n,through)/2;
    int v=run(0,n);
    if(k<h)v=mn(v,run(1,n));
    for(int t=1;t<=4;t++)v=mn(v,run(0,t));
    return v/2;
 }
};
}
extern "C" int span264(int n,int A,int T,int z,int e,int h,int k,int ell,int through){
    if(n<8||n>69||A<1||T<1||A+T>n+1||h<2||h>10||h>=n||k<2||k>h||z<0||e<0)return -1;
    Count u;u.n=n;u.A=A;u.T=T;u.o=n+1-A-T;u.h=h;u.k=k;u.z=z;u.e=e;
    if(ell<0||ell>u.o)return -1;
    u.l=ell;u.p=ell+A-1;u.r=u.p+T-1;
    for(u.Q=1;u.Q<A&&u.Q<T&&(A-u.Q)*(T-u.Q)>z;u.Q++){}
    return u.result(through);
}
