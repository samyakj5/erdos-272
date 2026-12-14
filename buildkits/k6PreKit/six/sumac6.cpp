#include "color422.hpp"
namespace sumac {
using namespace color422;
constexpr int MAX=65000,D=12;
static inline int pop(W x){return __builtin_popcountll(x);}
static int gcd(int a,int b){while(b){int k=a%b;a=b;b=k;}return a<0?-a:a;}
static int n,p,a,t,zlo,z,e,q,R,words,lim,nv,mod,rounds,branch,nodes,leaves,peakwidth,pruned,hard;
struct Mask{W m[D];};
struct Trace{Mask absent,bad;W v;int d;};
static Trace row[MAX];
static Mask tiny;
static int first[MAX],prev[MAX],ranked[MAX],tb[MAX],tag[MAX],best[MAX];
struct Record{
    Mask filter[3];int hits[3];
};
static Record f[MAX];
static int budget[3],goal,jump,order,price[MAX],fees[MAX];
struct Profile{
 int value[800];
 void init(int v){for(int u=0;u<=q;u++)value[u]=v;}
 void meet(const Profile &o){for(int u=0;u<=q;u++)value[u]=mn(value[u],o.value[u]);}
 void join(const Profile &o){for(int u=0;u<=q;u++)value[u]=mx(value[u],o.value[u]);}
 void add(const int *costs,int count){
    int bucket[800]={};for(int i=0;i<count;i++)bucket[costs[i]]++;
    int used=0;for(int u=0;u<=q;u++){
      used+=bucket[u];value[u]=mn(value[u],used);
    }
 }
 bool done()const{
    for(int u=q;u>=mx(0,q-jump);u--)if(value[u]>goal-2*(q-u))return false;
    return true;
 }
};
static inline bool meet(int i,int j){
 if(!ap(row[i].v&row[j].v))return false;
 for(int k=0;k<3;k++){
    if(f[i].hits[k]+f[j].hits[k]<=budget[k])continue;
    int b=budget[k];
    for(int v=0;v<words;v++)b-=pop(f[i].filter[k].m[v]|f[j].filter[k].m[v]);
    if(b<0)return false;
 }
 return true;
}
static void color(int count,Profile &cap){
 int tries=rounds;
 for(int it=0;it<=tries;it++){
   int nc=0;
   for(int u=0;u<count;u++){
      int i=ranked[u],h=0;
      for(;h<nc;h++){
          int j=first[h];
          while(j>=0&&!meet(i,j))j=prev[j];
          if(j<0)break;
      }
      if(h==nc){fees[h]=price[i];first[nc++]=-1;}
      else fees[h]=mn(fees[h],price[i]);
      prev[i]=first[h];first[h]=i;
   }
   cap.add(fees,nc);
   if(cap.done()||it==tries)return;
   int w=0;
   for(int h=nc-1;h>=0;h--)for(int i=first[h];i>=0;i=prev[i])ranked[w++]=i;
   if(w!=count)__builtin_trap();
 }
}
struct Frame{
 int lo[64],hi[64];
 bool close(){
  for(;;){
    int C=0,U=0;
    for(int i=0;i<a;i++){
       if(lo[i]>hi[i])return false;
       C+=lo[i];U+=t-hi[i];
    }
    if(C>a*t-zlo||U>z)return false;
    bool change=false;
    for(int i=0;i<a;i++){
       int l=lo[i],h=hi[i];
       for(int j=l;j<h;j++){
          int cost=0;
          for(int b=i;b<a;b++)cost+=mx(hi[b]-j,0);
          if(cost+U>z)l=j+1;
          else break;
       }
       for(int j=h-1;j>=l;j--){
          int cost=0;
          for(int b=0;b<=i;b++)cost+=mx(j+1-lo[b],0);
          if(cost+C>a*t-zlo)h=j;
          else break;
       }
       if(l!=lo[i]||h!=hi[i]){
          for(int b=0;b<=i;b++)lo[b]=mx(lo[b],l);
          for(int b=i;b<a;b++)hi[b]=mn(hi[b],h);
          change=true;break;
       }
    }
    if(!change)return true;
  }
 }
 int active(int residue){
    Mask fixed={},blocked={};
    int ncell=0;
    for(int i=0;i<a;i++)for(int j=0;j<t;j++,ncell++){
       if(j<lo[i])fixed.m[ncell/64]|=bit(ncell%64);
       else if(j>=hi[i])blocked.m[ncell/64]|=bit(ncell%64);
    }
    budget[0]=q;budget[1]=z;budget[2]=e;
    for(int u=0;u<words;u++){
       budget[0]-=pop(blocked.m[u]|tiny.m[u]);
       budget[1]-=pop(blocked.m[u]);
       budget[2]-=pop(fixed.m[u]&tiny.m[u]);
    }
    if(mn(budget[0],mn(budget[1],budget[2]))<0)return 0;
    int count=0,bin[800]={};
    for(int i=0;i<nv;i++){
       auto &X=row[i];if(X.d&&(low(X.v)-residue)%gcd(X.d,mod))continue;
       auto &d=f[i];d.hits[0]=d.hits[1]=d.hits[2]=0;bool ok=true;
       for(int b=0;b<words;b++){
          W u=fixed.m[b],v=blocked.m[b],m=tiny.m[b],A=X.absent.m[b],T=X.bad.m[b];
          if(T&u){ok=false;break;}
          d.hits[0]+=pop(d.filter[0].m[b]=A&~(m|v));
          d.hits[1]+=pop(d.filter[1].m[b]=T&~v);
          d.hits[2]+=pop(d.filter[2].m[b]=A&u&~m);
       }
       if(!ok||d.hits[0]>budget[0]||d.hits[1]>budget[1]||d.hits[2]>budget[2])continue;
       price[i]=mx(q-budget[0]+d.hits[0],mx(zlo,z-budget[1]+d.hits[1])+e-budget[2]+d.hits[2]);
       if(price[i]>q)continue;
       tag[i]=order==1?d.hits[1]:order==2?price[i]:order==3?d.hits[0]:0;
       bin[tag[i]]++;tb[count++]=i;
    }
    peakwidth=mx(peakwidth,count);
    int total=0;for(int i=0;i<800;i++){int v=bin[i];bin[i]=total;total+=v;}
    for(int u=0;u<count;u++)ranked[bin[tag[tb[u]]]++]=tb[u];
    return count;
 }
 void check(Profile &cap,int depth,int residue){
    if(!close()){cap.init(0);return;}
    if(nodes>=lim)return;
    nodes++;
    int count=active(residue);
    color(count,cap);
    if(cap.done()){pruned++;return;}
    int bi=-1,bj=-1,opt=-1;
    for(int i=0;i<a;i++)for(int j=lo[i];j<hi[i];j++){
        int g=0,h=0;
        for(int b=0;b<=i;b++)g+=mx(0,j+1-lo[b]);
        for(int b=i;b<a;b++)h+=mx(0,hi[b]-j);
        int score=mn(g,h)*100+g+h;
        if(score>opt){opt=score;bi=i;bj=j;}
    }
    if(!depth||bi<0||nodes>=lim){leaves++;hard=mx(hard,cap.value[q]);return;}
    Frame sub=*this;
    for(int i=bi;i<a;i++)sub.hi[i]=mn(hi[i],bj);
    Profile left=cap;
    sub.check(left,depth-1,residue);
    if(nodes>=lim)return;
    for(int i=0;i<=bi;i++)lo[i]=mx(lo[i],bj+1);
    check(cap,depth-1,residue);
    cap.join(left);
 }
};
extern "C" int sumac6(int N,int P,int A,int T,int z0,int Z,int E,int Q,int g,int md,int dep,int clips,int cnt,int inc,int ord,int*out){
 n=N;p=P;a=A;t=T;zlo=z0;z=Z;e=E;q=Q;lim=clips;mod=md;rounds=cnt;goal=g;jump=inc;order=ord;
 int l=p+1-a,r=p+t-1;
 setup(p,l,r,z,e,6);int cost=cap(n,l,r,p,z,q,6);
 out[0]=cost;out[1]=nv=cls.count;words=(a*t+63)/64;
 if(words>D||a<=0||t<=0||zlo<0||zlo>z)__builtin_trap();
 if(q<0||q>=800||nv>MAX||mod<=0)return -1;
 Profile total={};total.init(0);
 tiny={};
 for(int i=0;i<a;i++)for(int j=0;j<t;j++)if(i+j<5){
    int b=i*t+j;tiny.m[b/64]|=bit(b%64);
 }
 for(int i=0;i<nv;i++){
    auto &X=row[i];X={};X.v=cls.vertex[i];if(ap(X.v))X.d=low(X.v&(X.v-1))-low(X.v);
    for(int b=0;b<a;b++)for(int c=0;c<t;c++){
       W u=X.v&(less(p+c+1)^less(p-b));if(ap(u))continue;
       int k=b*t+c;
       X.absent.m[k/64]|=bit(k%64);
       if(u)X.bad.m[k/64]|=bit(k%64);
    }
 }
 nodes=leaves=peakwidth=pruned=hard=0;
 for(int i=0;i<mod;i++){
    Frame f={};for(int b=0;b<a;b++)f.lo[b]=b?1:t,f.hi[b]=t;
    lim=mx(mod,clips)-mod+i+1;Profile current={};
    current.init(cost);f.check(current,dep,i);
    total.join(current);
    out[2]=nodes;out[3]=leaves;out[4]=peakwidth;out[5]=pruned;out[6]=hard;
 }
 for(int v=0;v<=q;v++)out[8+v]=total.value[v];
 return total.value[q];
}
}
