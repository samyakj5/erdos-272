#include "cover393.hpp"
// k=h=4. Average compulsory interval costs and enumerate possible 4-witnesses.
namespace {
using M=unsigned long long;
inline M bit(int x){return 1ULL<<x;}
inline int mn(int a,int b){return a<b?a:b;}
inline int mx(int a,int b){return a>b?a:b;}
inline int pop(M a){return __builtin_popcountll(a);}
inline int low(M a){return __builtin_ctzll(a);}
inline int high(M a){return 63-__builtin_clzll(a);}
int omega(int x){int r=0;for(int d=2;d<=x;d++)if(!(x%d)){r++;do x/=d;while(!(x%d));}return r;}
struct AP{M m;int step;};
struct Witness{M m;int loss;};
struct Edge{int j,k,l,ind;};
const int NW=36000;
struct Filter{
 int n,A,T,z,e,L,P,R,o,B,target,reg,Q,goal,zlo,qhi,amin,tmin;
 int fee[64][64],length[64][64];
 int cap[64][64],u[64][64];bool open[64][64];
 int raw[64],star[64],partial[64][64],whole[64][64];
 int alt[64][64],top[64][64]; 
 int maxcost;int allowance[64];M groups[64];AP ap[10000];int t;
 int share[64][64];Witness w[NW];int m;
 Edge list[2016];
 int ord(int x,int y){return x<0||y>=n?0:cap[x][y];}
 int moment(int w,int g){
   int b=0;
   for(int h=1;h<g;h++)if(!(g%h))b+=omega(g/h);
   return (b?b-1:0)*mn(2,n-w);
 }

 int common[60][60],gcd[60][60],tau[60],om[60],multi[60];
 int gcdcalc(int x,int y){while(y){int u=x%y;x=y;y=u;}return x;}
 void init(){
   for(int x=1;x<n;x++){
      for(int y=0;y<n;y++)gcd[x][y]=gcdcalc(x,y);
      tau[x]=multi[x]=0;om[x]=omega(x);
      for(int y=1;y<=x;y++)if(!(x%y)){tau[x]++;multi[x]+=(om[y]>1);}
   }
 }
 int feeall(int x,int y){
    int g=y-x,v=multi[g];
    for(int d=2;d<=g;d++)if(!(g%d))v+=om[d]*((x>=d)+(n-y>d));
    return v;
 }
 int bridge(int x,int y,int a,int b,int i,int j){
   // Central interval [i,j], ordinary guaranteed to cover [a,b].
   if(i<=x&&x<=j||i<=y&&y<=j||i<a||j>b)return n;
   int g=y-x,k=0;
   M used=0;
   for(int v=i;v<=j;v++){
       int d=gcd[g][x<v?v-x:x-v];
       if(!((v-d>=a&&x<v)||(v+d<=b&&y>v)))return n;
       if(used&bit(d))continue;
       used|=bit(d);
       k+=tau[d]-1;
   }
   return n-(b-a+1)+(j-i+1)+k+feeall(x,y);
 }
 void apply(int i,int j,int a,int b){
    if(i<a||j>b)return;
    for(int x=0;x<n;x++)if(x<i||x>j)for(int y=x+1;y<n;y++)if(y<i||y>j){
        int v=cap[x][y];
        if(v<=n-(b-a+1)+(j-i+1))continue;
        if(y<i)v=mn(v,mx(j-i+1,n-2-(i-y)/(y-x)));
        if(x>j)v=mn(v,mx(j-i+1,n-2-(x-j)/(y-x)));
        v=mn(v,bridge(x,y,a,b,i,j));
        cap[x][y]=cap[y][x]=v;
    }
 }
 void setup(){
    init();
    int va=0,vb=n,vw=0;
    for(int x=0;x<A;x++){
       int y=z/(x+1);
       if(y<T&&n-o-x-y>vw){va=L+x;vb=R-y;vw=n-o-x-y;}
    }
    if(!vw)return;
    int li=0,lj=0,m=n;
    for(int i=1;i<=A;i++){
       int j=e/i+1;
       if(j>T||(A-i+1)*(T-j+1)<=z)j=(qhi)/i+1;
       if(j<=T&&i+j-1<m&&P-i+1>=va&&P+j-1<=vb){li=i;lj=j;m=i+j-1;}
    }
    if(m==n)return;
    apply(P-li+1,P+lj-1,va,vb);
    int prev=T+1;
    for(int i=1;i<=A;i++){
       int j=e/i+1;
       if(j>T||(A-i+1)*(T-j+1)<=z)j=(qhi)/i+1;
       if(j>=prev||P-i+1<va||P+j-1>vb)continue;
       prev=j;
       if(i!=li||j!=lj)apply(P-i+1,P+j-1,va,vb);
    }
 }

 int conditional5[60][60],cap5[60][60],body5[60][60],body[60][60],single[60][60];

 int savings(int x,int y,int a,int b){
   int g=y-x,fees=0;
   for(int d=2;d<=g;d++)if(!(g%d)){
      if(x>=d&&x%d<a)fees+=2*om[d]-1-(x-d<a);
      if(n-1-y>=d&&(n-1-y)%d<n-1-b)fees+=2*om[d]-1-(y+d>b);
   }
   return fees;
 }
 int middle(int x,int y,int a,int b,int v,int d,int *hi,int* lower,int *upper){
    int g=y-x;
    int j=mx(a,mn(x,v)),k=mn(b,mx(y,v));
    int first=j+(x-j+n*d)%d,last=k-(k-x+n*d)%d;
    if(first+d>last)return 0;
    for(int s=1;s<d;s++)if(!(d%s)){
       int q=0;
       for(int i=first;i<=last&&q<=1;i+=s)
           q+=gcd[g][x<i?i-x:x-i]==s;
       if(q<2){
          hi[s]=mx(hi[s],2-q);lower[s]=mx(lower[s],first);upper[s]=mx(upper[s],n-last);
       }
    }
    return 1;
 }

 int pin[60][60];
 void windows(){
    for(int i=0;i<=A;i++)for(int j=0;j<=T;j++){
       int q=n;
       if(i)q=mn(q,pin[i-1][j]);
       if(j)q=mn(q,pin[i][j-1]);
       int paid=(A-i+1)*(T-j+1)>z?e:qhi;
       if(i*j>paid){
          int bound=0;
          for(int r=0;r<i;r++){
            if(r*j>paid)break;
            bound=mx(bound,1+r+(paid-r*j)/(i-r));
          }
          q=mn(q,bound);
       }
       pin[i][j]=q;
    }
 }
 int marked(int x,int y,int a,int b){
    int g=y-x;
    int t=multi[g];
    for(int d=2;d<=g;d++)if(!(g%d)){
       if(x>=d)t+=2*om[d]-1-(x-d<a||x-d>b);
       if(n-1-y>=d)t+=2*om[d]-1-(y+d<a||y+d>b);
    }
    return t;
 }

 // Pair witnesses against mandatory hits.  If a large hull is present then
 // occupied slots outside the reserved marks reduce the private budget.
 int gate[60][60],forced[60][60],forceWidth[60][60];
 M reserve(int x,int y){
    int g=y-x;
    M s=bit(x)|bit(y);
    int first=0,second=0,third=0;
    for(int d=2;d<=g;d++)if(g%d==0){
       if(x>=d)s|=bit(x-d);
       if(n-1-y>=d)s|=bit(y+d);
       if(om[d]==1){
          if(!first)first=d;
          else if(d%first){
             if(!second)second=d;
             else if(d%second&&!third)third=d;
          }
       }
    }
    if(om[g]==2){
       for(int t=2;t<=g;t++)if(g%t==0&&om[t]==2)s|=bit(x+g/(t/first));
    }
    if(om[g]==3){
       s|=bit(x+g/first)|bit(x+g/second)|bit(x+g/third)|bit(x+g/(first*second));
    }
    return s;
 }
 void forcedWindows(){
    int tri[60][60]={},covered[60][60]={};
    for(int i=0;i<=A;i++)for(int j=0;j<=T;j++)gate[i][j]=n;
    for(int len=1;len<=n;len++){
       for(int i=1;i<=A;i++)for(int j=1;j<=T;j++){
           int h=len-i+1;
           tri[i][j]=tri[i-1][j]+mn(j,mx(0,h));
           int lock=mx(0,T-z/(A-i+1));
           covered[i][j]=covered[i-1][j]+mn(j,mn(lock,mx(0,h)));
           if(tri[i][j]>qhi||covered[i][j]>e)gate[i][j]=mn(gate[i][j],len);
       }
    }
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
       forced[x][y]=0;forceWidth[x][y]=n;
       int best=cap[x][y];
       if(best<=n/3)continue;
       M exempt=reserve(x,y);
       M add[60]={},obstacle=bit(x)|bit(y);
       int end=0;
       for(int v=0;v<n;v++)if(v!=x&&v!=y){
          int k=pop(prog(x,y,v)&~exempt);
          end=mx(end,k);
          add[k]|=bit(v);
       }
       int overhead=0;
       for(int d=2;d<=y-x;d++)if((y-x)%d==0)
         overhead+=(om[d]-1)*((x>=d)+(n-1-y>=d));
       for(int q=1;q<=end;q++){
          obstacle|=add[q-1];
          int width=gate[left(obstacle)][right(obstacle)];
          if(width>=n)break;
          best=mn(best,mx(width,n-2-q+overhead));
          if(width<=(n-2)/2||!forced[x][y]){
             forced[x][y]=q;forceWidth[x][y]=width;
          }
       }
       cap[x][y]=cap[y][x]=best;
    }
 }
 void dual(){
    windows();
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
       int g=y-x;
       int best=cap[x][y],best5=best;
       body[x][y]=body[y][x]=2*(n-2);single[x][y]=single[y][x]=-1;
       if(best*2<=n-2){cap5[x][y]=cap5[y][x]=best;continue;}
       int prev=T;
       for(int left=0;left<A;left++){
          int right=z/(left+1);
          if(right>=prev)continue;
          prev=right;
          int a=L+left,b=R-right;
          int avail=n-(b-a+1)-(x<a||x>b)-(y<a||y>b);
          int total=n-2+avail+savings(x,y,a,b);
          
          if(n-2+avail>=best*2)continue;
          int bad=0,thin=-1;M used=0,obstacle=bit(x)|bit(y);int charges=0;
          int costs[64]={},lower[64]={},upper[64]={};
          for(int v=0;v<n;v++)if(v!=x&&v!=y){
             int d=gcd[g][v<x?x-v:v-x];
             if(!middle(x,y,a,b,v,d,costs,lower,upper)){thin=v;bad++;obstacle|=bit(v);continue;}
             if(!(used&bit(d))){used|=bit(d);charges+=tau[d]-1;}
          }

          int j=0,k=0;
          for(int s=1;s<g;s++)if(costs[s]){
             if(lower[s]+s+upper[s]>n){j=n*n;break;}
             j++;k+=costs[s]==2;
          }
          int value=n-2+avail+marked(x,y,a,b)+mn(j,charges);
          if(!bad)value=mn(value,total+j+mn(k,multi[g]));
          int v4=value+(bad?pin[this->left(obstacle)][this->right(obstacle)]:0);
          best=mn(best,v4/2);
          if(forced[x][y])best=mn(best,mx(forceWidth[x][y],(v4-forced[x][y])/2));
          if(v4<body[x][y])body[x][y]=body[y][x]=v4;
          if(bad>=2)continue;
          if(value/2<best5){
             best5=value/2;
             single[x][y]=single[y][x]=thin;
          }
       }
       cap[x][y]=cap[y][x]=best;
       cap5[x][y]=cap5[y][x]=mn(best5,best);
    }
 }


 bool regularsize=false;
 int gross(int x,int y,int K,M avoid){
   if(x>y){int t=x;x=y;y=t;}
   int g=y-x;
   int delta=0;
   if((g==6||g==12||g==18)&&x>=g&&y+g<n){
       M req=bit(x-g)|bit(y+g)|bit(x+g/3)|bit(x+g/2)|bit(x+2*g/3);
       if(!(req&avoid))delta=1;
   }
   return mx(0,n-K+1-pop(avoid)+delta);
 }
 void cover(){
   regularsize=true;
   namespace c=covering393;
   c::init(n);c::highlen=false;
   int tax[64*64]={};
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
      c::restricts(n,P,L,R,z,x,y);
      int b=0;
      for(int j=0;j<c::cz[x][y];j++){
         auto v=c::charge[x][y][j];
         b=mx(b,v.bonus-pop(v.m));
      }
      tax[x*n+y]=b;
   }
   c::Mark ar[64][64],au[64][64];
   c::marked(n,P,L,R,z,e,4,5,tax,ar,au);
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
       conditional5[x][y]=conditional5[y][x]=cap5[x][y];
       cap[x][y]=cap[y][x]=mn(ar[x][y].first,mn(cap[x][y],ar[x][y].cap));
       cap5[x][y]=cap5[y][x]=mn(cap[x][y],mn(au[x][y].first,mn(cap5[x][y],au[x][y].cap)));
       body[x][y]=body[y][x]=mn(body[x][y],ar[x][y].second);
       body5[x][y]=body5[y][x]=mn(body[x][y],au[x][y].second);
   }
 }

 int tied(int x,int y,M avoid){
    auto &b=covering393::tr[mn(x,y)][mx(x,y)];
    return mn(cap[x][y],mn(gross(x,y,4,avoid),b.fee(avoid,b.labels)));
 }
 int addcost(int x,M W,M avoid){
    int sum=0;
    for(;W;W&=W-1){
       int y=low(W);
       sum+=tied(x,y,avoid);
       avoid|=bit(y);
    }
    return sum;
 }
 int joincost(M D,M E,M avoid){
    int a=0,b=0;
    M e=avoid;
    for(M s=D;s;s&=s-1){
       int x=low(s);a+=addcost(x,E,e);e|=bit(x);
    }
    e=avoid;
    for(M s=E;s;s&=s-1){
       int x=low(s);b+=addcost(x,D,e);e|=bit(x);
    }
    return mn(a,b);
 }
 void grid(){
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
     int w=0;
     if(x>=L&&y<=R&&z<A*T){
       int a=mn(P,x)-L+1,b=R-mx(P,y)+1;
       if(y<=P&&x>=P-amin+1)w=amin;
       else if(x>=P&&y<=P+tmin-1)w=tmin;
       if(a*b>z){
         w=n;
         for(int i=0;i<a&&i*b<=z;i++){
           int j=mn(b-1,(z-i*b)/(a-i));
           int ia=i;
           if(y<=P&&x>=P-amin+1)ia=mn(ia,A-amin);
           if(x>=P&&y<=P+tmin-1)j=mn(j,T-tmin);
           w=mn(w,n-o-ia-j);
         }
       }
     }
     int g=y-x;
     length[x][y]=length[y][x]=w;
     int k=mn(n-2,n-w+moment(w,g));
     cap[x][y]=cap[y][x]=k;
   }
 }
 int art(M a){
    if(pop(a)<=2)return true;
    int x=low(a);a^=bit(x);
    int d=low(a)-x;
    while(a){
     int y=low(a);if(y-x!=d)return false;
     x=y;a^=bit(y);
    }
    return true;
 }

 struct Residue {
   M cover[60][4];
   int nwin,words;M shortap[4];
 };
 struct Step {
   Residue residue[20];
   int allowance;
 } step[20];
 int optfee[60][60][16];
 void precharge(){
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
       int m=gross(x,y,4,0);
       for(int i=0;i<16;i++){
           optfee[x][y][i]=mn(cap[x][y],mn(mx(0,m-i),mx(0,(body[x][y]-i)/2)));
       }
    }
 }
 int S(int x,M a,int k=0){
    if(regularsize){
      int sum=0;
      for(;a;a&=a-1)sum+=optfee[x][low(a)][k++];
      return sum;
    }
    int pr[4]={};int t=0;
    while(a){
       int y=low(a);a^=bit(y);
       int v=cap[x][y],i=t++;
       while(i&&pr[i-1]>v){pr[i]=pr[i-1];i--;}
       pr[i]=v;
    }
    int total=0;
    for(int i=0;i<t;i++)total+=mn(pr[i],n-2-k-i);
    return total;
 }
 int pair(int i,int j,M a,int k){
    int r=S(i,a,k)+S(j,a,k+1);
    r=mn(r,S(j,a,k)+S(i,a,k+1));
    int f=low(a),s=high(a);
    return mn(r,mn(S(f,bit(i)|bit(j),k)+S(s,bit(i)|bit(j),k+1),S(s,bit(i)|bit(j),k)+S(f,bit(i)|bit(j),k+1)));
 }
 void regular(){
    reg=0;
    for(int d=2;3*d<n;d++){
      int best=0;
      for(int j=0;j<d;j++){
        auto &r=step[d].residue[j];
        for(int x=0;x<n;x++)for(int w=0;w<4;w++)r.cover[x][w]=0;
        int c=0;for(int k=0;k<4;k++)r.shortap[k]=0;
        for(int x=j;x<=P;x+=d)for(int y=x+3*d;y<n;y+=d)if(y>=P){
            if(y==x+3*d)r.shortap[c/64]|=bit(c%64);for(int u=x;u<=y;u+=d)r.cover[u][c/64]|=bit(c%64);
            c++;
        }
        r.words=(c+63)/64;r.nwin=c;
        if(c&&!vac(mn(A,(P-j+n*d)%d),mn(T,(j-P+n*d)%d)))r.nwin=0;
        best=mx(best,c);
      }
      step[d].allowance=best;reg+=best;
    }
    B=n*(n-1)/2+(n+3)/4;
 }
 static inline M ok(const Residue&r,M g,int k){
   M hit=0;
   while(g){int x=low(g);g&=g-1;hit|=r.cover[x][k];}
   return hit;
 }
 template<int q> int loss(M a,M b=0,M c=0,int bound=100000){
    int v=0;
    for(int d=2;3*d<n;d++){
       int best=0;
       for(M tmp=a;tmp;tmp&=tmp-1){
          int j=low(tmp)%d;
          auto &r=step[d].residue[j];
          if(r.nwin<=best)continue;
          int hits=0;
          for(int k=0;k<r.words;k++){
             M p=ok(r,a,k);
             if(q>=2)p&=ok(r,b,k);
             if(q>=3)p&=ok(r,c,k);
             hits+=pop(p);
          }
          best=mx(best,hits);
       }
       v+=step[d].allowance-best;
       if(v>=bound)return v;
    }
    return v;
 }
 int left(M u){
   M t=u&((bit(P)<<1)-1);return t?mn(A,P-high(t)):A;
 }
 int right(M u){
   M t=u&~(bit(P)-1);return t?mn(T,low(t)-P):T;
 }
 int vac(int i,int j){
   if(z>=A*T)return 1;
   if(i==A&&(j==T||(A-1)*(T-1-j)<zlo))return 0;
   if(j==T&&(i==A||(T-1)*(A-1-i)<zlo))return 0;
   int shortabs=0;
   for(int a=0;a<A&&a<2;a++)for(int b=0;b<T&&a+b<2;b++)if((a>=i||b>=j)&&(A-a)*(T-b)>z)shortabs++;
   int empty=i*j;
   if(empty+shortabs>qhi||shortabs>e)return 0;
   if(empty+shortabs<=e)return 1;
   if(length[P-i+1][P+j-1])return 0;
   int missing=mx(0,i*j+shortabs-e);
   // If D missing even inside i by j, cost at least added tails by Ferrers.
   if((A-i+1)*(T-j+1)>z)return 0;
   int req=n*n;
   for(int h=1;h<=i;h++){
      int d=(missing+h-1)/h;
      if(d<=j)req=mn(req,(A-i)*(T-j)+(A-i)*d+(T-j)*h+missing);
   }
   if(z<req)return 0;
   return 1;
 }
 int chart(int a,int b,int c,int d){
   return vac(mn(A,P-(c<=P?c:b<=P?b:a)),mn(T,(a>=P?a:b>=P?b:c>=P?c:d)-P));
 }

 int vindex[32][32][32][32]; 
 struct RaySet { M w[57]; };
 RaySet ready[NW],ban;
 int rankW(M r){
    int a=low(r);r&=r-1;int b=low(r);r&=r-1;return vindex[a][b][low(r)][high(r)];
 }
 int prepareW(M r,int a,int b,int c,int q,int at){
    vindex[a][b][c][q]=at;int ia=left(r),ja=right(r);
    for(int d=2;3*d<n;d++)for(int j=0;j<d;j++){
       auto &u=step[d].residue[j];int pos=d*(d-1)/2+j;
       int x=mn(A,(P-j+n*d)%d),y=mn(T,(j-P+n*d)%d);
       bool allow=x*y+ia*ja-mn(ia,x)*mn(ja,y)<=qhi;
       ready[at].w[pos]=(u.nwin&&allow)?strict(u,r,0):0;
       if(d==2)ready[at].w[55+j]=(u.nwin&&allow&&u.words>1)?strict(u,r,1):0;
    }
    return at;
 }
 void splitBan(int a,int b){
    for(int d=2;3*d<n;d++)for(int j=0;j<d;j++){
       auto &r=step[d].residue[j];
       if(d==2)ban.w[55+j]=~(r.shortap[1]&(r.cover[a][1]^r.cover[b][1]));
       ban.w[d*(d-1)/2+j]=~(r.shortap[0]&(r.cover[a][0]^r.cover[b][0]));
    }
 }
 template<int K,bool twin=false> int feeW(int x,int y=0,int z=0,int v=0){
    int pr[12]={},sum=0;
    for(int d=2;3*d<n;d++){
       int f=gcd[d][12],ar[12]={};
       for(int j=0;j<d;j++){
          int pos=d*(d-1)/2+j;
          M q=ready[x].w[pos];
          if(K>=2)q&=ready[y].w[pos];
          if(K>=3)q&=ready[z].w[pos];
          if(K>=4)q&=ready[v].w[pos];
          if(twin)q&=ban.w[pos];
          int t=pop(q);
          if(d==2){
             q=ready[x].w[55+j];
             if(K>=2)q&=ready[y].w[55+j];
             if(K>=3)q&=ready[z].w[55+j];
             if(K>=4)q&=ready[v].w[55+j];
             if(twin)q&=ban.w[55+j];
             t+=pop(q);
          }
          ar[j%f]=mx(ar[j%f],t);
       }
       if(f==1)sum+=ar[0];
       else for(int h=0;h<12;h+=f)for(int j=0;j<f;j++)pr[h+j]+=ar[j];
    }
    int hi=0;for(int j=0;j<12;j++)hi=mx(hi,pr[j]);
    return reg-hi-sum;
 }
 M longmark[32][32];
 void makemarks(){
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
       M q=0;for(int i=1;i<=y-x;i++)if((y-x)%i==0)q|=covering393::permit[1][x][y][i];
       longmark[x][y]=longmark[y][x]=q;
    }
 }
 struct Beam {int a0,b0,a1,b1;};
 Beam fees[32][4];int twinupper[NW],twinloss[NW];
 int charge1(int a,int b,int y,int prior,bool second){
    int i=prior+int(second);M pair=bit(a)|bit(y);
    auto &t=covering393::tr[mn(a,y)][mx(a,y)];
    int u=optfee[a][y][i];
    if(second){
       u=mn(u,mn(cap5[a][y],mn((body5[a][y]-i)/2,gross(a,y,5,bit(b))-prior)));
       u=mn(u,t.fee(bit(b),t.labels&longmark[a][y]));
    }else if(!art(pair|bit(b))){
       int old=mn(cap5[a][y],mn((body5[a][y]-i)/2,gross(a,y,5,0)-prior));
       int exc=1+mn(cap5[a][y],mn((body5[a][y]-i-1)/2,gross(a,y,5,bit(b))-prior));
       u=mn(u,mx(old,exc));
       u=mn(u,t.fee(0,t.labels&(longmark[a][y]|bit(b))));
    }else if(single[a][y]!=b)u=mn(u,conditional5[a][y]+1);
    return u;
 }
 void setBeam(int a,int b){
    splitBan(a,b);
    for(int y=0;y<n;y++)if(y!=a&&y!=b){
       for(int i=0;i<4;i++){
          fees[y][i]={charge1(a,b,y,i,false),charge1(b,a,y,i,false),charge1(a,b,y,i,true),charge1(b,a,y,i,true)};
       }
    }
 }
 int compound(M v){
    int cost=0,k=0;
    for(;v;v&=v-1){
       Beam p=fees[low(v)][k++];cost+=mn(p.a0+p.b1,p.a1+p.b0);
    }
    return cost;
 }

 template<int K> int phase(M a,M b=0){
    if(K==2&&pop(a)==4&&pop(b)==4)return feeW<2>(rankW(a),rankW(b));
    int add=0,pr[12]={};
    int ia=left(a),ja=right(a);
    int ix=(K==2?left(b):0),jx=(K==2?right(b):0);
    for(int d=2;3*d<n;d++){
       int f=gcd[d][12],ar[12]={},seen=0;
       for(M r=a;r;r&=r-1){
          int j=low(r)%d;
          if(seen&(1<<j))continue;seen|=1<<j;
          auto &w=step[d].residue[j];
          if(w.nwin<=ar[j%f])continue;
          int score=0,ns=0;
          int u=mn(A,(P-j+n*d)%d),v=mn(T,(j-P+n*d)%d);
          if(u*v+ia*ja-mn(ia,u)*mn(ja,v)>qhi)continue;
          if(K==2&&u*v+ix*jx-mn(ix,u)*mn(jx,v)>qhi)continue;
          for(int t=0;t<w.words;t++){
             M hit=strict(w,a,t);if(K==2)hit&=strict(w,b,t);
             score+=pop(hit);
          }
          ar[j%f]=mx(ar[j%f],score-0);
       }
       if(f==1)add+=ar[0];
       else for(int h=0;h<12;h+=f)for(int t=0;t<f;t++)pr[h+t]+=ar[t];
    }
    int highest=0;for(int j=0;j<12;j++)highest=mx(highest,pr[j]);
    return reg-add-highest;
 }
 void generate(){
   m=0;
   for(int a=0;a<=P;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
     if(length[a][c]&&a+c!=2*b)continue;
     for(int d=mx(P,c+1);d<n;d++){
       if(length[b][d]&&b+d!=2*c)continue;
       if(!chart(a,b,c,d))continue;
       M u=bit(a)|bit(b)|bit(c)|bit(d);
       if(!covering393::viable(u,P,L,R,z,e))continue;
       int v=feeW<1>(prepareW(u,a,b,c,d,m));
       if(maxcost<=goal+v)continue;
       w[m++]={u,v};
     }
   }
 }
 struct Price{short first,next;};
 Price tbl[60][NW];
 int hlist[60][60]; int indlist[60][60][1600];
 int opt[60],part[60][60],part0[60][60];
 int base[60][60],bestp[60][60],pre[60][60],post[60][60];

 int peak[60][60][60],net[60][60][60],ne[60],indexed[60][NW];
 int boundary(int a,M D,M E,int *fee){
    int best=0,y=0;
    for(M r=D;r;r&=r-1)for(M s=E;s;s&=s-1){
       int x=low(r),v=low(s);
       best=mx(best,peak[a][x][v]);y=mx(y,net[a][x][v]);
    }
    *fee=y;
    return best;
 }
 signed char firstcost[32][32][32],twocost[32][32][32][32];
 signed char afterfirst[32][NW][4];
 int timed(int a,int y,M earlier){
    auto &g=covering393::tr[mn(a,y)][mx(a,y)];
    int bill=mn(optfee[a][y][pop(earlier)],gross(a,y,4,earlier));
    if(single[a][y]>=0&&(earlier&bit(single[a][y])))bill=mn(bill,conditional5[a][y]);
    return mn(bill,g.fee(earlier,g.labels));
 }
 void initial(int a){
    for(int b=0;b<n;b++)if(a!=b)for(int c=0;c<n;c++)if(c!=a&&c!=b){
       firstcost[a][b][c]=timed(a,b,bit(c));
       for(int d=c+1;d<n;d++)if(d!=a&&d!=b)twocost[a][b][c][d]=timed(a,b,bit(c)|bit(d));
    }
 }
 int leastsum(int a,int index,M u){
    int x[4],end[4],cnt=0;
    for(M r=u;r;r&=r-1){
       int y=low(r);
       x[cnt]=y;end[cnt]=timed(a,y,u^bit(y));cnt++;
    }
    int after[4]={1024,1024,1024,1024};
    for(int i=0;i<4;i++)for(int j=i+1;j<4;j++){
        M rem=u^(bit(x[i])|bit(x[j]));
        int l=low(rem),h=high(rem);
        int last=mn(twocost[a][x[j]][l][h]+end[i],twocost[a][x[i]][l][h]+end[j]);
        int s=(i==0?j==1?2:1:0),t=6-i-j-s;
        after[s]=mn(after[s],last+firstcost[a][h][l]);
        after[t]=mn(after[t],last+firstcost[a][l][h]);
    }
    int best=1024;
    for(int i=0;i<4;i++){
       afterfirst[a][index][i]=after[i];
       best=mn(best,cap[a][x[i]]+after[i]);
    }
    return best;
 }

 void assess(){
    for(int a=0;a<n;a++){
        int v=0,best=0;
        if(regularsize)initial(a);
        ne[a]=0;
        for(int b=0;b<n;b++)for(int c=0;c<n;c++)peak[a][b][c]=net[a][b][c]=0;
        for(int b=0;b<n;b++)part[a][b]=part0[a][b]=hlist[a][b]=0;
        for(int i=0;i<m;i++){
           M r=w[i].m;
           if(r&bit(a)){
              indexed[a][ne[a]++]=i;
              for(M u=r&~(bit(a)-1);u;u&=u-1){
                int b=low(u);
                if(b>a)indlist[a][b][hlist[a][b]++]=i;
              }
              continue;
           }
           int y=regularsize?leastsum(a,i,r):S(a,r),l=w[i].loss;
           int q=S(a,r,1);
           tbl[a][i]={(short)y,(short)q};
           best=mx(best,y);v=mx(v,y-l);
           for(;r;r&=r-1){
             int b=low(r);int t=regularsize?afterfirst[a][i][pop(w[i].m&(bit(b)-1))]:S(a,w[i].m^bit(b),1);
             for(M g=r&(r-1);g;g&=g-1){
                int x=low(g);
                if(y>peak[a][b][x])peak[a][b][x]=peak[a][x][b]=y;
                if(y-l>net[a][b][x])net[a][b][x]=net[a][x][b]=y-l;
             }
             part[a][b]=mx(part[a][b],t-l);
             part0[a][b]=mx(part0[a][b],t);
           }
        }
        star[a]=best;opt[a]=v;
    }
 }

 int rawstar[60],raystar[60][256],jointscore[60][60];
 void rootDiscount(){
    for(int x=0;x<n;x++){
       int limit=star[x];
       int totals[256]={};
       int prefix[65]={};
       for(int y=0;y<n;y++)prefix[y+1]=prefix[y]+cap[x][y];
       int cover[256]={},any[256]={};
       for(int a=L;a<=P;a++)for(int b=mx(P,a+2);b<=R;b++){
           if(a<=x&&x<=b)continue;
           int t=prefix[b+1]-prefix[a];
           if(t>=limit)continue;
           any[t]++;
           if((a-L+1)*(R-b+1)>z)cover[t]++;
       }
       int i=0,j=0;
       for(int v=0;v<limit;v++){
           i+=any[v];j+=cover[v];
           if(i>qhi||j>e){limit=v;break;}
       }
       star[x]=limit;
       for(int d=2;3*d<n;d++){
          int best[256]={};
          for(int u=0;u<d;u++){
             auto &r=step[d].residue[u];
             if(!r.nwin)continue;
             int h[256]={},s[256]={};
             for(int a=u;a<=P;a+=d){
                int v=0;
                for(int b=a;b<n;b+=d){
                   v=(b==x?limit:mn(limit,v+cap[x][b]));
                   if(b>=P&&b>=a+3*d){
                      if(b==a+3*d)s[v]++;else h[v]++;
                   }
                }
             }
             int used=0,shorts=0;
             for(int t=limit;t>=0;t--){
                used+=h[t];shorts+=s[t];
                best[t]=mx(best[t],used+shorts);
             }
          }
          for(int t=0;t<=limit;t++)totals[t]+=best[t];
       }
       int v=0,last=0;
       for(int t=0;t<=limit;t++){
          int loss=reg-totals[t];
          v=mx(v,t-loss);
          while(last<loss&&last<256){raystar[x][last]=mx(0,t-1);last++;}
       }
       for(;last<256;last++)raystar[x][last]=limit;
       opt[x]=mn(opt[x],v);
       for(int y=0;y<n;y++){
          part[x][y]=mn(part[x][y],opt[x]);
          part0[x][y]=mn(part0[x][y],star[x]);
       }
    }
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
       int best=mx(0,star[x]+star[y]-256);
       for(int t=0;t<256;t++){
          int v=raystar[x][t]+raystar[y][t];
          best=mx(best,v-t);
          if(v==star[x]+star[y])break;
       }
       jointscore[x][y]=jointscore[y][x]=best;
    }
 }
 struct Twinlist{int simple,fee,net;};
 Twinlist flight[32][32][440];
 int nflight[32][32];
 void through(int a,int b,M p,int threshold,int &ab,int &ab0){
      int next[NW],head[512],high=0,lowrank=512;
      if(regularsize)for(int i=0;i<512;i++)head[i]=-1;
      if(regularsize)setBeam(a,b);
      ab=0;ab0=0;
      for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)base[x][y]=base[y][x]=bestp[x][y]=bestp[y][x]=nflight[x][y]=0;
      for(int i=0;i<m;i++){
         M v=w[i].m;
         if(v&p)continue;
         auto A=tbl[a][i],B=tbl[b][i];
         int z=mn(A.first+B.next,A.next+B.first);
         if(regularsize){z=mn(z,compound(v));twinupper[i]=z;}
         ab0=mx(ab0,z);int q=z-w[i].loss;
         if(regularsize&&q>threshold){
             twinloss[i]=feeW<1,true>(i);
             q=z-twinloss[i];
         }
         ab=mx(ab,q);
         if(q<=threshold)continue;
         if(regularsize){
            int j=q+256;
            next[i]=head[j];head[j]=i;
            high=mx(high,j);lowrank=mn(lowrank,j);
            continue;
         }
         for(M r=v;r;){
            int x=low(r);r^=bit(x);
            for(M s=r;s;s&=s-1){
               int y=low(s);
               if(q>base[x][y])base[x][y]=base[y][x]=q;
               if(z>bestp[x][y])bestp[x][y]=bestp[y][x]=z;
            }
         }
      }
      if(regularsize)for(int d=high;d>=lowrank;d--)for(int i=head[d];i>=0;i=next[i]){
         int z=twinupper[i],q=d-256;
         for(M r=w[i].m;r;){
            int x=low(r);r^=bit(x);
            for(M s=r;s;s&=s-1){
               int y=low(s);
               if(q>base[x][y])base[x][y]=base[y][x]=q;
               if(z>bestp[x][y])bestp[x][y]=bestp[y][x]=z;
               flight[x][y][nflight[x][y]++]={i,z,q};
            }
         }
      }
 }


 M prog(int x,int y,int v){
    if(x>y){int t=x;x=y;y=t;}
    int d=gcd[y-x][x<v?v-x:x-v];
    M g=0;
    for(int i=mn(x,v);i<=mx(y,v);i+=d)g|=bit(i);
    return g;
 }
 M strict(const Residue &r,M g,int k){
    M mask=ok(r,g,k);
    if(!mask||art(g))return mask;
    for(M h=g;h;h&=h-1){
       M t=pop(g)==4?g^bit(low(h)):g;
       if(!art(t)){
          M a=mask;
          for(M s=t;s;s&=s-1)a&=r.cover[low(s)][k];
          mask^=a;
       }
       if(pop(g)==3||!mask)break;
    }
    return mask;
 }

 struct ChoiceV{int index,fee,rank;};
 ChoiceV ahead[32][NW]; int totalV[32];
 ChoiceV partials[32][32][4600]; int ntarget[32][32];bool active;
 void sortV(){
    for(int b=0;b<n;b++){
       int count[512]={};
       for(int i=0;i<m;i++)if(!(w[i].m&bit(b)))count[256+tbl[b][i].first-w[i].loss]++;
       int k=0;
       for(int i=511;i>=0;i--){int t=count[i];count[i]=k;k+=t;}
       totalV[b]=k;
       for(int i=0;i<m;i++)if(!(w[i].m&bit(b))){
           int raw=tbl[b][i].first,l=raw-w[i].loss;
           ahead[b][count[256+l]++]={i,raw,l};
       }
       if(active)for(int a=0;a<n;a++)if(a!=b){
          int count2[512]={};
          ChoiceV unsorted[4600];int z=0;
          for(int ix=0;ix<ne[b];ix++){
             int i=indexed[b][ix];
             if(w[i].m&bit(a))continue;
             M r=w[i].m^bit(b);
             int v=afterfirst[a][i][pop(r&(bit(b)-1))],l=v-w[i].loss;
             unsorted[z++]={i,v,l};count2[256+l]++;
          }
          int size=0;for(int i=511;i>=0;i--){int v=count2[i];count2[i]=size;size+=v;}
          ntarget[a][b]=size;
          for(int i=0;i<size;i++)partials[a][b][count2[256+unsorted[i].rank]++]=unsorted[i];
       }
    }
 }
 int rank(M a,M b){
   M h=a&b;int x=low(h),y=high(h);
   return jointscore[x][y]+pair(low(a^h),high(a^h),b^h,2);
 }
 bool canonical(M a,M b,M c,M x,M y=0){
    if(pop(a)!=4||pop(b)!=4||pop(x)!=4)return true;
    M P=a&b;
    if(c&&pop(c&P)==1&&pop(x&P)==1&&x<c)return false;
    M t[4]={a,b,c,y};
    for(int i=0;i<4;i++)if(t[i]&&pop(x&t[i])==2){
       M r=x<t[i]?x:t[i],s=x<t[i]?t[i]:x,u=a<b?a:b,v=a<b?b:a;
       int l=rank(r,s),m=rank(u,v);
       if(l<m||(l==m&&(r<u||(r==u&&s<v))))return false;
    }
    return true;
 }
 struct Choice{M mask,v;int h;};
 struct Catalog{M epoch;int count;Choice family[96];};
 Catalog catalogs[60][60];M serial=0;
 struct Memo{M value;M epoch;int valid;};
 Memo memo[16384];
 struct Order {
    M W[4],support,U;
    int nw,k,point[12],dp[4096];
    Filter *f;

    int tier=0;M twin=0;
    M epoch=0;int cutoff=100000,prepared=0;
    M avail[20][20][4];
    void prepare(){
        if(prepared)return;
        for(int d=2;3*d<f->n;d++)for(int j=0;j<d;j++){
           auto&r=f->step[d].residue[j];
           for(int t=0;t<r.words;t++){
               M v=r.nwin?f->strict(r,W[0],t):0;
               for(int i=1;i<nw&&v;i++)v&=f->strict(r,W[i],t);
               if(twin)v&=~(r.shortap[t]&(r.cover[low(twin)][t]^r.cover[high(twin)][t]));
               avail[d][j][t]=v;
           }
        }
        prepared=1;
    }
    bool legal(M X){
        int key=(X*0x9e3779b97f4a7c15ULL)>>50;
        auto &m=f->memo[key];
        if(m.epoch==epoch&&m.value==X)return m.valid;
        m.epoch=epoch;m.value=X;m.valid=0;
        if(!f->compatible(W[0],W[1],W[2],nw==4?W[3]:X,nw==4?X:0))return false;
        prepare();int score[60]={};int greedy=0;
        for(int d=2;3*d<f->n;d++){
           int g=f->gcdcalc(d,60),v[20]={},best=0;
           for(M a=W[0];a;a&=a-1){
               int j=low(a)%d;
               auto&r=f->step[d].residue[j];
               if(r.nwin<=v[j%g])continue;
               int q=0;
               for(int t=0;t<r.words;t++)q+=pop(avail[d][j][t]&f->strict(r,X,t));
               v[j%g]=mx(v[j%g],q);best=mx(best,q);
           }
           greedy+=f->step[d].allowance-best;
           if(greedy>cutoff)return false;
           for(int i=0;i<60;i+=g)for(int j=0;j<g;j++)score[i+j]+=v[j];
        }
        for(int i=0;i<60;i++)if(f->reg-score[i]<=cutoff){m.valid=1;return true;}
        return false;
    }
    static inline M span(int x,int y){return bit(y)-2*bit(x);}
    struct Required{int count;M h[4];};
    int paid(int x,int y,M avoid,M labels,int old){
       if(x>y){int t=x;x=y;y=t;}
       namespace c=covering393;
       auto &a=c::tr[x][y];
       M pair=bit(x)|bit(y);
       Required need[4]={};int d=0,limit=0;
       for(int i=0;i<nw;i++)if(!(pair&W[i])){
          Required &b=need[d++];
          M hits=W[i]&~avoid;
          limit=mx(limit,pop(hits));
          for(;hits;hits&=hits-1){
              M q=f->prog(x,y,low(hits));
              if(q&avoid)continue;
              bool ok=true;
              for(int j=0;j<nw;j++)if(!f->art(q&W[j]))ok=false;
              if(ok)b.h[b.count++]=q^pair;
          }
          if(!b.count)return mn(old,limit);
       }
       if(!d||limit>=old)return old;
       for(M w=avoid;w;w&=w-1)labels&=~a.mand[low(w)];
       M inner=span(x,y);
       labels&=~avoid;
       int best=0;
       for(int j=0;j<a.count;j++)if(!(a.core[j]&avoid)){
          auto p=c::charge[x][y][j];
          M used=p.m|avoid|a.blocked;
          M have=labels&a.valid[j];
          int initial=f->n-2+p.bonus-pop(used)+pop(have);
          if(initial<=best)continue;
          M notok=inner&~a.core[j];
          M allowed[32]={};int states=1;
          for(int l=0;l<d;l++){
             M next[32];int c0=0;
             for(int m=0;m<need[l].count;m++){
               M ext=need[l].h[m];
               if(ext&notok)continue;
               ext&=~used;
               for(int z=0;z<states;z++){
                  M b=ext|allowed[z];int h=0;
                  while(h<c0&&(next[h]&~b))h++;
                  if(h<c0)continue;
                  if(c0==32)return old;
                  next[c0++]=b;
               }
             }
             states=c0;for(int z=0;z<c0;z++)allowed[z]=next[z];
          }
          for(int z=0;z<states;z++){
             M q=allowed[z];
             best=mx(best,initial-pop(q)-pop(q&have));
          }
          if(best>=2*old)return old;
       }
       return mn(old,mx(limit,best/2));
    }

    int fine(int x,int y,M avoid,int prior){
       if(x>y){int t=x;x=y;y=t;}
       namespace c=covering393;
       int n=f->n,g=y-x;
       auto &a=c::tr[x][y];
       M pair=bit(x)|bit(y),block=avoid|a.blocked;
       int best=0;
       for(int j=0;j<a.count;j++)if(!(a.core[j]&avoid)){
          auto v=c::charge[x][y][j];
          best=mx(best,n-2+v.bonus-pop(block|v.m));
       }
       if(best>=2*prior)return prior;
       auto &cat=f->catalogs[x][y];
       if(cat.epoch!=epoch){
       cat.count=0;cat.epoch=epoch;
       for(int d=1;d<=g;d++)if(g%d==0){
          int h=g/d;
          for(int b=x;b>=0;b-=d)for(int r=mx(y,b+2*d);r<n;r+=d){
             M H=c::ray[d][1+(r-b)/d]<<b;

             M v=c::marksby[b][r][d]&~a.blocked;
             if(!v)continue;
             if(twin&&pop(H)==3){
                M seen=H&twin;
                if(!seen)v&=~twin;
                else if(seen!=twin)v&=twin;
             }
             for(int i=0;i<nw&&v;i++){
                M g=H&W[i];
                if(!g){v&=W[i];continue;}
                if(!f->art(g)){v=0;break;}
                if(pop(g)>=2)for(M t=v&W[i];t;t&=t-1){
                   M q=bit(low(t));
                   if((q|H)!=W[i]&&!f->art(q|g))v^=q;
                }
             }
             if(!v)continue;
             if(tier>=3)for(M q=v;q;q&=q-1)if(!legal(H|bit(low(q))))v^=bit(low(q));
             if(!v)continue;
             if(cat.count>=96){cat.count=97;return prior;}
             cat.family[cat.count++]={H^pair,v,h};
          }
       }
       }
       if(cat.count>96)return prior;
       M support[96],order[96],all[64]={};int cnt=0;
       for(int i=0;i<cat.count;i++){
           auto &Y=cat.family[i];
           if((Y.mask&avoid)||!(Y.v&~avoid))continue;
           support[cnt]=Y.mask;order[cnt++]=bit(Y.h);
           all[Y.h]|=Y.v;
       }
       int base=n-2;
       for(int j=0;j<a.count;j++)if(!(a.core[j]&avoid)){
          auto p=c::charge[x][y][j];M s=c::basis[x][y][j].s;
          M possible=0;
          for(M t=s;t;t&=t-1)possible|=all[low(t)];
          M occ=block|p.m;
          possible&=~occ;
          int cost=base+p.bonus-pop(occ)+pop(possible);
          if(cost<=best)continue;
          for(int r=0;r<cnt;r++)if(order[r]&s){
              M v=support[r]&~occ;
              best=mx(best,cost-pop(v)-pop(v&possible));
              if(best>=2*prior)return prior;
              if(!v)break;
          }
       }
       return mn(prior,mx(0,best/2));
    }
    int price(int x,int y,M avoid){
        M pair=bit(x)|bit(y),block=avoid;
        int exceptional=0;
        for(int i=0;i<nw;i++)if(!(pair&~W[i])&&!f->art(W[i])){
           M free=W[i]&~(pair|avoid);
           if(!(W[i]&avoid))exceptional++;
           for(;free;free&=free-1){
              M q=bit(low(free))|pair;
              if(!f->art(q))block|=q^pair;
           }
        }
        int board=f->n-pop(block);
        int r=board-2;
        int b=pop(avoid);
        int clipped=mn(f->cap[x][y],(f->body[x][y]-b)/2);
        if(twin&&pop(pair&twin)==1){
           if(avoid&twin)clipped=mn(clipped,mn(f->cap5[x][y],(f->body5[x][y]-b)/2));
           else if(!f->art(pair|twin))clipped=mn(clipped,1+mn(f->cap5[x][y],(f->body5[x][y]-b-1)/2));
        }
        int t=f->single[x][y];
        if(t>=0&&f->conditional5[x][y]<clipped){
           if(bit(t)&avoid)clipped=f->conditional5[x][y];
           else{
              M q=pair|bit(t);
              for(int i=0;i<nw;i++){
                if(!(q&W[i]))clipped=mn(clipped,f->conditional5[x][y]+(pop(W[i]&~avoid)+1)/2);
              }
           }
        }
        for(int i=0;i<nw;i++)if(!(pair&W[i])){
           M common=~0ULL;
           int options=0;
           for(M t=W[i]&~block;t;t&=t-1){
              int v=low(t);M p=f->prog(x,y,v);
              if(p&block)continue;
              bool good=true;
              for(int j=0;j<nw;j++)if(!f->art(W[j]&p)){good=false;break;}
              if(!good)continue;
              common&=p;options++;
           }
           int partners=pop(W[i]&~block);
           int via=options?board-pop(common):0;
           if(options&&pop(common)>2){
               int keep=f->n;
               for(M a=common;a;a&=a-1)for(M b=a&(a-1);b;b&=b-1)
                   keep=mn(keep,f->cap[low(a)][low(b)]);
               via=mn(via,keep+partners);
           }
           r=mn(r,mx(partners,via));
        }
        auto &g=covering393::tr[mn(x,y)][mx(x,y)];
        M labels=g.labels;
        for(int i=0;i<nw;i++)if(!(pair&W[i])){
            M reach=W[i];
            for(M h=W[i];h;h&=h-1)reach|=g.reach[low(h)];
            labels&=reach;
        }
        clipped=mn(clipped,g.fee(avoid,labels));
        clipped=mn(clipped,mn(f->n-2-pop(avoid),r+exceptional));
        clipped=mn(clipped,mn(f->gross(x,y,4,avoid),exceptional+f->gross(x,y,4,block)));
        if(twin&&pop(pair&twin)==1){
           if(avoid&twin)clipped=mn(clipped,f->gross(x,y,5,avoid));
           else if(!f->art(pair|twin))clipped=mn(clipped,mx(f->gross(x,y,5,avoid),1+f->gross(x,y,5,avoid|(twin&~pair))));
        }
        if(tier){
           clipped=paid(x,y,avoid,labels,clipped);
           if(block!=avoid)clipped=mn(clipped,exceptional+paid(x,y,block,labels,clipped));
        }
        if(tier>=2)clipped=fine(x,y,avoid,clipped);
        return clipped;
    }
    int score(int x,M avoid){
       int v=mn(((pop(W[0])==3&&!(W[0]&bit(x)))||(pop(W[1])==3&&!(W[1]&bit(x))))?4*f->n:f->star[x],4*(f->n-pop(avoid))-14);
       for(int i=0;i<nw;i++)if(!(W[i]&bit(x))){
          M partners=W[i]&~avoid;
          int t=0;
          M taken=avoid;
          for(M j=partners;j;j&=j-1){
              t+=price(x,low(j),taken);
              taken|=bit(low(j));
          }
          v=mn(v,mn(t,f->S(x,partners,pop(avoid))));
       }
       return v;
    }

    int charged(int x,M t,M b){
       int total=0;
       for(M y=t&~b;y;y&=y-1){
          int a=low(y);
          total+=price(x,a,b);
          b|=bit(a);
       }
       return total;
    }
    int direct(int x,M avoid){
       int t=((pop(W[0])==3&&!(W[0]&bit(x)))||(pop(W[1])==3&&!(W[1]&bit(x))))?4*f->n:f->star[x];
       for(int i=0;i<nw;i++)if(!(W[i]&bit(x)))t=mn(t,charged(x,W[i],avoid));
       return t;
    }
    int fixedOff(M h){
       int best=10000;
       for(int k=0;k<nw;k++)for(int j=0;j<k;j++){
          M P=W[j]&W[k],D=W[j]^P,E=W[k]^P;
          int baseline=0;
          M B=h;
          for(M z=P&~h;z;z&=z-1){
             int x=low(z);
             baseline+=direct(x,B);B|=bit(x);
          }
          for(int flip=0;flip<2;flip++){
             int t=baseline;
             M r=B;
             for(M s=D;s&&t<best;s&=s-1){
                int x=low(s);
                t+=charged(x,E,r);
                r|=bit(x);
             }
             best=mn(best,t);
             M u=D;D=E;E=u;
          }
       }
       return best;
    }
    bool standard(Filter*p,M a,M b,M c,int target,M extra=0){
       f=p;epoch=++f->serial;prepared=0;W[0]=a;W[1]=b;W[2]=c;W[3]=extra;nw=extra?4:3;
       M common=a&b&c;
       for(int k=0;k<nw;k++)for(int j=0;j<k;j++){
          M P=W[j]&W[k],D=W[j]^P,E=W[k]^P;
          int baseline=0;
          M B=0;
          for(M z=P;z;){
             int x=low(z&common?z&common:z);
             baseline+=direct(x,B);B|=bit(x);z^=bit(x);
          }
          for(int flip=0;flip<2;flip++){
             int t=baseline;
             M r=B;
             for(M s=D;s&&t<=target;s&=s-1){
                int x=low(s);
                t+=charged(x,E,r);
                r|=bit(x);
             }
             if(t<=target)return true;
             M u=D;D=E;E=u;
          }
       }
       return false;
    }
    int run(int b,M avoid){
       for(int i=0;i<nw;i++)if(!(W[i]&~avoid))return 0;
       if(dp[b]>=0)return dp[b];
       int best=10000;
       for(int i=0;i<k;i++)if(!(b&(1<<i))){
          int x=point[i];
          int after=run(b|(1<<i),avoid|bit(x));
          if(after<best)best=mn(best,after+score(x,avoid));
       }
       return dp[b]=best;
    }
    int eval(Filter *p,M a,M b,M c,M d=0){
       f=p;epoch=++f->serial;prepared=0;
       W[0]=a;W[1]=b;W[2]=c;W[3]=d;nw=d?4:3;
       U=a|b|c|d;k=0;
       for(M s=U;s;s&=s-1)point[k++]=low(s);
       if(k>12)return 10000;
       for(int i=0;i<(1<<k);i++)dp[i]=-1;
       return run(0,0);
    }
 };
 int tight(M a,M b,M c,M twin,M extra=0){
    int prices[60]={};
    for(int d=2;3*d<n;d++){
       int g=gcdcalc(d,60);
       int v[20]={};
       for(M here=a;here;here&=here-1){
          int j=low(here)%d;
          auto &r=step[d].residue[j];
          if(r.nwin<=v[j%g])continue;
          int score=0;
          for(int t=0;t<r.words;t++){
             M val=strict(r,a,t)&strict(r,b,t)&strict(r,c,t);
             if(extra)val&=strict(r,extra,t);
             if(twin)val&=~(r.shortap[t]&(r.cover[low(twin)][t]^r.cover[high(twin)][t]));
             score+=pop(val);
          }
          v[j%g]=mx(v[j%g],score);
       }
       for(int j=0;j<60;j++)prices[j]+=v[j%g];
    }
    int mxr=0;for(int j=0;j<60;j++)mxr=mx(mxr,prices[j]);
    return reg-mxr;
 }
 int dpchecks,scan;
 bool compatible(M a,M b,M c,M v=0,M fifth=0){
    if(z>=A*T)return true;
    M W[5]={a,b,c,v,fifth};int k=fifth?5:v?4:3;
    int l[5],r[5];
    for(int t=0;t<k;t++){l[t]=left(W[t]);r[t]=right(W[t]);}

    int forced[66]={},sum=0;
    for(int t=0;t<k;t++){
       M subset=W[t]&((bit(R+1)-1)^(bit(L)-1));
       if(pop(subset)<3)continue;
       int x=low(subset);subset&=subset-1;
       int y=low(subset);subset&=subset-1;
       for(;subset;subset&=subset-1){
          int v=low(subset);
          if(y-x!=v-y){
             if(x>=P||v<=P)return false;
             int c=P-x;forced[c]=mx(forced[c],R-v+1);
          }
          x=y;y=v;
       }
    }
    int free=(A-1)*(T-1)-zlo;
    int miss=0,need=0,candidate=0,prev=0;
    for(int i=0;i<A;i++){
       int gap=mn(T,mx(0,(pop(a)==3?2:3)-i));
       for(int j=0;j<k;j++)if(l[j]>i)gap=mx(gap,r[j]);
       int h=mx(forced[i],prev);
       int locked=mx(1,T-(z-sum)/(A-i));
       need+=mn(gap,locked);
       miss+=mn(T,h+gap);
       sum+=h;prev=h;
       if(sum>z||need>e||miss>qhi)return false;
       int room=i?mn(T-h,free/i+1):T-h;
       candidate+=mx(0,room-gap);
    }
    return candidate>=A*T-qhi;
 }
 
 M dbg[8];
 bool survives(M a,M b,M c,M twin,int limit){
   dbg[0]=a;dbg[1]=b;dbg[2]=c;dbg[3]=twin;dbg[4]=limit;dbg[5]=dbg[6]=dbg[7]=0;
    
    if(!canonical(a,b,0,c)||!compatible(a,b,c))return false;
    int loss=pop(a)==4&&pop(b)==4?(twin?feeW<3,true>(rankW(a),rankW(b),rankW(c)):feeW<3>(rankW(a),rankW(b),rankW(c))):tight(a,b,c,twin);
    if(limit<=goal+loss||cheap(a,b,c,goal+loss))return false;
    Order o;o.twin=twin;
    if(o.standard(this,a,b,c,goal+loss))return false;
    if(true){o.tier=2;if(o.standard(this,a,b,c,goal+loss))return false;o.tier=0;}
    M h=a&b&c;
    if(!h){
    if(++dpchecks>120*stepcap)return true;
    if(o.eval(this,a,b,c)<=goal+loss)return false;
    o.tier=2;
    int val=o.eval(this,a,b,c);
    if(val<=goal+loss)return false;
    if(!(a&b&c)){
       for(int loop=0;loop<5;loop++){
          o.tier=3;o.cutoff=mn(val,limit)-goal-1;
          int v=o.eval(this,a,b,c);
          if(v<=goal+loss)return false;
          if(v>=val)break;
          val=v;
       }
    }
    return true;
    }
    int x=low(h);
    o.tier=2;
    int fixed=mn(limit-star[x],o.fixedOff(h));
    if(fixed+star[x]<=goal+loss)return false;
    int costs[32]={};
    for(int k=0;k<n;k++)if(x!=k)costs[k]=o.price(x,k,0);
    o.tier=0;
    for(int ix=0;ix<totalV[x];ix++){
        auto t=ahead[x][ix];
        if(fixed+t.rank<=goal)break;
        int i=t.index;
        M v=w[i].m;
        int count=fixed+t.fee;
        if(count<=goal+mx(loss,w[i].loss))continue;
        if(!(v&a)||!(v&b)||!(v&c)||!art(v&a)||!art(v&b)||!art(v&c))continue;
        int tprice=fixed;
        for(M t=v;t;t&=t-1)tprice+=costs[low(t)];
        count=mn(count,tprice);
        if(count<=goal+mx(loss,w[i].loss))continue;
        if(!canonical(a,b,c,v)||!compatible(a,b,c,v))continue;
        if(++scan>1500*stepcap)return true;
        int charged=pop(a)==4&&pop(b)==4&&!twin?feeW<4>(rankW(a),rankW(b),rankW(c),i):tight(a,b,c,twin,v);
        if(count<=goal+charged||cheap(a,b,c,goal+charged,v))continue;
        if(o.standard(this,a,b,c,goal+charged,v))continue;
        o.tier=2;bool enough=o.standard(this,a,b,c,goal+charged,v);o.tier=0;
        if(enough)continue;
        if(o.eval(this,a,b,c,v)<=goal+charged)continue;
        o.tier=2;
        int q=o.eval(this,a,b,c,v);
        for(int k=0;k<5&&q>goal+charged;k++){
           o.tier=3;o.cutoff=mn(count,q)-goal-1;
           int p=o.eval(this,a,b,c,v);if(p>=q)break;q=p;
        }
        if((dbg[5]=q)>goal+charged){dbg[6]=v;dbg[7]=charged;return true;}
        o.tier=0;
    }
    return false;
 }

 int cheap(M a,M b,M c,int target,M extra=0){
    M W[4]={a,b,c,extra};int k=extra?4:3;
    for(int h=0;h<k;h++){
       M R=W[h],common=R;
       for(int i=0;i<k;i++)common&=W[i];
       int total=0;
       M B=0;
       while(R){
          int x=low(R&common?R&common:R);
          int t=((pop(W[0])==3&&!(W[0]&bit(x)))||(pop(W[1])==3&&!(W[1]&bit(x))))?4*n:star[x];
          for(int i=0;i<k;i++)if(!(W[i]&bit(x))){
             int c=0;
             for(M y=W[i]&~B;y;y&=y-1)c+=cap[x][low(y)];
             t=mn(t,c);
          }
          total+=t;
          if(total>target)break;
          B|=bit(x);R^=bit(x);
       }
       if(total<=target)return 1;
    }
    return 0;
 }
 int twinCost(int x,int other,M v,int before){
    int ar[4]={},h=0;
    for(;v;v&=v-1){
        int y=low(v);
        int u=mn(cap[x][y],mn((body[x][y]-before)/2,n-2-before));
        if(before)u=mn(u,mn(cap5[x][y],(body5[x][y]-before)/2));
        else if(!art(bit(x)|bit(y)|bit(other)))u=mn(u,1+mn(cap5[x][y],(body5[x][y]-1)/2));
        else if(single[x][y]!=other)u=mn(u,conditional5[x][y]+1);
        int j=h++;while(j&&ar[j-1]>u){ar[j]=ar[j-1];j--;}ar[j]=u;
    }
    int r=0;
    for(int i=0;i<h;i++)r+=mn(ar[i],n-2-before-i);
    return r;
 }
 int calls=0, witness=-1;
 int exact(int a,int b,M p,M D,M E,int h,int threshold){
     for(M rd=D;rd;rd&=rd-1)for(M re=E;re;re&=re-1){
        int x=low(rd),y=low(re);
        if(x>y){int t=x;x=y;y=t;}
        if(base[x][y]<=threshold||bestp[x][y]<=threshold+h)continue;
        for(int k=0;k<nflight[x][y];k++){
           auto c=flight[x][y][k];
           if(c.net<=threshold)break;
           if(c.fee<=threshold+h)continue;
           int i=c.simple;
           M g=w[i].m;
           if((g&D&-D)&&low(rd)!=low(D))continue;
           if((g&E&-E)&&low(re)!=low(E))continue;
           int z=c.fee;
           int j=pop(D)==2&&pop(E)==2?feeW<3,true>(rankW(p|D),rankW(p|E),i):loss<3>(p|D,p|E,g,z-threshold);
           if(++calls>100000*stepcap)return 100000;
           if(z>threshold+j&&survives(p|D,p|E,g,p,z+goal-threshold)){witness=i;return z-j;}
        }
     }
     return 0;
 }
 int exactpartial(int a,int b,M D,M E,int h,int threshold){
   int adjusted=0;
   int raw=boundary(b,D,E,&adjusted);
   raw=mn(star[b],mx(cap[b][a]+part0[b][a],raw));
   adjusted=mn(opt[b],mx(cap[b][a]+part[b][a],adjusted));
   if(mn(raw+part[a][b],adjusted+part0[a][b])<=threshold||raw+part0[a][b]<=threshold+h)return 0;
   if(mn(star[b]+part[a][b],opt[b]+part0[a][b])<=threshold)return 0;
   if(star[b]+part0[a][b]<=threshold+h)return 0;
   M p=bit(a)|bit(b);
   for(int ix=0;ix<ntarget[a][b];ix++){
      auto t=partials[a][b][ix];
      if(raw+t.rank<=threshold)break;
      int i=t.index;
      M g=w[i].m;
      M r=g^bit(b);
      if(pop(r&D)==2&&!art(bit(b)|D))continue;
      if(pop(r&E)==2&&!art(bit(b)|E))continue;
      int v=t.fee;
      if(raw+v<=threshold+mx(h,w[i].loss)||adjusted+v<=threshold)continue;
      int j=pop(D)==2&&pop(E)==2?feeW<3>(rankW(p|D),rankW(p|E),i):loss<3>(p|D,p|E,g,raw+v-threshold);
      if(++calls>50000*stepcap)return 100000;
      if(raw+v>threshold+j&&survives(p|D,p|E,g,0,star[b]+v+goal-threshold)){witness=i;return star[b]+v-j;}
   }
   return 0;
 }

 int scarce(int a,int b,M p,int budget){
    // Two common roots, actual pair or >1 actual triple.
    if(goal<7*n-22){
       int price=cap[a][b]+part0[a][b]+part0[b][a]+4;
       if(price>goal&&a<=P&&b>=P&&vac(mn(A,P-a),mn(T,b-P))&&price>goal+loss<1>(p))return -1;
    }
    int v=mn(jointscore[a][b],mx(mn(star[b]+part[a][b],opt[b]+part0[a][b]),mn(star[a]+part[b][a],opt[a]+part0[b][a])));
    int v0=mx(star[b]+part0[a][b],star[a]+part0[b][a]);
    int v1=0,v2=0;
    if(star[a]+star[b]+n-4+3<=goal)return 1;
    through(a,b,p,goal-(n-4)-3,v1,v2);
    int score=mx(v,v1);
    if(score+n-4+3<=goal)return 1;
    int t[60],h=0;
    for(int x=0;x<n;x++)if(x!=a&&x!=b&&mn(x,a)<=P&&mx(x,b)>=P){
       M q=p|bit(x);
       if(!vac(left(q),right(q)))continue;
       for(int j=0;j<h;j++){
          int y=t[j];
          int off=mn(n-4,cap[x][y])+3;
          int val=mx(v,base[x][y]);
          if(val+off<=goal)continue;
          int l=loss<2>(q,p|bit(y));
          if(mx(v0,bestp[x][y])+off<=goal+l)continue;
          return -2;
       }
       t[h++]=x;
    }
    return 1;
 }
 // Case of a unique triple meeting a four-witness in two positions.
 int twotriple(int a,int b,M p,int h){
    int threshold=goal-2*n+9;
    int v=mn(jointscore[a][b],mx(mn(star[b]+part[a][b],opt[b]+part0[a][b]),mn(star[a]+part[b][a],opt[a]+part0[b][a])));
    int v0=mx(star[b]+part0[a][b],star[a]+part0[b][a]);
    int v1=0,v2=0;
    if(star[a]+star[b]<=threshold)return 1;
    through(a,b,p,threshold,v1,v2);
    if(mx(v,v1)<=threshold)return 1;
    for(int j=0;j<h;j++){
       M t=w[indlist[a][b][j]].m,g=t^p;
       int y=low(g),z=high(g);
       for(int x=0;x<n;x++)if(!(t&bit(x))&&mn(x,a)<=P&&mx(x,b)>=P){
          int off=mn(S(x,g,2),addcost(x,g,p));
          int val=mx(v,mx(base[x][y],base[x][z]));
          if(val+off<=goal)continue;
          M q=p|bit(x);
          if(!vac(left(q),right(q)))continue;
          int l=loss<2>(q,t);
          if(mx(v0,mx(bestp[x][y],bestp[x][z]))+off<=goal+l)continue;
          if(!art(q)&&length[low(q)][high(q)])continue;
          int H=goal-off;
          if(mn(v,v0-l)>H){
             if(exactpartial(a,b,bit(x),g,l,H)>H||exactpartial(b,a,bit(x),g,l,H)>H)return -3;
          }
          if(mx(base[x][y],base[x][z])>H&&exact(a,b,p,bit(x),g,l,H)>H)return -3;
       }
    }
    return 1;
 }
 int onetriple(){
    if(goal>=10*n-40)return 1;
    for(int i=0;i<m;i++){
       M g=w[i].m;int l=w[i].loss;
       if(goal+l>=10*n-40)continue;
       for(M r=g;r;r&=r-1){
          int a=low(r);M E=g^bit(a);
          int u=mn(star[a]-l,opt[a]);
          if(u+6*n-27<=goal)continue;
          int k=0,labels[60],values[60],next[60];
          for(int y=0;y<n;y++)if(!(g&bit(y))){
             int val=S(y,E,1);
             if(u+val+3*n-15<=goal)continue;
             int rest=S(y,E,2);
             for(int t=0;t<k;t++){
                 int x=labels[t];
                 if(mn(x,a)>P||mx(y,a)<P)continue;
                 int off=mn(values[t]+rest,next[t]+val);
                 if(u+off<=goal)continue;
                 off=mn(off,joincost(bit(x)|bit(y),E,bit(a)));
                 if(u+off<=goal)continue;
                 M p=bit(a)|bit(x)|bit(y);
                 if(!vac(left(p),right(p)))continue;
                 if(!art(p)&&length[low(p)][high(p)])continue;
                 int fee=loss<2>(p,g);
                 int H=goal-off;
                 if(star[a]<=H+fee)continue;
                 M D=bit(x)|bit(y);
                 int adjusted=0,raw=boundary(a,D,E,&adjusted);
                 if(raw<=H+fee||adjusted<=H)continue;
                 for(M hit=D;hit;hit&=hit-1)for(M pos=E;pos;pos&=pos-1){
                    int b=mn(low(hit),low(pos)),c=mx(low(hit),low(pos));
                    if(peak[a][b][c]<=H+fee||net[a][b][c]<=H)continue;
                    for(int j=0;j<hlist[b][c];j++){
                       int index=indlist[b][c][j];
                       M V=w[index].m;
                       if(V&bit(a)||pop(V&D)>1)continue;
                       int value=tbl[a][index].first;
                       if(value<=H+mx(fee,w[index].loss)||!art(V&g))continue;
                       if(++calls>10000*stepcap)return -4;
                       if(loss<3>(p,g,V,value-H)>=value-H)continue;
                       if(survives(p,g,V,0,value+off))return -4;
                    }
                 }
             }
             labels[k]=y;values[k]=val;next[k++]=rest;
          }
       }
    }
    return 1;
 }
 int shortrows(int *out){
    if(goal>=10*n-40)return 1;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
       M p=bit(a)|bit(b);
       int v=1;
       
       if(v>0&&hlist[a][b])v=twotriple(a,b,p,hlist[a][b]);
       if(v<0){out[4]=a;out[5]=b;return v;}
    }
    return onetriple();
 }

 int wide[60][60];
 bool anywide[60][60];
 int partialside(int x,int y){
    int best=0;
    for(int i=0;i<ne[y];i++){
       M z=w[indexed[y][i]].m;
       if(z&bit(x))continue;
       int v=mn(S(x,z^bit(y),1),addcost(x,z^bit(y),bit(y)));
       best=mx(best,v);
    }
    return mn(best,part0[x][y]);
 }
 int narrow(int a,int b,int *out){
    M p=bit(a)|bit(b);
    int t=partialside(a,b)+partialside(b,a)+wide[a][b];
    if(t+4>goal&&a<=P&&b>=P&&vac(mn(A,P-a),mn(T,b-P))&&t+4>goal+loss<1>(p))return -1;
    int h=0,labels[60],regulars=0;
    for(int x=0;x<n;x++)if(!(p&bit(x))&&mn(a,x)<=P&&mx(b,x)>=P){
       M q=p|bit(x);
       if(!vac(left(q),right(q)))continue;
       if(!art(q)&&length[low(q)][high(q)])continue;
       labels[h++]=x;
       if(art(q))regulars++;
    }
    if(h<2)return 1;
    int shortfee=mn(h,4);
    if(t+regulars+n-4<=goal&&jointscore[a][b]+n-4+shortfee<=goal)return 1;
    for(int i=0;i<h;i++)for(int j=0;j<i;j++){
       int x=labels[j],y=labels[i];
       M A=p|bit(x),B=p|bit(y);
       int off=tied(x,y,p);
       if(t+regulars+mn(cap5[x][y],off)<=goal&&jointscore[a][b]+off+shortfee<=goal)continue;
       int lv=phase<2>(A,B);
       if(t+regulars+mn(cap5[x][y],off)>goal+lv){
           out[6]=x;out[7]=y;out[8]=t;out[9]=off;out[10]=lv;return -20;
       }
       if(jointscore[a][b]+off+shortfee<=goal)continue;
       for(int ix=0;ix<hlist[x][y];ix++){
           int k=indlist[x][y][ix];
           M V=w[k].m;if(V&p)continue;
           int total=mn(tbl[a][k].first+tbl[b][k].next,tbl[a][k].next+tbl[b][k].first)+off+shortfee;
           if(total<=goal+mx(lv,w[k].loss))continue;
           int g=tight(A,B,V,0);
           if(total<=goal+g)continue;
           Order test;
           if(test.standard(this,A,B,V,goal+g-shortfee))continue;
           if(test.eval(this,A,B,V)<=goal+g-shortfee)continue;
           out[6]=x;out[7]=y;out[8]=total;out[9]=off;out[10]=g;return -21;
       }
    }
    return 1;
 }
 int stepcap;
 int run(int wanted,int *out,int mode){
    covering393::qhi=qhi;covering393::lmin=L;covering393::rmin=R;
    int shell=z>=A*T?0:qhi-wanted+(z+e-qhi)/3;stepcap=shell>=24?2:shell>=12?5:shell>=6?10:shell>=3?25:shell?80:3000;
   if(n>32||mode!=3)return -30;
   regularsize=false;zlo=mx(0,wanted-e);grid();setup();regular();forcedWindows();
   goal=B-reg-A*T+wanted;
   maxcost=12*n-64;
   if(maxcost<=goal)return 1;
   generate();
   out[0]=m;out[1]=reg;out[2]=goal;
   if(!m)return 1;
   if(mode!=1&&mode!=3&&goal<9*n-33){
      assess();rootDiscount();
      for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
         int v=scarce(a,b,bit(a)|bit(b),goal);
         anywide[a][b]=v<0;wide[a][b]=cap[a][b];
      }
   }
   dual();cover();precharge();makemarks();
   assess();rootDiscount();active=mode!=3;sortV();
   if(mode!=1&&mode!=3){
      if(goal<9*n-33){
         for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)if(anywide[a][b]){
            int v=narrow(a,b,out);
            if(v<0){out[4]=a;out[5]=b;return v;}
         }
      }
      calls=dpchecks=scan=0;
      goal--;
      int v=shortrows(out);
      goal++;
      if(v<0||mode==2){out[14]=dpchecks;out[15]=calls;return v;}
   }
   int nd=0,nt=0;calls=0;dpchecks=scan=0;
   int lim=goal-4*n+20;
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
      int h=hlist[a][b];if(h<2)continue;
      int coarse=mn(jointscore[a][b],mn(opt[a]+star[b],opt[b]+star[a]));
      if(coarse<=lim)continue;
      M p=bit(a)|bit(b);
      int AB=0,AB0=0;
      int ph=mx(mn(star[b]+part[a][b],opt[b]+part0[a][b]),mn(star[a]+part[b][a],opt[a]+part0[b][a]));
      int ph0=mx(star[b]+part0[a][b],star[a]+part0[b][a]);
      if(mode==3)ph=ph0=0;
      through(a,b,p,lim,AB,AB0);
      int v=mn(jointscore[a][b],mx(ph,AB));
      if(v<=lim)continue;
      nd++;
      for(int i=0;i<h;i++){
         int t=indlist[a][b][i];M r=w[t].m^p;
         list[i]={::low(r),high(r),w[t].loss,t};
      }
      for(int i=0;i<h;i++)for(int j=0;j<i;j++){
         Edge D=list[i],E=list[j];
         M f=bit(E.j)|bit(E.k),g=bit(D.j)|bit(D.k);
         if(f&g)continue;
         int F=pair(D.j,D.k,f,2);
         int H=goal-F;
         if(v<=H)continue;
         F=mn(F,joincost(f,g,p));
         H=goal-F;
         if(v<=H)continue;
         int v0=mn(AB,mx(mx(base[D.j][E.j],base[D.j][E.k]),mx(base[D.k][E.j],base[D.k][E.k])));
         int l=mx(D.l,E.l);
         int sv=mx(mx(bestp[D.j][E.j],bestp[D.j][E.k]),mx(bestp[D.k][E.j],bestp[D.k][E.k]));
         if(sv<=H+l)v0=0;
         if(v0<=H&&ph<=H||mx(AB0,ph0)<=H+l)continue;
         nt++;
         l=feeW<2>(D.ind,E.ind);
         if(mx(AB0,ph0)<=H+l)continue;
         v0=mn(v0,sv-feeW<2,true>(D.ind,E.ind));
         int v1=mn(ph,ph0-l);
         if(v0>H){
           
           v0=exact(a,b,p,f,g,l,H);
         }
         if(v1>H)v1=mx(exactpartial(a,b,f,g,l,H),exactpartial(b,a,f,g,l,H));
         if(mx(v0,v1)>H){
           out[3]=nd;out[4]=a;out[5]=b;out[6]=D.j;out[7]=D.k;out[8]=E.j;out[9]=E.k;
           out[10]=v0;out[11]=v1;out[12]=F;out[13]=l;out[14]=dpchecks;out[15]=calls;
           return 0;
         }
      }
   }
   out[3]=nd;out[14]=dpchecks;out[15]=calls;
   return 1;
 }
};
Filter q;
}
extern "C" int wing428(int n,int A,int T,int z,int e,int l,int wanted,int mode,int amin,int tmin,int qhi,int *out){
 q.amin=amin;q.tmin=tmin;q.qhi=qhi;
 q.n=n;q.A=A;q.T=T;q.z=z;q.e=e;q.L=l;q.P=l+A-1;q.R=q.P+T-1;q.o=n+1-A-T;
 return q.run(wanted,out,mode);
}

extern "C" void wing428cap(int *data){
for(int i=0;i<q.n;i++)for(int j=0;j<q.n;j++)data[64*i+j]=q.cap[i][j];if(q.witness>=0){M v=q.w[q.witness].m;for(int i=0;i<4;i++){data[4096+i]=low(v);v&=v-1;}}
}

extern "C" void debug428(unsigned long long *a){for(int i=0;i<8;i++)a[i]=q.dbg[i];a[8]=q.scan;a[9]=q.dpchecks;}
