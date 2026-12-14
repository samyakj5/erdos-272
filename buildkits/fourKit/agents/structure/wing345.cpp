#include "cover340.hpp"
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
const int NW=430000;
struct Filter{
 int n,A,T,z,e,L,P,R,o,B,target,reg,Q,goal;bool small;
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
       if(j>T||(A-i+1)*(T-j+1)<=z)j=(z+e)/i+1;
       if(j<=T&&i+j-1<m&&P-i+1>=va&&P+j-1<=vb){li=i;lj=j;m=i+j-1;}
    }
    if(m==n)return;
    apply(P-li+1,P+lj-1,va,vb);
    int prev=T+1;
    for(int i=1;i<=A;i++){
       int j=e/i+1;
       if(j>T||(A-i+1)*(T-j+1)<=z)j=(z+e)/i+1;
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
       int paid=(A-i+1)*(T-j+1)>z?e:e+z;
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
           if(tri[i][j]>e+z||covered[i][j]>e)gate[i][j]=mn(gate[i][j],len);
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

 void cover(){
   namespace c=covering340;
   c::init(n);c::highlen=small;
   int tax[64*64]={};
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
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
       cap[x][y]=cap[y][x]=mn(cap[x][y],ar[x][y].cap);
       cap5[x][y]=cap5[y][x]=mn(cap[x][y],mn(cap5[x][y],au[x][y].cap));
       body[x][y]=body[y][x]=mn(body[x][y],ar[x][y].second);
       body5[x][y]=body5[y][x]=mn(body[x][y],au[x][y].second);
   }
 }

 int tied(int x,int y,M avoid){
    auto &b=covering340::tr[mn(x,y)][mx(x,y)];
    return mn(cap[x][y],mn(n-2-pop(avoid),b.fee(avoid,b.labels)));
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
     if(x>=L&&y<=R){
       int a=mn(P,x)-L+1,b=R-mx(P,y)+1;
       if(y<=P)w=n-o-mn(T-1,z/a);
       else if(x>=P)w=n-o-mn(A-1,z/b);
       else if(a*b>z){
         w=n;
         for(int i=0;i<a&&i*b<=z;i++){
           int j=mn(b-1,(z-i*b)/(a-i));
           w=mn(w,n-o-i-j);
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
 int S(int x,M a,int k=0){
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
        int c=0,ns=0;for(int k=0;k<4;k++)r.shortap[k]=0;
        for(int x=j;x<=P;x+=d)for(int y=x+(small?4:3)*d;y<n;y+=d)if(y>=P){
            if(y==x+3*d){ns++;r.shortap[c/64]|=bit(c%64);}for(int u=x;u<=y;u+=d)r.cover[u][c/64]|=bit(c%64);
            c++;
        }
        r.words=(c+63)/64;r.nwin=c;
        if(c&&!vac(mn(A,(P-j+n*d)%d),mn(T,(j-P+n*d)%d)))r.nwin=0;
        best=mx(best,c-mx(0,ns-2));
      }
      step[d].allowance=best;reg+=best;
    }
    B=n*(n-1)/2+(n+3)/4;
 }
 static inline M ok(const Residue&r,M g,int k){
   M hit=0,xorhit=0,all=~0ULL;
   while(g){int x=low(g);g&=g-1;M z=r.cover[x][k];hit|=z;xorhit^=z;all&=z;}
   return hit&(~r.shortap[k]|xorhit|all);
 }
 template<int q> int loss(M a,M b=0,M c=0,int bound=100000){
    int v=0;
    for(int d=2;3*d<n;d++){
       int best=0;
       for(M tmp=a;tmp;tmp&=tmp-1){
          int j=low(tmp)%d;
          auto &r=step[d].residue[j];
          if(r.nwin<=best)continue;
          int hits=0,ns=0;
          for(int k=0;k<r.words;k++){
             M p=ok(r,a,k);
             if(q>=2)p&=ok(r,b,k);
             if(q>=3)p&=ok(r,c,k);
             hits+=pop(p);ns+=pop(p&r.shortap[k]);
          }
          best=mx(best,hits-mx(0,ns-2));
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
   int shortabs=0;
   for(int a=0;a<A&&a<3;a++)for(int b=0;b<T&&a+b<3;b++)if((a>=i||b>=j)&&(A-a)*(T-b)>z)shortabs++;
   int empty=i*j;
   if(empty+shortabs>z+e||shortabs>e)return 0;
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

 template<int K> int phase(M a,M b=0){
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
          if(u*v+ia*ja-mn(ia,u)*mn(ja,v)>z+e)continue;
          if(K==2&&u*v+ix*jx-mn(ix,u)*mn(jx,v)>z+e)continue;
          for(int t=0;t<w.words;t++){
             M hit=strict(w,a,t);if(K==2)hit&=strict(w,b,t);
             score+=pop(hit);ns+=pop(hit&w.shortap[t]);
          }
          ar[j%f]=mx(ar[j%f],score-mx(0,ns-2));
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
       int v=phase<1>(u);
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

 int peak[60][60][60],net[60][60][60],ne[60],indexed[60][30000];
 int boundary(int a,M D,M E,int *fee){
    int best=0,y=0;
    for(M r=D;r;r&=r-1)for(M s=E;s;s&=s-1){
       int x=low(r),v=low(s);
       best=mx(best,peak[a][x][v]);y=mx(y,net[a][x][v]);
    }
    *fee=y;
    return best;
 }
 void assess(){
    for(int a=0;a<n;a++){
        int v=0,best=0;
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
           int y=S(a,r),l=w[i].loss;
           int q=S(a,r,1);
           tbl[a][i]={(short)y,(short)q};
           best=mx(best,y);v=mx(v,y-l);
           for(;r;r&=r-1){
             int b=low(r);int t=S(a,w[i].m^bit(b),1);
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
           if(i>z+e||j>e){limit=v;break;}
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
                   if(b>=P&&b>=a+(small?4:3)*d){
                      if(b==a+3*d)s[v]++;else h[v]++;
                   }
                }
             }
             int used=0,shorts=0;
             for(int t=limit;t>=0;t--){
                used+=h[t];shorts+=s[t];
                best[t]=mx(best[t],used+mn(2,shorts));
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
 void through(int a,int b,M p,int threshold,int &ab,int &ab0){
      ab=0;ab0=0;
      for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)base[x][y]=base[y][x]=bestp[x][y]=bestp[y][x]=0;
      for(int i=0;i<m;i++){
         M v=w[i].m;
         if(v&p)continue;
         auto A=tbl[a][i],B=tbl[b][i];
         int z=mn(A.first+B.next,A.next+B.first);
         ab0=mx(ab0,z);int q=z-w[i].loss;
         ab=mx(ab,q);
         if(q<=threshold)continue;
         for(M r=v;r;){
            int x=low(r);r^=bit(x);
            for(M s=r;s;s&=s-1){
               int y=low(s);
               if(q>base[x][y])base[x][y]=base[y][x]=q;
               if(z>bestp[x][y])bestp[x][y]=bestp[y][x]=z;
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
 struct Order {
    M W[4],support,U;
    int nw,k,point[12],dp[4096];
    Filter *f;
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
        auto &g=covering340::tr[mn(x,y)][mx(x,y)];
        M labels=g.labels;
        for(int i=0;i<nw;i++)if(!(pair&W[i])){
            M reach=W[i];
            for(M h=W[i];h;h&=h-1)reach|=g.reach[low(h)];
            labels&=reach;
        }
        clipped=mn(clipped,g.fee(avoid,labels));
        return mn(clipped,mn(f->n-2-pop(avoid),r+exceptional));
    }
    int score(int x,M avoid){
       int v=mn(f->star[x],4*(f->n-pop(avoid))-14);
       for(int i=0;i<nw;i++)if(!(W[i]&bit(x))){
          M partners=W[i]&~avoid;
          int t=0;
          for(M j=partners;j;j&=j-1)t+=price(x,low(j),avoid);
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
       int t=f->star[x];
       for(int i=0;i<nw;i++)if(!(W[i]&bit(x)))t=mn(t,charged(x,W[i],avoid));
       return t;
    }
    bool standard(Filter*p,M a,M b,M c,int target,M extra=0){
       f=p;W[0]=a;W[1]=b;W[2]=c;W[3]=extra;nw=extra?4:3;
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
       f=p;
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
          int score=0,ns=0;
          for(int t=0;t<r.words;t++){
             M val=strict(r,a,t)&strict(r,b,t)&strict(r,c,t);
             if(extra)val&=strict(r,extra,t);
             if(twin)val&=~(r.shortap[t]&(r.cover[low(twin)][t]^r.cover[high(twin)][t]));
             score+=pop(val);ns+=pop(val&r.shortap[t]);
          }
          v[j%g]=mx(v[j%g],score-mx(0,ns-2));
       }
       for(int j=0;j<60;j++)prices[j]+=v[j%g];
    }
    int mxr=0;for(int j=0;j<60;j++)mxr=mx(mxr,prices[j]);
    return reg-mxr;
 }
 int dpchecks,scan;
 bool compatible(M a,M b,M c,M v=0){
    M W[4]={a,b,c,v};int k=v?4:3;
    int l[4],r[4];
    for(int t=0;t<k;t++){l[t]=left(W[t]);r[t]=right(W[t]);}
    int Mct=0,need=0,lower=0;
    for(int i=0;i<A;i++){
       int gap=mn(T,mx(0,3-i));
       for(int j=0;j<k;j++)if(l[j]>i)gap=mx(gap,r[j]);
       int locked=mx(0,T-z/(A-i));
       Mct+=gap;need+=mn(gap,locked);
       if(need>e||Mct>e+z)return false;
    }
    for(int i=0;i<k;i++){
       M r=W[i];
       int a=low(r);r&=r-1;int b=low(r);r&=r-1;int c=low(r);r&=r-1;int d=low(r);
       int width=0;
       if(a>=L&&d<=R){
          if(a+c!=2*b)width=mx(width,(mn(P,a)-L+1)*(R-mx(c,P)+1));
          if(b+d!=2*c)width=mx(width,(mn(P,b)-L+1)*(R-mx(d,P)+1));
       }
       lower=mx(lower,width);
    }
    return lower<=z;
 }
 
 bool survives(M a,M b,M c,M twin,int limit){
    
    if(!compatible(a,b,c))return false;
    int loss=tight(a,b,c,twin);
    if(limit<=goal+loss||cheap(a,b,c,goal+loss))return false;
    Order o;
    if(o.standard(this,a,b,c,goal+loss))return false;
    if(++dpchecks>10000)return true;
    if(o.eval(this,a,b,c)<=goal+loss)return false;
    M h=a&b&c;
    if(!h)return true;
    int x=low(h);
    int fixed=limit-star[x];
    for(int i=0;i<m;i++){
        M v=w[i].m;
        if(v&h)continue;
        int count=fixed+tbl[x][i].first;
        if(count<=goal+mx(loss,w[i].loss))continue;
        if(!(v&a)||!(v&b)||!(v&c)||!art(v&a)||!art(v&b)||!art(v&c))continue;
        if(!compatible(a,b,c,v))continue;
        if(++scan>12000)return true;
        int charged=tight(a,b,c,twin,v);
        if(count<=goal+charged||cheap(a,b,c,goal+charged,v))continue;
        if(o.standard(this,a,b,c,goal+charged,v))continue;
        if(o.eval(this,a,b,c,v)>goal+charged)return true;
    }
    return false;
 }

 int calls,exam,witness;
 int bound3(int a,M d){
    int best[3]={};
    for(int y=0;y<n;y++)if(!(d&bit(y))&&y!=a){
        int v=S(y,d,1);
        if(v<=best[2])continue;
        for(int j=0;j<3;j++)if(v>best[j]){int u=v;v=best[j];best[j]=u;}
    }
    return mn(9*n-45,best[0]+best[1]+best[2]);
 }

 int cheap(M a,M b,M c,int target,M extra=0){
    M W[4]={a,b,c,extra};int k=extra?4:3;
    for(int h=0;h<k;h++){
       M R=W[h],common=R;
       for(int i=0;i<k;i++)common&=W[i];
       int total=0;
       M B=0;
       for(int j=0;j<4;j++){
          int x=low(R&common?R&common:R);
          int t=star[x];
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
        if(before)u=mn(u,cap5[x][y]);
        else if(single[x][y]!=other)u=mn(u,conditional5[x][y]+1);
        int j=h++;while(j&&ar[j-1]>u){ar[j]=ar[j-1];j--;}ar[j]=u;
    }
    int r=0;
    for(int i=0;i<h;i++)r+=mn(ar[i],n-2-before-i);
    return r;
 }
 int full3(M d,M e){
    int s1=0,s2=0;
    int t=1;
    for(M v=d;v;v&=v-1)s1+=S(low(v),e,t++);
    t=1;
    for(M v=e;v;v&=v-1)s2+=S(low(v),d,t++);
    return mn(s1,s2);
 }
 
 short high3[60][NW];
 bool pairtest(int a,int b,int j,int other,int lv){
    if(opt[b]<opt[a]||(opt[b]==opt[a]&&b<a))return false;
    int cost=high3[b][j];
    return cost+mn(opt[b],mn(star[b],(int)tbl[b][other].first)-lv)>goal;
 }
 int check(int a,M D,M E,int off,int lv,int idD,int idE){
    M p=bit(a);
    int threshold=goal-off;
    for(M g=D;g;g&=g-1)for(M h=E;h;h&=h-1){
      int x=low(g),y=low(h);
      bool useD=pairtest(a,x,idD,idE,lv),useE=pairtest(a,y,idE,idD,lv);
      if(!(useD||useE)||!useD&&!art(D)||!useE&&!art(E))continue;
      int xb=x,yb=y;
      if(x>y){int w=x;x=y;y=w;}
      if(peak[a][x][y]<=threshold+lv||net[a][x][y]<=threshold)continue;
      for(int ix=0;ix<hlist[x][y];ix++){
        int i=indlist[x][y][ix];
        M v=w[i].m;
        if(v&p)continue;
        int s=tbl[a][i].first;
        if(s<=threshold+mx(lv,w[i].loss))continue;
        M dx=v&D,ex=v&E;
        if(pop(dx)%2!=1||pop(ex)%2!=1)continue;
        if(pop(dx)==3&&!art(dx)||pop(ex)==3&&!art(ex))continue;
        int l=mx(lv,w[i].loss);
        if(pop(dx)==1&&(!useD||mn(high3[xb][idD],high3[xb][i])+mn(star[xb],(int)tbl[xb][idE].first)<=goal+l))continue;
        if(pop(ex)==1&&(!useE||mn(high3[yb][idE],high3[yb][i])+mn(star[yb],(int)tbl[yb][idD].first)<=goal+l))continue;
        if(++calls>15000000)return 100000;
        if(loss<3>(D|p,E|p,v,s-threshold)>=s-threshold)continue;
        if(survives(D|p,E|p,v,0,off+s)){witness=i;return s;}
      }
    }
    return 0;
 }
 int price3[60],aidx[NW],val3[NW],idx3[NW][3];

 M corona[60][60],triple[1000],extra[1000];
 int inward(int x,int y,int z){
    int t=mn(3*n-15,mn(part0[z][x],part0[z][y]));
    return star[x]+part0[y][x]+t;
 }
 int singlearms(M group){
    int v=0;
    for(M w=group;w;w&=w-1){
       int z=low(w);
       M q=group^bit(z);
       int x=low(q),y=high(q);
       v=mx(v,mn(inward(x,y,z),inward(y,x,z)));
    }
    return v;
 }

 struct Selected{int raw[60],net[60];};
 void singlelabels(int d,int e,int f,M avoid,Selected&res){
    M D=bit(d)|bit(e)|bit(f);
    for(int t=0;t<n;t++)res.raw[t]=res.net[t]=-10000;
    for(int j=0;j<ne[d];j++){
        int k=indexed[d][j];M X=w[k].m;
        if((X&D)!=bit(d)||X&avoid)continue;
        M T=X^bit(d);
        int p=mn(tbl[e][k].first,star[e]);
        int q=mn(S(e,T,1),addcost(e,T,bit(d)));
        int r=mn(S(f,T,2),addcost(f,T,bit(d)|bit(e)));
        int total=mn(p,cap[d][e]+q)+q+r;
        int l=w[k].loss;
        for(M s=T;s;s&=s-1){
           int y=low(s);
           res.raw[y]=mx(res.raw[y],total);
           res.net[y]=mx(res.net[y],total-l);
        }
    }
 }
 bool paired(M D,M avoid,int limit,int fee){
    for(M r=D;r;r&=r-1){
        int f=low(r),d=low(D^bit(f)),e=high(D^bit(f));
        if(mn(inward(d,e,f),inward(e,d,f))<=limit+fee)continue;
        Selected a,b;singlelabels(d,e,f,avoid,a);singlelabels(e,d,f,avoid,b);
        for(int y=0;y<n;y++)if(mn(a.raw[y]-fee,a.net[y])+mn(b.raw[y]-fee,b.net[y])>2*limit)return true;
    }
    return false;
 }

 int trialchecks;
 int loneweight(int d,int e,int f,int k){
      M X=w[k].m,T=X^bit(d);
      int p=mn(tbl[e][k].first,star[e]);
      int q=mn(S(e,T,1),addcost(e,T,bit(d)));
      int r=mn(S(f,T,2),addcost(f,T,bit(d)|bit(e)));
      return mn(p,cap[d][e]+q)+q+r;
 }
 bool exactpaired(M D,int a,int b,int limit,int fee){
    M avoid=bit(a)|bit(b),W1=D|bit(a),W2=D|bit(b);
    for(M r=D;r;r&=r-1){
        int f=low(r),d=low(D^bit(f)),e=high(D^bit(f));
        if(mn(inward(d,e,f),inward(e,d,f))<=limit+fee)continue;
        Selected sd,se;singlelabels(d,e,f,avoid,sd);singlelabels(e,d,f,avoid,se);
        M present=0;
        for(int y=0;y<n;y++)if(mn(sd.raw[y]-fee,sd.net[y])+mn(se.raw[y]-fee,se.net[y])>2*limit)present|=bit(y);
        if(!present)continue;
        for(int i=0;i<ne[d];i++){
           int t=indexed[d][i];M X=w[t].m;
           if(X&avoid||(X&D)!=bit(d)||!(X&present))continue;
           int w1=loneweight(d,e,f,t),l1=mx(fee,w[t].loss);
           for(M s=X&present;s;s&=s-1){
              int y=low(s),v=mn(y,e),z=mx(y,e);
              if(w1-l1+mn(se.raw[y]-l1,se.net[y])<=2*limit)continue;
              for(int j=0;j<hlist[v][z];j++){
                 int h=indlist[v][z][j];M Y=w[h].m;
                 if(Y&avoid||(Y&D)!=bit(e)||pop(X&Y)%2==0||!art(X&Y))continue;
                 if(++trialchecks>500000)return true;
                 int w2=loneweight(e,d,f,h),l2=mx(l1,w[h].loss);
                 if(w1+w2<=2*(limit+l2))continue;
                 int h3=tight(W1,W2,X,0,Y);
                 if(w1+w2<=2*(limit+h3))continue;
                 Order q;
                 if(q.standard(this,W1,W2,X,goal+h3,Y))continue;
                 if(q.eval(this,W1,W2,X,Y)<=goal+h3)continue;
                 return true;
              }
           }
        }
    }
    return false;
 }
 int large(int wanted,int *out){
   grid();setup();regular();
   goal=B-reg-A*T+wanted;
   maxcost=11*n-46;
   if(maxcost<=goal)return 1;
   generate();
   out[0]=m;out[1]=reg;out[2]=goal;
   if(!m)return 1;
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)corona[a][b]=0;
   for(int i=0;i<m;i++)for(M r=w[i].m;r;r&=r-1){
       int x=low(r);
       M q=w[i].m^bit(x);
       if(art(q))corona[low(q)][high(q)]|=bit(x);
   }
   int groups=0;
   for(int a=0;a<n;a++)for(int b=a+2;b<n;b+=2){
      M u=corona[a][b];
      if(pop(u)<2)continue;
      triple[groups]=bit(a)|bit((a+b)/2)|bit(b);
      extra[groups++]=u;
   }
   if(!groups)return 1;
   forcedWindows();dual();cover();assess();rootDiscount();
   out[3]=groups;trialchecks=0;
   for(int i=0;i<groups;i++){
      M D=triple[i],Q=extra[i];
      int c=singlearms(D);
      if(c+n-5>goal&&paired(D,0,goal-(n-5),0)){
         for(M x=Q;x;x&=x-1)for(M y=x&(x-1);y;y&=y-1){
            int a=low(x),b=low(y);
            int rem=tied(a,b,D);
            int v=c+rem;
            if(v<=goal)continue;
            int fee=phase<2>(D|bit(a),D|bit(b));
            if(v<=goal+fee)continue;
            if(!paired(D,bit(a)|bit(b),goal-rem,fee))continue;
            if(!exactpaired(D,a,b,goal-rem,fee))continue;
            out[4]=low(D);out[5]=high(D);out[6]=a;out[7]=b;out[8]=v;
            return -10;
         }
      }
      for(int j=0;j<groups;j++){
         M E=triple[j];
         if((D&E)||pop(E&Q)<2||pop(extra[j]&~D)<2)continue;
         int t=9*n-36;
         int a=0;for(M g=D;g;g&=g-1)a+=S(low(g),E,0);
         t=mn(t,a);
         if(t+2*(n-5)<=goal)continue;
         t=mn(t,joincost(D,E,0));
         int best=0;
         for(M x=extra[j]&~D;x;x&=x-1)for(M y=x&(x-1);y;y&=y-1)
            best=mx(best,tied(low(x),low(y),E));
         for(M x=E&Q;x;x&=x-1)for(M y=x&(x-1);y;y&=y-1){
            int u=low(x),v=low(y);
            int c=t+best+tied(u,v,D);
            if(c<=goal)continue;
            if(c<=goal+phase<2>(D|bit(u),D|bit(v)))continue;
            bool open=false;
            for(M r=extra[j]&~D;r;r&=r-1)for(M s=r&(r-1);s;s&=s-1){
                int off=t+tied(u,v,D)+tied(low(r),low(s),E);
                if(off<=goal)continue;
                if(off<=goal+tight(D|bit(u),D|bit(v),E|bit(low(r)),0,E|bit(low(s))))continue;
                open=true;
            }
            if(!open)continue;
            out[4]=low(D);out[5]=high(D);out[6]=low(E);out[7]=high(E);out[8]=c;
            return -11;
         }
      }
   }
   return 1;
 }
 int run(int wanted,int *out,int mode){
    if(mode==1){small=true;return normal(wanted,out);}
    small=false;
    int rich=large(wanted,out);
    if(rich!=1){
       if(mode==2)return rich;
       return normal(wanted,out);
    }
    if(mode==2)return 1;
    small=true;
    return normal(wanted,out);
 }
 int normal(int wanted,int *out){
   grid();setup();regular();forcedWindows();
   goal=B-reg-A*T+wanted-(small?13:0);
   maxcost=13*n-59;
   if(maxcost<=goal)return 1;
   generate();
   out[0]=m;out[1]=reg;out[2]=goal;
   if(!m)return 1;
   dual();cover();
   if(small)for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){cap[x][y]=cap5[x][y];body[x][y]=body5[x][y];}
   assess();rootDiscount();
   int nd=0,nt=0;calls=0;dpchecks=scan=0;exam=0;
   for(int i=0;i<m;i++)for(M g=w[i].m;g;g&=g-1){
       int a=low(g);
       high3[a][i]=mn(star[a]-w[i].loss,opt[a])+9*n-45>goal?bound3(a,w[i].m^bit(a)):0;
   }
   for(int a=0;a<n;a++){
      M p=bit(a);int h=0;
      if(opt[a]+9*n-45<=goal)continue;
      for(int i=0;i<m;i++)if(w[i].m&p){
          int l=w[i].loss;
          int limit=mn(star[a]-l,opt[a]);
          if(limit+9*n-45<=goal)continue;
          M d=w[i].m^p;
          int v=high3[a][i];
          if(v+limit<=goal)continue;
          for(int j=0;j<3;j++){idx3[h][j]=low(d);d&=d-1;}
          aidx[h]=i;val3[h]=v;h++;
      }
      if(h<2)continue;
      nd+=h;
      for(int i=0;i<h;i++){
         int u=aidx[i];M D=w[u].m^p;int L=w[u].loss;
         for(int b=0;b<n;b++)if(b!=a&&!(D&bit(b)))price3[b]=S(b,D,1);
         for(int j=0;j<i;j++){
             int y=aidx[j];M E=w[y].m^p;
             if(D&E)continue;
             int limit=mn(star[a]-mx(w[y].loss,L),opt[a]);
             int off=mn(val3[i],val3[j]);
             if(off+limit<=goal)continue;
             if(price3[idx3[j][0]]+price3[idx3[j][1]]+price3[idx3[j][2]]+limit<=goal)continue;
             if(++exam>10000000)return -8;
             off=full3(D,E);
             if(off+limit<=goal)continue;
             off=mn(off,joincost(D,E,p));
             if(off+limit<=goal)continue;
             int adjusted=0,raw=boundary(a,D,E,&adjusted);raw=mn(raw,star[a]);
             if(adjusted+off<=goal||raw+off<=goal+mx(w[y].loss,L))continue;
             int loss2=loss<2>(D|p,E|p,0,raw+off-goal);
             if(raw+off<=goal+loss2)continue;
             loss2=phase<2>(D|p,E|p);
             if(raw+off<=goal+loss2)continue;
             nt++;
             int score=check(a,D,E,off,loss2,u,y);
             if(score){
                out[3]=nd;out[4]=a;
                for(int t=0;t<3;t++){out[5+t]=idx3[i][t];out[8+t]=idx3[j][t];}
                out[11]=score;out[12]=off;out[13]=loss2;out[14]=dpchecks;out[15]=calls;
                return 0;
             }
         }
      }
   }
   out[3]=nd;out[11]=exam;out[13]=nt;out[14]=dpchecks;out[15]=calls;
   return 1;
 }
};
Filter q;
}
extern "C" int wing345(int n,int A,int T,int z,int e,int l,int wanted,int mode,int *out){
 q.n=n;q.A=A;q.T=T;q.z=z;q.e=e;q.L=l;q.P=l+A-1;q.R=q.P+T-1;q.o=n+1-A-T;
 return q.run(wanted,out,mode);
}
