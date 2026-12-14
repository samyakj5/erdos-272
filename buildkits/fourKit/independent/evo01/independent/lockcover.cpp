// k=h=4. Average compulsory interval costs and enumerate possible 4-witnesses.
namespace deck{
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
 int n,A,T,z,e,L,P,R,o,B,target,reg,Q,goal;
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

 int cap5[60][60];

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
 int df[2][60][60],avoid[60][60],special[60][60];
 void dual(int S,int h){
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
       int g=y-x;
       int best=cap[x][y],best5=best;
       df[0][x][y]=df[1][x][y]=special[x][y]=500;avoid[x][y]=-1;
       if(best*2<=n-2){cap5[x][y]=cap5[y][x]=best;continue;}
       int prev=T;
       for(int left=0;left<A;left++){
          int right=z/(left+1);
          if(right>=prev)continue;
          prev=right;
          int a=L+left,b=R-right;
          int avail=n-(b-a+1)-(x<a||x>b)-(y<a||y>b);
          int total=n-2+avail+savings(x,y,a,b);
          int fee=feeall(x,y);
          if(n-2+avail>=best*2+h+12)continue;
          int bad=0,bv=-1;M used=0;int charges=0;
          int costs[64]={},lower[64]={},upper[64]={};
          for(int v=0;v<n;v++)if(v!=x&&v!=y){
             int d=gcd[g][v<x?x-v:v-x];
             if(!middle(x,y,a,b,v,d,costs,lower,upper)){bv=v;if(++bad>mx(h-4,S-3))break;continue;}
             if(!(used&bit(d))){used|=bit(d);charges+=tau[d]-1;}
          }
          if(bad>mx(h-4,S-3))continue;
          int pay=avail+2*fee+charges;
          if(bad<=h-4)df[1][x][y]=mn(df[1][x][y],n-2+mx(0,pay-(h-3)));
          int cost=n-2+mx(0,pay-(S-3));
          if(bad<=S-4)df[0][x][y]=mn(df[0][x][y],cost);
          if(bad==S-3&&cost<special[x][y]){special[x][y]=cost;avoid[x][y]=bv;}
          if(bad>=2)continue;
          int w=(n-2+avail+2*fee+charges)/2;
          if(!bad){
             int j=0,k=0;
             for(int s=1;s<g;s++)if(costs[s]){
                if(lower[s]+s+upper[s]>n){j=n*n;break;}
                j++;k+=costs[s]==2;
             }
             w=mn(w,(total+j+mn(k,multi[g]))/2);
             best=mn(best,w);
          }
          best5=mn(best5,w);
       }
       cap[x][y]=cap[y][x]=best;
       cap5[x][y]=cap5[y][x]=mn(best5,best);
    }
 }


};
}
// For each passed anchor c and ordinary geometry count possible private marks.
// C interface uses an explicit result array, no library calls and no allocation.
using W=unsigned long long;
static inline int low(W x){return __builtin_ctzll(x);}
static inline int high(W x){return 63-__builtin_clzll(x);}
static inline W bit(int x){return W(1)<<x;}
static inline W less(int x){return bit(x)-1;}
static inline int mn(int a,int b){return a<b?a:b;}
static inline int mx(int a,int b){return a>b?a:b;}
static inline int gc(int a,int b){while(b){int c=a%b;a=b;b=c;}return a<0?-a:a;}
static inline bool ap(W b){
 if(!b)return false;
 b>>=low(b);if(b==1)return true;
 const int d=low(b-1);
 // Every set bit other than the first must have its predecessor.
 return !((b-1)&~(b<<d));
}
static inline bool viable(W b,int p,int L,int R,int z,int e){
 if(high(b)<p||low(b)>p)return false;
 W left=b&less(p+1), right=b&~less(p);
 int i=left?mn(p-high(left),p-L+1):p-L+1;
 int j=right?mn(low(right)-p,R-p+1):R-p+1;
 // A cell not hitting b is absent, whether covered or not.
 if(i*j>z+e)return false;
 W t=b&(less(R+1)^less(L));
 if(!t)return false;
 if(ap(t))return true;
 // Each consecutive crooked triple forces a rectangle of uncovered cells.
 // Walk from left to right, adding exactly the new area at each change.
 int a=low(t);t&=t-1;int d=low(t);t&=t-1;
 int prev=L-1,area=0;
 while(t){
   int f=low(t);t&=t-1;
   if(d-a!=f-d){
     int x=mn(p,a),y=mx(p,f);
     area+=(x-prev)*(R-y+1);
     prev=x;
     if(area>z)return false;
   }
   a=d;d=f;
 }
 return i*j+area<=e+z;
}

// joint lower bounds on the number of required positions in a pair class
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
static int ordinary(int n,int p,int L,int R,int z,int x,int y){
 int l=mn(p,x)-L+1,r=R-mx(p,y)+1;
 if(l<=0||r<=0||l*r<=z)return n;
 int *v=price[x][y];int q=0;
 for(int i=0;i<l&&i*r<=z;i++){
    int j=x<p?mn(r-1,(z-i*r)/(l-i)):0;
    q=mx(q,v[L+i]+v[n]-v[R+1-j]);
    if(y<=p)break;
 }
 return q;
}
struct Mark{
 int first,second,cap,avoid,special;
 int fee(int i)const{return mn(cap,mn(first-i,(second-i)/2));}
};
static void marked(int n,int p,int L,int R,int z,int e,int S,int H,int *tax,Mark ar[64][64],Mark au[64][64]){
 W masks[2][64][64]={};
 // For each progression compute every permitted one-point extension
 // and charge the possible free labels in one operation per incident pair.
 for(int d=1;d*(S-2)<n;d++)for(int a=0;a+d*(S-2)<n;a++){
   W m=0;
   for(int b=a;b<n;b+=d){
      m|=bit(b);
      if(b-a<(S-2)*d)continue;
      W rest=less(n)&~m;
      if(a>=d)rest&=~bit(a-d);
      if(b+d<n)rest&=~bit(b+d);
      if(a>p)rest&=less(p+1);
      if(b<p)rest&=~less(p);
      W marks=0;
      while(rest){
         W f=rest&-rest;rest^=f;
         if(viable(m|f,p,L,R,z,e))marks|=f;
      }
      if(!marks)continue;
      const bool big=b-a>=(H-2)*d;
      for(int x=a;x<b;x+=d)for(int y=x+d;y<=b;y+=d){
          masks[0][x][y]|=marks;
          if(big)masks[1][x][y]|=marks;
      }
   }
 }
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
   int cap=ordinary(n,p,L,R,z,x,y);
   int g=y-x;
   W obs=0;
   if(!(g&1))obs|=bit(x+g/2);
   if(x>=g)obs|=bit(x-g);
   if(y+g<n)obs|=bit(y+g);
   if(x>=L&&y<=R){
      int l=mn(p,x)-L+1,r=R-mx(p,y)+1;
      if(l*r>z||x>=p||y<=p){
         int a=mn(x,p),b=mx(y,p);
         if(y<=p||l*r>z)a=mn(a,L+z/r);
         if(x>=p||l*r>z)b=mx(b,R-z/l);
         if(y<=p)a=L;
         if(x>=p)b=R;
         obs|=(less(b+1)^less(a))&~(bit(x)|bit(y));
      }
   }
   for(int side=0;side<=1;side++){
      auto out=side?au:ar;
      int k=side?H:S;
      int d=(x>=g&&y+g<n&&(((k==4||k==5)&&(g==6||g==12||g==18))||(k==6&&g==12)));
      out[x][y]=out[y][x]=Mark{n-k+1+d,n-2+hullmark(x,y,n,k,masks[side][x][y],tax[x*n+y]),mn(cap,(n-2+mandatory(x,y,n,k,masks[side][x][y],obs))/2)};
   }
 }
}
static inline int choose(int *a,int w,int x){
  if(x<=a[w-1])return 0;
  int i=w-1;
  while(i>0&&a[i-1]<x){a[i]=a[i-1];--i;}a[i]=x;
  return 1;
}
// Each ordered set of partners can be taken in any order. Averaging
// over all its orders preserves the decrement for earlier exclusions.
static int hits(Mark *m,int n,int w,int extra,int avoid){
  int a[16]={};
  for(int x=0;x<n;x++)if(x!=avoid){
    int score=0;for(int j=0;j<w;j++)score+=m[x].fee(extra+j);
    choose(a,w,score);
  }
  int v=0;for(int j=0;j<w;j++)v+=a[j];return v/w;
}
static int box(Mark m[64][64],int n,int v,int w,int cap){
 // Joint first-hit classes for v x w batches, not excluding common points yet if requested.
 int out=0;
 if(v==1){for(int x=0;x<n;x++)out=mx(out,hits(m[x],n,w,cap,x));return out;}
 if(v==2||v==3){
   // Sum each pair of row sums. This bounds the general v by twice
   // the desired sum after a factor v-1. Average over all v! w! orders.
   int f[64][64];
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
     int r=0;for(int i=0;i<v;i++)for(int j=0;j<w;j++)r+=m[x][y].fee(cap+i+j);
     f[x][y]=f[y][x]=r;
   }
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
     int b[16]={};
     for(int u=0;u<n;u++)if(u!=x&&u!=y)choose(b,w,f[x][u]+f[y][u]);
     int r=0;for(int j=0;j<w;j++)r+=b[j];out=mx(out,r);
   }
   return out/(2*w);
 }
 return 100000;
}
// k=4, h>=5. s=minimum measured size. b=1,2,3 as in tight/rods.

// The compulsory h-row must have a progressive trace on the two pivot arms
// and on every ordinary-covered subinterval. It must hit every actual member
// in a central rectangle. Use one such compulsory interval at a time.
static int linkedPairs(Mark*m,int n,int c,int h,int*cost){
    // For a first hit y preceded by v in B, the v-exclusion may allow the stronger dual charge.
    int saving[64]={};W used=0;
    for(int y=0;y<n;y++)if(y!=c&&m[y].avoid>=0){
        for(int i=1;i<h;i++)saving[y]+=i*mx(0,m[y].fee(i)-(m[y].special-i)/2);
    }
    int opt[16]={};int pairs=0;int lev=h-1;
    for(int y=0;y<n;y++)if(saving[y]&&!(used&bit(y))){
        int v=m[y].avoid;
        if(used&bit(v))continue;
        used|=bit(y)|bit(v);pairs++;
        int both=(cost[y]+cost[v])*lev-saving[y]-(m[v].avoid==y?saving[v]:0);
        int either=mx(cost[y],cost[v])*lev;
        for(int i=h;i>=1;i--){
            if(i>=2)opt[i]=mx(opt[i],opt[i-2]+both);
            opt[i]=mx(opt[i],opt[i-1]+either);
        }
    }
    if(!pairs)return 100000;
    for(int y=0;y<n;y++)if(y!=c&&!(used&bit(y))){
        for(int i=h;i>=1;i--)opt[i]=mx(opt[i],opt[i-1]+cost[y]*lev);
    }
    return opt[h]/(lev*h);
}
static int prescribed(Mark*m,int n,int p,int L,int R,int z,int e,int h,int c){
 int cost[64]={},best=hits(m,n,h,0,c);
 for(int y=0;y<n;y++)if(y!=c)for(int i=0;i<h;i++)cost[y]+=m[y].fee(i);
 cost[c]=-200000;
 if(n<=58)best=mn(best,linkedPairs(m,n,c,h,cost));
 int S[3][2]={{L,p},{p,R},{0,0}},w=0;
 for(int x=L;x<=p;x++){
   int y=R-z/(x-L+1);
   if(y>=p&&y-x>w){w=y-x;S[2][0]=x;S[2][1]=y;}
 }
 int inner=n,ca=0,cb=n-1;
 for(int x=L;x<=p;x++){
    int i=p-x+1,t=e/i+1;
    if(p+t-1>R||(x-L+1)*(R-p-t+2)<=z)t=(z+e)/i+1;
    if(p+t-1<=R&&t+i-1<inner){inner=t+i-1;ca=x;cb=p+t-1;}
 }
 if(inner<n){
   int mxin=-1,a[16]={};
   for(int x=0;x<n;x++)if(x!=c){
      if(x>=ca&&x<=cb)mxin=mx(mxin,cost[x]);
      choose(a,h,cost[x]);
   }
   if(mxin<0)return 0;
   int s=mxin;for(int i=0;i<h-1;i++)s+=a[i];best=mn(best,s/h);
 }
 for(int l=0;l<3;l++){
   if(l==2&&!w)continue;
   int a=S[l][0],b=S[l][1];
   int price[16]={},outside[16]={};
   for(int i=1;i<=h;i++)price[i]=-99999;
   for(int x=0;x<n;x++)if(x!=c&&(x<a||x>b))choose(outside,h,cost[x]);
   for(int x=a;x<=b;x++)if(x!=c){
      price[1]=mx(price[1],cost[x]);
      for(int d=1;d+x<=b;d++){
         int score=cost[x];
         for(int y=x+d,j=2;y<=b&&j<=h;y+=d,j++){
           if(y==c)break;
           score+=cost[y];price[j]=mx(price[j],score);
         }
      }
   }
   int r=0,q=0;
   for(int i=0;i<=h;i++){
      if(i>0){if(i>n-(b-a+1)-(c<a||c>b))break;r+=outside[i-1];}
      if(h==i&&a<=ca&&cb<=b)continue;
      q=mx(q,r+price[h-i]);
   }
   best=mn(best,q/h);
 }
 return best;
}
static int rseen[64][64][2][16],regularFee[64][64][2][16][64];
static int* regular(int n,int p,int s,int h){
  int&t=rseen[n][p][s-4][h];int*r=regularFee[n][p][s-4][h];
  if(t)return r;
  for(int d=2;d*(s-1)<n;d++){
    int absent=0, cR[64]={};
    for(int j=0;j<d;j++){
      int c0=0;
      for(int x=j;x<=p;x+=d)for(int y=x+(s-1)*d;y<n;y+=d)if(y>=p){
         if(y-x>=(h-1)*d)c0++;
         else for(int z=x;z<=y;z+=d)cR[z]++;
      }
      for(int c=j;c<n;c+=d)cR[c]+=c0;
      absent=mx(absent,c0);
    }
    for(int c=0;c<n;c++)r[c]+=mx(absent,cR[c]);
  }
  t=1;return r;
}

// B, a compulsory h-member missing c, has to hit every regular member.
// Charge some of the deficit of choosing y in B to each possible step d.
// At the step d containing c, enumerate nearest B hits on both sides of c.
// Every interval containing c misses B unless it reaches an actual hit.
static int linked(Mark*m,int n,int p,int s,int h,int c,int old){
 int cast[64]={},score[64]={},top[16]={};
 int high=(n-1)/(s-1);
 for(int y=0;y<n;y++)if(y!=c){
    for(int i=0;i<h;i++)score[y]+=m[y].fee(i);
    choose(top,h,score[y]);
    for(int d=2;d<=high;d++)if((c-y)%d==0)cast[y]++;
 }
 int best=old;
 for(int turn=0;turn<3;turn++){
    int t=turn==0?top[h-1]:turn==1?top[h-2]:top[h/2];
    if(turn&&t==top[h-1])continue;
    int val=t*h;
    int pay[64]={};
    for(int y=0;y<n;y++)if(y!=c){
       if(score[y]>=t)val+=score[y]-t;
       else if(cast[y])pay[y]=(t-score[y])/cast[y];
    }
    for(int d=2;d<=high;d++){
       int M=0,N=0,U=0;
       for(int a=0;a<d;a++){
          int lo=(n-1-a)/d,x=(p-a)/d,y=(p-a+d-1)/d;
          if(a>p)continue;
          int tot=0;
          for(int j=0;j<=x;j++)tot+=mx(0,lo-mx(y,j+h-1)+1);
          if(a==c%d)N=tot;
          else M=mx(M,tot);
       }
       int le=c/d,ri=(n-1-c)/d;
       int needl=c>p?(c-p+d-1)/d:0, needr=c<p?(p-c+d-1)/d:0;
       int table[61][61]={},all=0;
       for(int i=0;i<=le;i++)for(int j=0;j<=ri;j++){
          int add=(i>=needl&&j>=needr&&i+j>=s-1);
          if(add&&i+j>=h-1)N--;
          if(add)all++;
          table[i+1][j+1]=add+table[i][j+1]+table[i+1][j]-table[i][j];
       }
       M*=h;
       for(int i=1;i<=le+1;i++)for(int j=1;j<=ri+1;j++){
          int q=h*(N+all-table[i][j])-(i>le?0:pay[c-i*d])-(j>ri?0:pay[c+j*d]);
          M=mx(M,q);
       }
       val+=M;
    }
    best=mn(best,val/h);
 }
 return best;
}

// For every d and y on the rooted lattice choose a nonnegative integer price.
// The nearest avoider labels at d are in the avoider. Subtract their prices
// on this grid and add all selected prices once in the rooted cost.
// Scaling all costs by h keeps the first-hit average exact.
struct Ledger {
 int nx,ny,A,other,own;
 int loss[34][34];
};
static int rent(Mark*m,int n,int p,int L,int R,int z,int e,int s,int h,int c,int old,int aim){
 int score[64]={},rate[22][64]={},weight[64]={},minv=old;
 int high=(n-1)/(s-1); Ledger lg[22];
 for(int y=0;y<n;y++)if(y!=c){
    for(int i=0;i<h;i++)score[y]+=m[y].fee(i);
    weight[y]=score[y];
 }
 int base=0;
 for(int d=2;d<=high;d++){
   Ledger &g=lg[d];int M=0,N=0;
   for(int a=0;a<d&&a<=p;a++){
     int lo=(n-1-a)/d,x=(p-a)/d,y=(p-a+d-1)/d;
     int tot=0;
     for(int j=0;j<=x;j++)tot+=mx(0,lo-mx(y,j+h-1)+1);
     if(a==c%d)N=tot;
     else M=mx(M,tot);
   }
   g.nx=c/d;g.ny=(n-1-c)/d;
   int nl=mx(0,(c-p+d-1)/d),nr=mx(0,(p-c+d-1)/d);
   for(int i=0;i<=g.nx+1;i++)g.loss[i][0]=0;
   for(int j=0;j<=g.ny+1;j++)g.loss[0][j]=0;
   for(int i=0;i<=g.nx;i++)for(int j=0;j<=g.ny;j++){
       int add=i>=nl&&j>=nr&&i+j>=s-1;
       if(add&&i+j>=h-1)N--;
       g.loss[i+1][j+1]=h*add+g.loss[i][j+1]+g.loss[i+1][j]-g.loss[i][j];
   }
   g.own=h*N+g.loss[g.nx+1][g.ny+1];
   g.other=h*M;
 }
 int top[16]={};for(int y=0;y<n;y++)if(y!=c)choose(top,h,score[y]);
 int init=top[h-1];
 for(int y=0;y<n;y++)if(y!=c){
    int count=0;
    for(int d=2;d<=high;d++)if((c-y)%d==0&&lg[d].own>lg[d].other)count++;
    if(count&&init>score[y]){
       int v=(init-score[y])/count;
       for(int d=2;d<=high;d++)if((c-y)%d==0&&lg[d].own>lg[d].other)rate[d][y]=v;
       weight[y]+=v*count;
    }
 }
 int best=minv;
 for(int turn=0;turn<16;turn++){
    int here=0;
    W chosen=0;
    for(int t=0;t<h;t++){
       int u=-1,x=-1;
       for(int y=0;y<n;y++)if(y!=c&&!(chosen&bit(y))&&weight[y]>u){u=weight[y];x=y;}
       chosen|=bit(x);here+=u;
    }
    int cost=here;
    if(n<=58&&turn%2==0)cost=mn(cost,h*linkedPairs(m,n,c,h,weight)+h-1);
    int change=0;
    for(int d=2;d<=high;d++){
       Ledger &g=lg[d];
       int opt=g.other;W hits=0;
       for(int i=1;i<=g.nx+1;i++){
          int a=c-i*d;
          int left=g.own-(a<0?0:rate[d][a]);
          if(left<=opt)continue;
          for(int j=1;j<=g.ny+1;j++){
             int b=c+j*d;
             if(left-g.loss[i][j]<=opt)break;
             int q=left-g.loss[i][j]-(b<n?rate[d][b]:0);
             if(q>opt){opt=q;hits=(a<0?0:bit(a))|(b<n?bit(b):0);}
          }
       }
       cost+=opt;
       W delta=hits^chosen;
       while(delta){
          int y=low(delta);delta&=delta-1;
          if((y-c)%d)continue;
          int step=mx(1,h*(turn<3?6:turn<6?3:turn<10?2:1)/2);
          int u=(hits&bit(y))?step:-mn(rate[d][y],step);
          rate[d][y]+=u;weight[y]+=u;change|=(u!=0);
       }
    }
    best=mn(best,cost/h);
    if(!change||best<=aim)break;
 }
 return best;
}


// Each potential regular missing c is a further hitting list.
// Test all values of the through-c crooked count by sweeping sorted breakpoints.
static int otherHits(Mark*m,int n,int p,int L,int R,int z,int e,int s,int h,int c,int cap,int old,int aim){
 if(cap<1||old<=aim)return old;
 int stop[4096],grp[4096],ptr[4096],head[2049];int cnt=0;
 if(cap>=2048)return old;
 for(int i=0;i<=cap;i++)head[i]=-1;
 int have[64][64]={},hi[64]={}; int M=0;
 int row[64][64]={};
 for(int y=0;y<n;y++)if(y!=c){
    int q=0;
    for(int j=1;j<=n;j++){
       q+=mx(0,m[y].fee(j-1));
       row[y][j]=q;
    }
 }
 int positions[64];
 for(int d=1;d*(s-1)<n;d++){
    int start=d==1?L:0,end=d==1?R:n-1;
    for(int j=start;j<start+d&&j<=p;j++){
       int length=(end-j)/d+1;
       for(int i=0;i<length;i++)positions[i]=j+i*d;
       int ix=j%d;
       for(int k=(d==1?1:s);k<=length;k++){
          int q=0,ct=0;
          for(int y=0;y<length;y++){
             if(positions[y]==c)ct++;else q+=row[positions[y]][k];
             if(y>=k){
               if(positions[y-k]==c)ct--;else q-=row[positions[y-k]][k];
             }
             if(y+1<k||positions[y]<p||positions[y+1-k]>p||(!ct&&k<h))continue;
             have[d][ix]++;
             if(!ct&&q<k*cap){
                 if(cnt==4096)return old;
                 int v=q/k;
                 stop[cnt]=d;grp[cnt]=ix;ptr[cnt]=head[v];head[v]=cnt++;
             }
          }
       }
       hi[d]=mx(hi[d],have[d][ix]);
    }
    if(d>1)M+=hi[d];
 }
 int req=(p-L+1)*(R-p+1)-z-e;
 int best=0;
 for(int t=0;t<=cap;t++){
    if(have[1][0]<req)return mn(best,old);
    if(t+M>=old)return old;
    best=mx(best,t+M);
    for(int i=head[t];i!=-1;i=ptr[i]){
        int d=stop[i],j=grp[i];
        have[d][j]--;
        if(d>1&&have[d][j]==hi[d]-1){
            int f=0;
            for(int a=0;a<d;a++)f=mx(f,have[d][a]);
            M-=hi[d]-f;hi[d]=f;
        }
    }
 }
 return mn(best,old);
}

extern "C" int tally(int n,int p,int L,int R,int z,int e,int h,int b,int bonus,int* tax,int* debug){
 if(n<21||n>60||L>p||R<p||L<0||R>=n||h<5||h>12||b<1||b>3)return -1;
 init(n);
 Mark lower[64][64],upper[64][64];
 marked(n,p,L,R,z,e,b==1?4:5,h,tax,lower,upper);
 if(n<=58){
  deck::Filter t;
  t.n=n;t.P=p;t.L=L;t.R=R;t.A=p-L+1;t.T=R-p+1;t.o=n-R+L-1;t.z=z;t.e=e;
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)t.cap[x][y]=lower[x][y].cap;
  t.setup();t.dual(b==1?4:5,h);
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)
  {
    lower[x][y].cap=lower[y][x].cap=b==1?t.cap[x][y]:t.cap5[x][y];
    upper[x][y].cap=upper[y][x].cap=mn(upper[x][y].cap,t.cap5[x][y]);
    lower[x][y].second=mn(lower[x][y].second,t.df[0][x][y]);
    upper[x][y].second=mn(upper[x][y].second,t.df[1][x][y]);
    lower[x][y].avoid=t.avoid[x][y];lower[x][y].special=t.special[x][y];
    lower[y][x]=lower[x][y];upper[y][x]=upper[x][y];
  }
 }
 int *fees=regular(n,p,b==1?4:5,h);int worst=-1;
 int first=0,u1=0,u2=0,u3=0,u32=0;
 for(int x=0;x<n;x++){
    int miss=0;
    // No crossing cell of length below h avoiding x may occur.
    for(int i=0;i<h-1&&i<=p-L;i++){
       int j=mn(h-2-i,R-p);
       miss+=x<p-i||x>p+j?j+1:mx(0,x-p);
    }
    if(miss<=z+e){
       int star=prescribed(lower[x],n,p,L,R,z,e,h,x);int val=star+fees[x];
       if(val>first)val=linked(lower[x],n,p,b==1?4:5,h,x,val);
       if(val>first)val=rent(lower[x],n,p,L,R,z,e,b==1?4:5,h,x,val,first);
       if(val>first)val=otherHits(lower[x],n,p,L,R,z,e,b==1?4:5,h,x,star,val,first);
       if(val>first){first=val;worst=x;}
    }
    int y=hits(upper[x],n,3,1,x);
    if(y>u1){u2=u1;u1=y;}else u2=mx(u2,y);
    u3=mx(u3,hits(upper[x],n,1,2,x));
    u32=mx(u32,hits(upper[x],n,3,2,x));
 }
 if(worst<0)return 0;
 int v=0,k22=0;
 if(b==1){
   k22=box(upper,n,2,2,2);
   // one pair, or two triples, or a unique triple, or a pair of 4s
   v=mx(mx(u1+u3+n-1,u1+mn(u2,u32)+1),u1+k22);
 }else if(b==2)v=box(upper,n,3,3,1)+(n-1)/3;
 else v=u1+mn(u2,u32)+box(upper,n,1,1,3)+n;
 debug[0]=first;debug[1]=worst;debug[2]=fees[worst];debug[3]=u3;debug[4]=u32;debug[5]=k22;debug[6]=v;
 return first+v;
}


