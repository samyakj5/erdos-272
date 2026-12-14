namespace covering393{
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
static int lmin,rmin,qhi;
static inline bool viable(W b,int p,int L,int R,int z,int e){
 if(high(b)<p||low(b)>p)return false;
 W left=b&less(p+1), right=b&~less(p);
 int i=left?mn(p-high(left),p-L+1):p-L+1;
 int j=right?mn(low(right)-p,R-p+1):R-p+1;
 // A cell not hitting b is absent, whether covered or not.
 if(i*j>qhi)return false;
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
 return i*j+area<=qhi;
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
static Levy charge[64][64][64],more[64][64][64];
static W ray[64][64];

struct Basis{W s,m,pm;int fee;};
static Basis basis[64][64][64];
static void spec(int n,int x,int y){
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

     basis[x][y][cnt++]={s,m,pm,fee};
   }
   cz[x][y]=cnt;
}

// First exterior points that can still stop a finer trace.
static inline bool forced(int p,int L,int R,int z,int l,int r){
  if(l<L||r>R||z>=(p-L+1)*(R-p+1))return false;
  if((l>=p&&r<=rmin)||(r<=p&&l>=lmin))return true;
  return (mn(l,p)-L+1)*(R-mx(r,p)+1)>z;
}
static void restricts(int n,int p,int L,int R,int z,int x,int y){
   int g=y-x;
   const bool pure=forced(p,L,R,z,x,y);
   for(int i=0;i<cz[x][y];i++){
      const Basis &a=basis[x][y][i];
      W s=a.s, pm=a.pm;
      Levy A={a.m,pure?0:a.fee},B=A;
      for(W t=s;t;t&=t-1){
         int h=low(t),w=g/h;
         for(W b=pm;b;b&=b-1){
            int q=low(b),u=h*q;
            if(u>g||!(s&bit(u)))continue;
            int d=w/q;
            int l=x-w,r=y+w;
            while(l>=0&&forced(p,L,R,z,l,x+d))l-=w;
            while(r<n&&forced(p,L,R,z,y-d,r))r+=w;
            if(l>=0)A.m|=bit(l),A.bonus+=2;
            if(r<n)A.m|=bit(r),A.bonus+=2;
            for(int j=0;j<2;j++,l-=w,r+=w){
               if(l>=0)B.m|=bit(l),B.bonus++;
               if(r<n)B.m|=bit(r),B.bonus++;
            }
         }
      }
      charge[x][y][i]=A;
      more[x][y][i]=B;
   }
}
static void init(int n){
 if(lastN==n)return;
 for(int i=1;i<n;i++)for(int j=1;(j-1)*i<n;j++)ray[i][j]=ray[i][j-1]|bit((j-1)*i);
 int wt[64];for(int i=1;i<n;i++)wt[i]=width(i);
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
   spec(n,x,y);int *v=price[x][y];v[0]=0;
   for(int t=0;t<n;t++)v[t+1]=v[t]+wt[gc(y-x,t-x)];
 }
 lastN=n;
}
static int ordinary(int n,int p,int L,int R,int z,int x,int y){
 int l=mn(p,x)-L+1,r=R-mx(p,y)+1;
 if(l<=0||r<=0||l*r<=z)return 2*n;
 int *v=price[x][y];int q=0;
 for(int i=0;i<l&&i*r<=z;i++){
    int j=mn(r-1,(z-i*r)/(l-i));
    if(x>=p&&y<=rmin)j=mn(j,R-rmin);
    q=mx(q,v[L+i]+v[n]-v[R+1-j]);
    if(y<=p&&x>=lmin&&i==lmin-L)break;
 }
 return q;
}


static W allowed[24],permit[2][64][64][64];
static int hullmark(int x,int y,int n,int k,W marks,int tax){
   for(int i=0;i<cz[x][y];i++){auto a=charge[x][y][i];tax=mx(tax,a.bonus-pop(a.m));}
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
           if(!(basis[x][y][u].s&bit(g/d)))continue;
           Levy v=charge[x][y][u];
           int q=v.bonus-pop(v.m|t)+pop((marks&~b)&allowed[u]&~v.m);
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
           if(!(basis[x][y][u].s&bit(g/d)))continue;
           Levy v=charge[x][y][u];
           int q=v.bonus-pop(v.m|t)+pop((marks&~b)&allowed[u]&~v.m);
           best=mx(best,q);
        }
      }
   }
   return best;
}
struct Mark{
 int first,second,cap,avoid,special;
 int fee(int i)const{return mn(cap,mn(first-i,(second-i)/2));}
};

struct Track {
  W labels,blocked,mand[64],reach[64];
  int base;
  int count,cost[24];
  W valid[24],core[24];
  inline int fee(W avoid,W possible)const{
      W drop=avoid;
      while(drop){possible&=~mand[low(drop)];drop&=drop-1;}
      possible&=~avoid;
      int v=0;
      for(int i=0;i<count;i++)if(!(core[i]&avoid)){
         v=mx(v,cost[i]+pop(valid[i]&possible));
      }
      return mx(0,(v-pop(avoid&~blocked))/2);
  }
};
static Track tr[64][64];
static bool highlen; static W marksby[60][60][60];
static void marked(int n,int p,int L,int R,int z,int e,int S,int H,int *tax,Mark ar[64][64],Mark au[64][64]){
 W masks[2][64][64]={};
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
   tr[i][j].labels=0;
   for(int h=1;h<=j-i;h++)if((j-i)%h==0)permit[0][i][j][h]=permit[1][i][j][h]=0;
 }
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
      marksby[a][b][d]=marks;
      if(!marks)continue;
      const bool big=b-a>=(H-2)*d;
      for(int x=a;x<b;x+=d)for(int y=x+d;y<=b;y+=d){
          if(big||!highlen){
              auto &r=tr[x][y];
              for(W t=marks;t;t&=t-1){
                  int v=low(t);
                  if(r.labels&bit(v)){r.mand[v]&=m;r.reach[v]|=m;}
                  else r.mand[v]=r.reach[v]=m;
              }
              r.labels|=marks;
          }
          permit[0][x][y][(y-x)/d]|=marks;
          if(big)permit[1][x][y][(y-x)/d]|=marks;
          masks[0][x][y]|=marks;
          if(big)masks[1][x][y]|=marks;
      }
   }
 }
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
   restricts(n,p,L,R,z,x,y);
   int cap=ordinary(n,p,L,R,z,x,y);
   int g=y-x;
   W obs=0;
   if(!(g&1))obs|=bit(x+g/2);
   if(x>=g)obs|=bit(x-g);
   if(y+g<n)obs|=bit(y+g);
   if(x>=L&&y<=R&&z<(p-L+1)*(R-p+1)){
      int l=mn(p,x)-L+1,r=R-mx(p,y)+1;
      if(l*r>z||(x>=p&&y<=rmin)||(y<=p&&x>=lmin)){
         int a=mn(x,p),b=mx(y,p);
         if(y<=p||l*r>z)a=mn(a,L+z/r);
         if(x>=p||l*r>z)b=mx(b,R-z/l);
         if(y<=p&&x>=lmin)a=mn(a,lmin);
         if(x>=p&&y<=rmin)b=mx(b,rmin);
         obs|=(less(b+1)^less(a))&~(bit(x)|bit(y));
      }
   }
   auto &b=tr[x][y];
   b.labels&=~obs;b.blocked=obs;
   W todo[64]={},hit[64]={};
   for(W g=b.labels;g;g&=g-1){
       int v=low(g);
       for(W q=b.mand[v];q;q&=q-1)todo[low(q)]|=bit(v);
       for(W q=b.reach[v];q;q&=q-1)hit[low(q)]|=bit(v);
   }
   for(int i=0;i<n;i++){b.mand[i]=todo[i];b.reach[i]=hit[i];}
   b.base=0;b.count=cz[x][y];
   for(int j=0;j<cz[x][y];j++){
      auto v=charge[x][y][j];
      b.base=mx(b.base,n-2+v.bonus-pop(v.m|obs));
   }
   for(int side=0;side<=1;side++){
      auto out=side?au:ar;
      int k=side?H:S;
      for(int j=0;j<b.count;j++){
         auto v=charge[x][y][j];
         W q=basis[x][y][j].s,u=0;
         for(;q;q&=q-1)u|=permit[side][x][y][low(q)];
         allowed[j]=u;
         if(side==int(highlen)){
             b.valid[j]=u&~(v.m|obs);
             b.core[j]=basis[x][y][j].m;
             b.cost[j]=n-2+v.bonus-pop(v.m|obs);
         }
      }
      int d=(x>=g&&y+g<n&&(((k==4||k==5)&&(g==6||g==12||g==18))||(k==6&&g==12)));
      out[x][y]=out[y][x]=Mark{n-k+1+d,n-2+hullmark(x,y,n,k,masks[side][x][y],tax[x*n+y]),mn(cap,(n-2+mandatory(x,y,n,k,masks[side][x][y],obs))/2)};
   }
 }
}
}
