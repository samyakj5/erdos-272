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
 if(i*j>z+e||color422::demand[i][j])return false;
 W t=b&(less(R+1)^less(L));
 if(!t)return true;
 if(ap(t))return true;
 // Each consecutive crooked triple forces a rectangle of uncovered cells.
 // Walk from left to right, adding exactly the new area at each change.
 int a=low(t);t&=t-1;int d=low(t);t&=t-1;
 int prev=L-1,area=0;
 while(t){
   int f=low(t);t&=t-1;
   if(d-a!=f-d){
     if(a>=p||f<=p)return false;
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
static int cz[64][64],scaled[64][64][64];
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
  if(l<L||r>R)return false;
  if(l>=p||r<=p)return true;
  return (l-L+1)*(R-r+1)>z;
}
static void restricts(int n,int p,int L,int R,int z,int x,int y){
   int g=y-x;
   const bool pure=forced(p,L,R,z,x,y);
   for(int i=0;i<cz[x][y];i++){
      const Basis &a=basis[x][y][i];
      W s=a.s, pm=a.pm;
      Levy A={a.m,pure?0:a.fee},B=A;int scale=3*A.bonus;
      for(W t=s;t;t&=t-1){
         int h=low(t),w=g/h;
         for(W b=pm;b;b&=b-1){
            int q=low(b),u=h*q;
            if(u>g||!(s&bit(u)))continue;
            int d=w/q;
            int l=x-w,r=y+w;
            while(l>=0&&forced(p,L,R,z,l,x+d))l-=w;
            while(r<n&&forced(p,L,R,z,y-d,r))r+=w;
            if(l>=0)A.m|=bit(l),A.bonus+=2,scale+=l>=w?6:4;
            if(r<n)A.m|=bit(r),A.bonus+=2,scale+=r+w<n?6:4;
            for(int j=0;j<2;j++,l-=w,r+=w){
               if(l>=0)B.m|=bit(l),B.bonus++;
               if(r<n)B.m|=bit(r),B.bonus++;
            }
         }
      }
      charge[x][y][i]=A;scaled[x][y][i]=scale;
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
    int j=x<p?mn(r-1,(z-i*r)/(l-i)):0;
    q=mx(q,v[L+i]+v[n]-v[R+1-j]);
    if(y<=p)break;
 }
 return q;
}

struct Price{
 int base,clip,top;
 int fee(int i)const{return mn(top,mn(base-i,mx(clip-i,0)));}
};
static inline int premium(int x,int y,W t,W required=0){
  int best=-100;
  for(int u=0;u<cz[x][y];u++){
     if(required&~basis[x][y][u].m)continue;
     Levy p=more[x][y][u];
     best=mx(best,p.bonus-pop(p.m|t));
  }
  return best;
}
static int gate[65][65];
static void intervals(int n,int A,int T,int z,int e){
  for(int a=0;a<=A;a++)for(int b=0;b<=T;b++)gate[a][b]=n;
  int num[65][65]={},cov[65][65]={};
  for(int w=1;w<n;w++){
    for(int i=1;i<=A;i++)for(int j=1;j<=T;j++){
      int u=mx(w-i+1,0);
      num[i][j]=num[i-1][j]+mn(j,u);
      int v=mx(0,T-z/(A-i+1));
      cov[i][j]=cov[i-1][j]+mn(mn(j,u),v);
      if(num[i][j]>e+z||cov[i][j]>e)gate[i][j]=mn(gate[i][j],w);
    }
  }
}
// Every mandatory inner interval avoiding the two anchors has a spanned hit
// or else all rows charged hit it using distinct private labels.

// A payment of weight 2 from three private labels, except for long AP cores.
static int inner(int x,int y,int n,int K,int a,int b,W obs){
  int g=y-x;
  int J=0;
  for(int d=1;d<=g;d++)if(g%d==0){
     int len=mx(K-2,1+g/d);
     int lo=mx(0,len-1-(n-1-x)/d),hi=mn(len-1-g/d,x/d);
     if(lo>hi)continue;
     W mask=(less(b+1)^less(a));
     if(pop((ray[d][len]<<(x-lo*d))&mask)<2||pop((ray[d][len]<<(x-hi*d))&mask)<2)return 1000;
     for(int s=1;s<d;s++)if(d%s==0)J++;
  }
  int best=0;
  W out=less(n)&~(less(b+1)^less(a))&~(bit(x)|bit(y));
  for(int j=0;j<cz[x][y];j++){
     Levy v=charge[x][y][j];W used=v.m|obs;
     int cost=3*v.bonus+2*(n-2-pop(used))+pop(out&~used)+2*J;
     best=mx(best,cost/3);
  }
  return best;
}

// For charges of three from two private labels, the cases |X-A_X|=1,2
// have all their private positions in the mask indexed by the ray of A_X.
static int shortmask(int n,int p,int L,int R,int z,int e,int x,int y,int K,W obs){
   W tail[64]={};
   const int g=y-x;
   W T=less(n)&~obs&~(bit(x)|bit(y));
   W center=less(R+1)^less(L);
   int maxw=0;
   for(int d=1;d<=g;d++)if(g%d==0){
      int h=g/d;
      W extra=0;
      int least=K-2;
      for(int a=x;a>=0;a-=d)for(int b=y;b<n;b+=d){
         int len=(b-a)/d+1;if(len<least)continue;
         W H=ray[d][len]<<a;
         W U=T&~H;
         if(a>=d)U&=~bit(a-d);
         if(b+d<n)U&=~bit(b+d);
         if(!U||(U&~extra)==0)continue;
         // An internal AP with four terms inside an actual ordinary member
         // cannot acquire even one private position there using two in all.
         for(int i=L,j=R+1;i<=p;i++){
            int r=R-z/(i-L+1);
            if(i==L)r=mx(r,p);
            if(r<p)continue;
            if(j<r||i==L){
                j=r;W q=less(r+1)^less(i);
                int c=pop(H&q);
                if(c>=4||(c>=3&&d%2)||(c>=2&&d%2&&d%3))U&=~q;
            }
         }
         for(int j=0;j<2;j++){
             W q=j?less(R+1)^less(p):less(p+1)^less(L);
             int c=pop(H&q);
             if(c>=4||(c>=3&&d%2)||(c>=2&&d%2&&d%3))U&=~q;
         }
         for(W q=U&~extra;q;q&=q-1){
            int u=low(q);W D=H|bit(u);
            if(len>=K-1&&viable(D,p,L,R,z,e)){extra|=bit(u);continue;}
            for(W t=U&~bit(u);t;t&=t-1)if(viable(D|bit(low(t)),p,L,R,z,e)){
               extra|=bit(u)|bit(low(t));break;
            }
         }
         if(extra==T)goto done;
      }
      done: tail[h]=extra;
   }
   int best=0;
   for(int i=0;i<cz[x][y];i++){
      W pp=0;
      for(W q=basis[x][y][i].s;q;q&=q-1)pp|=tail[low(q)];
      Levy A=charge[x][y][i];W U=T&~A.m;
      best=mx(best,(scaled[x][y][i]+2*pop(U&~more[x][y][i].m)+pop(U&pp))/3);
   }
   return best;
}
static void matrix(Price m[64][64],int n,int p,int L,int R,int z,int e,int K,int*t){
  int A=p-L+1,T=R-p+1;
  intervals(n,A,T,z,e);
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
    int g=y-x,r=R-mx(y,p)+1,l=mn(x,p)-L+1;
    restricts(n,p,L,R,z,x,y);
    int raw=n-K+2+t[g],base=raw,top=1000;
    int st=ordinary(n,p,L,R,z,x,y);
    // use the spent-label union and the separate ordinary antichain price
    W obs=0;
    if(!(g&1))obs|=bit(x+g/2);
    if(x>=g)obs|=bit(x-g);
    if(y+g<n)obs|=bit(y+g);
    if(l>0&&r>0&&(l*r>z||x>=p||y<=p)){
       int a=mn(p,x),b=mx(p,y);
       if(y<=p)a=L;else a=mn(a,L+z/r);
       if(x>=p)b=R;else b=mx(b,R-z/l);
       obs|=(less(b+1)^less(a))&~(bit(x)|bit(y));
    }
    top=mn(n-2+premium(x,y,obs),st);
    int last=T;
    for(int i=0;i<A;i++){
       int j=z/(i+1);
       if(j>=last)continue;
       last=j;
       top=mn(top,inner(x,y,n,K,L+i,R-j,obs));
    }
    if(top>n*2/3)top=mn(top,shortmask(n,p,L,R,z,e,x,y,K,obs));
    int ii=x>p?A:mn(A,p-(y<=p?y:x));
    int jj=y<p?T:mn(T,(x>=p?x:y)-p);
    if(gate[ii][jj]*2<mn(top,raw)){
      int cur=0;W bucket[130]={};
      for(int v=L;v<=R;v++)if(x!=v&&y!=v){
        int d=gc(g,v-x),a=mn(x,v),b=mx(y,v);
        W q=(ray[d][1+(b-a)/d]<<a)&~(bit(x)|bit(y));
        int f=n-2+premium(x,y,q,q&(less(y)^less(x+1)));
        if(f>=130)__builtin_trap(); if(f>=0)cur=mx(cur,f),bucket[f]|=bit(v);
      }
      W u=bit(x)|bit(y);
      for(int q=cur;q>=0;q--){
        int i=ii,j=jj;
        W a=u&less(p+1),b=u&~less(p);
        if(a)i=mn(i,p-high(a));if(b)j=mn(j,low(b)-p);
        int w=gate[i][j];
        if(w==n)break;
        top=mn(top,mx(w*2,q));
        if(q>=2*w+12)base=mn(base,q);
        u|=bucket[q];
      }
    }
    m[x][y]=m[y][x]={base,base,top};
  }
}
