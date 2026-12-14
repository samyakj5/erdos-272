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
static void init(int n){
 if(lastN==n)return;
 int wt[64];for(int i=1;i<n;i++)wt[i]=width(i);
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
   int *v=price[x][y];v[0]=0;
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
 int first,second,cap;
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
   for(int side=0;side<=1;side++){
      auto out=side?au:ar;
      int k=side?H:S;
      int d=(x>=g&&y+g<n&&(((k==4||k==5)&&(g==6||g==12||g==18))||(k==6&&g==12)));
      out[x][y]=out[y][x]=Mark{n-k+1+d,n-2+tax[x*n+y]+pop(masks[side][x][y]),cap};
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
extern "C" int tally(int n,int p,int L,int R,int z,int e,int h,int b,int bonus,int* tax,int* debug){
 if(n<21||n>60||L>p||R<p||L<0||R>=n||h<5||h>12||b<1||b>3)return -1;
 init(n);
 Mark lower[64][64],upper[64][64];
 marked(n,p,L,R,z,e,b==1?4:5,h,tax,lower,upper);
 int first=0,u1=0,u2=0,u3=0,u32=0;
 for(int x=0;x<n;x++){
    first=mx(first,hits(lower[x],n,h,0,x));
    int y=hits(upper[x],n,3,1,x);
    if(y>u1){u2=u1;u1=y;}else u2=mx(u2,y);
    u3=mx(u3,hits(upper[x],n,1,2,x));
    u32=mx(u32,hits(upper[x],n,3,2,x));
 }
 int v=0,k22=0;
 if(b==1){
   k22=box(upper,n,2,2,2);
   // one pair, or two triples, or a unique triple, or a pair of 4s
   v=mx(mx(u1+u3,u1+mn(u2,u32)-bonus+1),u1+k22-bonus);
 }else if(b==2)v=box(upper,n,3,3,1);
 else v=u1+mn(u2,u32)+box(upper,n,1,1,3);
 debug[0]=first;debug[1]=u1;debug[2]=u2;debug[3]=u3;debug[4]=u32;debug[5]=k22;debug[6]=v;
 return first+v;
}

