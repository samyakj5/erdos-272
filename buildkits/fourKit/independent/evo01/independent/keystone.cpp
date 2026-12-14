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
extern "C" int keys(int n,int c,int p,int l,int r,int z,int e,int h,int lower,int* out){
 if(n>62||p<l||p>r||l<0||r>=n||c<0||c>=n||lower<3)return -1;
 W flags[64]={},regular[64]={};int single[64]={};
 // P is an AP containing c, and an unspanned private point is added.
 for(int d=1;2*d<n;d++){
    for(int f=c;f>=0;f-=d){
       W mask=0;
       for(int g=f;g<n;g+=d){
          mask|=bit(g);
          if(g<c||g-f<2*d||g-f<(lower-2)*d)continue;
          W rem=less(n)&~mask;
          while(rem){
             int t=low(rem);rem&=rem-1;
             if(t==f-d||t==g+d)continue;
             W b=mask|bit(t);
             if(!viable(b,p,l,r,z,e))continue;
             W pts=mask^bit(c);
             while(pts){
                int x=low(pts);pts&=pts-1;
                if(flags[x]&bit(t))continue;
                int step=gc(x-c,t-c),q=mn(c,mn(x,t)),m=mx(c,mx(x,t));
                for(;q<=m;q+=step)if(!(b&bit(q)))break;
                if(q<=m)flags[x]|=bit(t);
             }
          }
       }
    }
 }
 for(int x=0;x<n;x++){out[x]=__builtin_popcountll(flags[x]);}
 return 0;
}

