#include "orchid.cpp"
namespace iris {
static const int MAXR=300000;
struct Entry {W mask;unsigned char r[40],v,left,right;};
static Entry row[MAXR];static int nr,nkeep;
static int link[MAXR],order2[MAXR];
static int ucount(W b){return __builtin_popcountll(b);}
static void put(W x){
 if(nr>=MAXR)__builtin_trap();
 Entry &y=row[nr];y.mask=x;y.left=low(x);y.right=high(x);
 for(W a=x;a;a&=a-1)y.r[low(a)]=0;
 y.v=0;
 for(W a=x;a;a&=a-1)for(W b=a&(a-1);b;b&=b-1)for(W d=b&(b-1);d;d&=d-1){
   int i=low(a),j=low(b),k=low(d),g=gcd(j-i,k-i);
   for(int l=i+g;l<k;l+=g)if(!(x&bit(l))){
      y.r[i]++;y.r[j]++;y.r[k]++;y.v++;break;
   }
 }
 if(y.v&&y.v<14&&(ucount(x)>5||y.v<=8))nr++;
}
static int collect(W hubs,W X,W Y,int t,int p){
 int first[43],last[43];for(int i=0;i<=42;i++)first[i]=-1;
 int count=0;
 for(int j=0;j<nr;j++){
    const Entry&r=row[j];
    if(r.left>p||r.right<p)continue;
    W a=r.mask&hubs;
    if((!a&&ucount(r.mask)==5)||(X&&!ap(X&r.mask))||(Y&&!ap(Y&r.mask)))continue;
    int v=42-3*r.v;
    for(;a;a&=a-1)v-=t*r.r[low(a)];
    if(v<=0)continue;
    if(++count>MaxC)return -1;
    if(first[v]<0)first[v]=j;
    else link[last[v]]=j;
    last[v]=j;link[j]=-1;
 }
 int k=0;
 for(int v=42;v>0;v--)for(int j=first[v];j>=0;j=link[j]){
    ball[k]=row[j].mask;weight0[k]=v;times[k]=0;k++;
 }
 return k;
}
static int net(int n){return n*(n-1)*(n-2)/6-(n-1)*(n-1)/4;}
static int required(int n,W hubs,int t){
 int u=42*(n*(n-1)/2+(n+3)/4+1)-3*net(n);
 for(W i=hubs;i;i&=i-1){
    int x=low(i),y=n-1-x;
    u-=t*((n-1)*(n-2)/2-x/2-y/2-mn(x,y));
 }
 return u;
}
static int onepair(W X,W Y,W pair,int m){
 W all=bit(N)-1;
 int s=0,top[64]={};
 W D=0;
 for(W j=all&~pair;j;j&=j-1)if(ap(pair|bit(low(j))))D|=bit(low(j));
 auto add=[&](W Z){
   if(ucount(Z)<m||high(Z)<P||low(Z)>P)return;
   if((X&&X!=Z&&!ap(X&Z))||(Y&&Y!=Z&&!ap(Y&Z)))return;
   int f=shortfee(Z);
   if(f<=0)return;
   W marks=Z&~(D|pair);
   if(Z==X||Z==Y||!marks){s+=2*f;return;}
   if(marks&(X|Y))return;
   int cost=ucount(marks)==2?f:2*f;
   for(;marks;marks&=marks-1)top[low(marks)]=mx(top[low(marks)],cost);
 };
 add(pair);
 for(W j=all&~pair;j;j&=j-1){
   W z=pair|bit(low(j));add(z);
   for(W k=j&(j-1);k;k&=k-1)add(z|bit(low(k)));
 }
 for(int j=0;j<N;j++)s+=top[j];
 return s/2;
}
static int shorts(W X,W Y,W pair,int m){
 if(pair)return onepair(X,Y,pair,m);
 W main=Y?(X&Y):X;
 int t=0;
 for(W j=main;j;j&=j-1)for(W k=j&(j-1);k;k&=k-1)t=mx(t,onepair(X,Y,bit(low(j))|bit(low(k)),m));
 return t;
}
}
extern "C" int input(int n,int len,const W*x){
 using namespace iris;
 if(n<22||n>36||len>MAXR)return -1;
 nr=0;
 for(int j=0;j<len;j++){
    if(!x[j]||high(x[j])>=n||ucount(x[j])<5)return -1;
    put(x[j]);
 }
 nkeep=n;
 return nr;
}
extern "C" int irischeck(int n,int p,W hubs,int t,W X,W Y,W pair,int m,int level,int*out){
 using namespace iris;
 if(n!=nkeep||t<3||t>6||p<0||p>=n||!hubs||high(hubs)>=n||m<2||m>5||Y)return -1;
 int b=required(n,hubs,t);out[0]=b;
 P=p;N=n;Q=42;A=3;
 for(int i=0;i<n;i++)AW[i]=(hubs&bit(i))?t:0;
 int s=shorts(X,Y,pair,m);out[1]=s;
 int target=b-s-1;
 if(target<0)return 0;
 int len=collect(hubs,X,Y,t,p);out[2]=len;
 if(len<0)return 0;
 int v=withroots(n,5,14,p,hubs,t,8,X);
 out[3]=v;
 if(v>target)return 0;
 int e=bound(len,0,0,-1);out[4]=e;
 if(v+e<=target)return 1;
 if(level<0)return 0;
 for(int j=0;j<len;j++){
   int w=0;
   for(int g=1;g<=highstep;g++)w+=grove::lim[j][g]=bestgrid(g,ball[j]);
   times[j]=w/scale;
 }
 int a=grove::seek(len,target,level,out+6);out[5]=a;
 return a<=target?2+level:0;
}
