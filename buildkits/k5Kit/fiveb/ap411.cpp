#include "grid411.hpp"
namespace exception {
constexpr int Max=2200000;
W seen[4194304],all[Max],cand[Max],cells[52][52][52];
int v[Max],k[Max],nxt[Max],leader[Max],fringe[Max],selected;
int sorted[Max];
int rebate=0;
int pop(W x){return __builtin_popcountll(x);}
int miss(W u){
   int r=0;
   for(W a=u;a;a&=a-1)for(W b=a&(a-1);b;b&=b-1)
   for(W c=b&(b-1);c;c&=c-1)if(cells[low(a)][low(b)][low(c)]&~u)r++;
   return r;
}
void add(W m,int f,int size){
   if(size>5&&ap(m))return;
   W pos=(m*0x9e3779b97f4a7c15ULL)>>42;
   while(seen[pos]&&seen[pos]!=m)pos=(pos+1)&4194303;
   if(seen[pos]){
      if(f==1&&size>5)__builtin_trap();
      return;
   }
   if(selected>=Max)__builtin_trap();
   seen[pos]=m;
   int t=miss(m);
   if(size==9&&t<16)__builtin_trap();
   v[selected]=t;k[selected]=size;fringe[selected]=f;all[selected++]=m;
}
int done=0;
void init(int n){
  if(done==n)return;
  for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)for(int z=y+1;z<n;z++){
     int g=gcd(y-x,z-x);
     W q=0;for(int i=x;i<=z;i+=g)q|=bit(i);
     cells[x][y][z]=q;
  }
  __builtin_memset(seen,0,sizeof(seen));
  selected=0;
  for(int f=1;f<=2;f++)for(int len=6;len<=9;len++){
     int r=len-f;
     for(int d=1;(r-1)*d<n;d++)for(int a=0;a+(r-1)*d<n;a++){
        W m=0;for(int j=0;j<r;j++)m|=bit(a+j*d);
        W off=(bit(n)-1)^m;
        for(W u=off;u;u&=u-1){
           W h=m|bit(low(u));
           if(f==1)add(h,f,len);
           else for(W t=u&(u-1);t;t&=t-1)add(h|bit(low(t)),f,len);
        }
     }
  }
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)for(int e=d+1;e<n;e++){
      W u=bit(a)|bit(b)|bit(c)|bit(d)|bit(e);
      int mv=miss(u);if(mv>=9)continue;
      if(selected>=Max)__builtin_trap();
      v[selected]=mv;k[selected]=5;fringe[selected]=0;all[selected++]=u;
  }
  for(int a=0;a<n;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++)for(int d=c+1;d<n;d++)for(int e=d+1;e<n;e++)for(int f=e+1;f<n;f++){
      W u=bit(a)|bit(b)|bit(c)|bit(d)|bit(e)|bit(f);
      if(ap(u)||miss(u)>=16)continue;
      add(u,3,6);
  }
  done=n;
}
int solve(int p,int q,int L,int*out){
   int s[50]={},m=0,total=0,w=0;
   int qpos[50]={};
   for(int i=0;i<selected;i++){
      int t=(k[i]==5?rebate:q)-v[i]-fringe[i]*L;
      if(t<=0||low(all[i])>p||high(all[i])<p)continue;
      s[t]++;total+=t;
      if(k[i]>=6){if(fringe[i]<=2)out[5+(fringe[i]-1)*4+k[i]-6]++;else out[27]++;}else out[26]++;
   }
   for(int j=q;j>=1;j--){qpos[j]=m;m+=s[j];}
   for(int i=0;i<selected;i++){
      int t=(k[i]==5?rebate:q)-v[i]-fringe[i]*L;
      if(t<=0||low(all[i])>p||high(all[i])<p)continue;
      cand[qpos[t]++]=all[i];
   }
   int groups=0,bill=0,t=q,c=0;
   for(int i=0;i<m;i++){
      while(i>=c+s[t]){c+=s[t];t--;}
      sorted[i]=t;
      int j=0;
      for(;j<groups;j++){
         int u=leader[j];while(u>=0&&!ap(cand[u]&cand[i]))u=nxt[u];
         if(u<0)break;
      }
      if(j==groups){leader[j]=-1;groups++;bill+=t;}
      nxt[i]=leader[j];leader[j]=i;
   }
   out[1]=groups;out[2]=m;out[3]=total;
   return bill;
}
}
extern "C" int test411(int n,int p,int q,int l,int rounds,int vote,int level,int cut,int*out){
 if(n<24||n>49||q>30||p<0||p>=n)return -1;
 initialize(n,6,q,0,0,p,6);int m[10]={};
 budget0=out[0]=solve(rounds,m)/(scale*3);
 exception::rebate=cut;exception::init(n);
 int mode=l;l=0;out[4]=exception::solve(p,q,l,out);grove::press=mode;
 int len=out[2];
 if(len>MaxC)return -2;
 for(int d=1;d<=highstep;d++)for(int x=0;x<n;x++){
    W h=0;for(int y=x;y<n;y+=d)interval[d][x][y]=h|=bit(y);
 }
 for(int i=0;i<len;i++){
    ball[i]=exception::cand[i];weight0[i]=exception::sorted[i];
    int t=0;
    for(int d=1;d<=highstep;d++)t+=grove::lim[i][d]=bestgrid(d,ball[i]);
    times[i]=t/(3*scale);
 }
 out[13]=grove::seek(len,vote,level,out+14);
 return 1;
}
