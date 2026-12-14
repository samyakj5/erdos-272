// Largest total E+T for each first chosen exceptional row.
#include "orchid_shrink.cpp"
namespace tree {
static constexpr int blocks=(MaxC+63)/64;
static W adj[MaxC][blocks],mask[blocks],pending[blocks],color[blocks];
static int greed(int len,int nw,int x,int stop){
 int answer=weight0[x];
 for(int b=0;b<nw;b++)pending[b]=mask[b]&adj[x][b];
 for(int b=0;b<nw;b++)while(pending[b]){
    int prior=b;
    int k=64*b+low(pending[b]);
    answer+=weight0[k];
    if(answer>stop)return answer;
    for(int d=b;d<nw;d++){
       color[d]=pending[d]&~adj[k][d];
    }
    color[b]&=~bit(k%64);pending[b]&=~bit(k%64);
    for(int j=b;j<nw;j++)while(color[j]){
       int u=64*j+low(color[j]);
       color[j]&=color[j]-1;pending[j]&=~bit(u%64);
       for(int d=j;d<nw;d++)color[d]&=~adj[u][d];
    }
 }
 return answer;
}
static int joint(int len,int target,int* details){
 int nw=(len+63)/64;
 for(int j=0;j<nw;j++)mask[j]=0;
 for(int x=0;x<len;x++){
   order[x]=x;
   for(int b=0;b<nw;b++){
      W a=0;
      int top=mn(len,64*b+64);
      for(int y=64*b;y<top;y++)if(x!=y&&ap(ball[x]&ball[y]))a|=bit(y%64);
      adj[x][b]=a;
   }
 }
 for(int k=1;k<len;k++){
   int x=order[k],j=k;
   while(j&&times[order[j-1]]<times[x])order[j]=order[j-1],j--;
   order[j]=x;
 }
 int best=budget0,tail=0;
 for(int j=0;j<len;j++){
    int x=order[j];
    int v=greed(len,nw,x,target?target-times[x]:999999999);
    if(times[x]+v>best){
      best=v+times[x];details[0]=j;details[1]=x;details[2]=v;details[3]=times[x];
      if(target&&best>target)return best;
    }
    mask[x/64]|=bit(x%64);
 }
 return best;
}
}
extern "C" int roof(int n,int h,int q,int c,int p,int rounds,int len,const W*x,const int*fees,int target,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||rounds<=0)return -1;
 int grid=layout(n,h,q,c,p,rounds);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];times[j]=after(x[j]);
 }
 int w=tree::joint(len,target,out+1);
 return w;
}
