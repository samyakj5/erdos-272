#include "orchid_cones.cpp"
namespace grove {
static int rank0[MaxC],arg[MaxC],tips[MaxC];
static W earlier[tree::blocks],app[tree::blocks],temp[tree::blocks],done[tree::blocks];
static inline int paid(int x,int y,int old){
 int each[16],t=0;
 for(int i=1;i<=highstep;i++){
    each[i]=mn(lim[x][i],lim[y][i]);t+=each[i];
 }
 for(int i=1;i<=highstep&&t/scale>old;i++)t+=joinedgrid(i,ball[x],ball[y])-each[i];
 return t/scale;
}
static int twice(int nw,int x,int best,int sub,int*out){
 using namespace tree;
 int m=0,t=times[x];
 for(int j=0;j<nw;j++){
    earlier[j]=0;
    for(W r=feasible[j];r;r&=r-1){
       int y=j*64+low(r);
       int v=0;
       for(int g=1;g<=highstep;g++)v+=mn(lim[x][g],lim[y][g]);
       rank0[y]=v/scale;
       int k=m++;
       while(k&&rank0[arg[k-1]]<rank0[y])arg[k]=arg[k-1],k--;
       arg[k]=y;
    }
 }
 for(int i=0;i<m;i++){
    int y=arg[i];
    for(int j=0;j<nw;j++)app[j]=earlier[j]&adj[y][j];
    earlier[y/64]|=bit(y%64);
    int mass=weight0[x]+price(nw,y,app),r=rank0[y];
    if(mass+r<=best)continue;
    r=paid(x,y,best-mass);
    if(mass+r<=best)continue;
    if(sub==1)best=mx(best,mass+r);
    else{
       best=mx(best,r+weight0[x]+weight0[y]);
       int floor=best-r-weight0[x]-weight0[y],peak=0;
       for(int j=0;j<nw;j++)done[j]=0;
       for(int k=0;k<i;k++){
          int z=arg[k];
          if(!(app[z/64]&bit(z%64)))continue;
          for(int j=0;j<nw;j++)temp[j]=done[j]&adj[z][j];
          done[z/64]|=bit(z%64);
          int w=price(nw,z,temp);
          if(w<=floor)continue;
          int target=best-weight0[x]-weight0[y]-w;
          int supply=mn(r,mn(paid(x,z,target),paid(y,z,target)));
          if(supply>target)best=supply+w+weight0[x]+weight0[y];
          if(best>=mass+r)break;
       }
    }
 }
 return best;
}
static int seek(int len,int target,int level,int*out){
 using namespace tree;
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
 int best=mx(budget0,target);
 for(int j=0;j<len;j++){
    int x=order[j],t=times[x];
    for(int b=0;b<nw;b++)feasible[b]=mask[b]&adj[x][b];
    mask[x/64]|=bit(x%64);
    int e=price(nw,x,feasible);
    if(t+e<=best)continue;
    out[0]++;
    for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
       int y=64*b+low(a);
       int value=0;
       for(int i=1;i<=highstep;i++)value+=mn(lim[x][i],lim[y][i]);
       tmp[y]=value/scale;
    }
    for(;;){
       int removed=0;
       for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
         int y=64*b+low(a);
         if(tmp[y]+e<=best){feasible[b]^=bit(y%64);removed++;}
       }
       if(!removed)break;
       int w=price(nw,x,feasible);
       if(w>=e)break;e=w;
       if(t+e<=best)break;
    }
    if(t+e<=best)continue;
    int old=best;
    if(level){
       out[6]++;
       int sub=mx(best,t+weight0[x]);
       best=mn(t+e,twice(nw,x,sub,level,out));
    }else best=t+e;
    if(best>old){out[1]=j;out[2]=x;out[3]=e;out[4]=t;out[5]++;}
 }
 return best;
}
}
extern "C" int obtain(int n,int h,int q,int c,int p,int rounds,int len,const W*x,const int*fees,int target,int level,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||rounds<=0)return -1;
 int grid=layout(n,h,q,c,p,rounds);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
   int t=0;
   for(int d=1;d<=highstep;d++)t+=grove::lim[j][d]=bestgrid(d,x[j]);
   times[j]=t/scale;
 }
 return grove::seek(len,target,level,out+1);
}
