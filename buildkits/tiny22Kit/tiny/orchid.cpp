#include "orchid_thicket.cpp"
static int withroots(int n,int h,int q,int p,W hubs,int t,int rounds,W actual){
 for(int i=0;i<n;i++)AW[i]=(hubs&bit(i))?t:0;
 A=3;initialize(n,h,3*q,0,0,p,5);
 for(int g=1;g<=highstep;g++)for(int x=0;x<n;x++){
    W m=0;
    for(int y=x;y<n;y+=g){
      interval[g][x][y]=m|=bit(y);
      forced[g][x][y]=((y-x)/g==4&&!(hubs&m))||(actual&&!ap(m&actual));
    }
 }
 int best=999999999;
 for(int i=0;i<rounds;i++){
    int met[3]={};
    int v=solve(1,met);
    if(v<best){
      best=v;
      __builtin_memcpy(bestprice,priced,sizeof(priced));
    }
 }
 budget0=after(0);
 if(budget0!=best/scale)__builtin_trap();
 return budget0;
}
extern "C" int pin(int n,int q,int p,W hubs,int t,W actual,int len,const W*x,const int*fees,int target,int level,int*out){
 if(n<22||n>54||len>MaxC||len<0||p<0||p>=n||t<0||t>60)return -1;
 int grid=withroots(n,5,q,p,hubs,t,16,actual);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
   int s=0;
   for(int d=1;d<=highstep;d++)s+=grove::lim[j][d]=bestgrid(d,x[j]);
   times[j]=s/scale;
 }
 return grove::seek(len,target,level,out+1);
}
