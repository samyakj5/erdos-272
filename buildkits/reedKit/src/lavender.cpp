#include "thicket.cpp"
static int initial(int n,int h,int q,int c,int p,int t,int rounds){
 for(int i=0;i<n;i++)AW[i]=i==c?t:0;
 A=3;initialize(n,h,3*q,0,c,p,5);
 for(int g=1;g<=highstep;g++)for(int x=0;x<n;x++){
    W m=0;
    for(int y=x;y<n;y+=g)interval[g][x][y]=m|=bit(y);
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
extern "C" int pricedreg(int n,int h,int q,int c,int p,int t,int len,const W*x,const int*fees,int target,int level,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||t<0||t>60)return -1;
 int grid=initial(n,h,q,c,p,t,20);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
   int s=0;
   for(int d=1;d<=highstep;d++)s+=grove::lim[j][d]=bestgrid(d,x[j]);
   times[j]=s/scale;
 }
 return grove::seek(len,target,level,out+1);
}
