static void keep(int*b,int w,int x){
  if(x<=b[w-1])return;
  int i=w-1;
  while(i>0&&b[i-1]<x)b[i]=b[i-1],--i;
  b[i]=x;
}
static inline int mk(int x){return bool(bit(x)&middle)+2*(x<=p)+4*(x>=p);}
static int cross[4][8];
static constexpr int cover[7]={0,0,0,2,3,6,8};
static void weighted(){
   for(int e=1;e<=4;e++){
      int best[6]={};
      for(int x=0;x<n;x++){
         int maxhit[8]={};
         for(int w=1;w<=4;w++){
           int low[4]={},mix[4]={},lowhit[3]={},mixhit[3]={};
           for(int y=0;y<n;y++)if(x!=y){
              int price=adjust[x][y].fee(e);
              int f=mn(price,n-e-3-w+gamma4(x,y));
              keep(low,w,f);keep(mix,w,2*f+price);
              for(int t=0;t<3;t++)if((1<<t)&mk(y)){
                 lowhit[t]=mx(lowhit[t],f);
                 mixhit[t]=mx(mixhit[t],2*f+price);
              }
           }
           int a=cover[w],b=0;
           for(int t=0;t<w-1;t++)a+=low[t],b+=mix[t];
           for(int z=0;z<8;z++){
              int first=low[w-1],second=mix[w-1];
              for(int t=0;t<3;t++)if(z&(1<<t))first=mn(first,lowhit[t]),second=mn(second,mixhit[t]);
              maxhit[z]=mx(maxhit[z],mn(first+a,(second+b)/3));
              if(e<3&&w>=3)stars[x][e][5-w][z]=mn(stars[x][e][5-w][z],maxhit[z]);
           }
           best[w]=mx(best[w],maxhit[0]);
         }
      }
      for(int w=1;w<=4;w++)bounds[e][w]=mn(bounds[e][w],best[w]);
   }
}
static void crossing(int r,int mode){
    const int d=5-r;int fees[64][64]={};
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
       Price pr=adjust[x][y];
       if(mode==0){
          for(int i=0;i<d;i++)for(int j=0;j<d;j++)fees[x][y]+=pr.fee(r+i+j);
       }else{
          int high=pr.fee(r);
          int low=mn(high,n-r-2*d-2+gamma4(x,y));
          fees[x][y]=high+(mode+1)*low;
       }
    }
    int pair[8]={};
    for(int x=0;x<n;x++)for(int y=0;y<x;y++){
       int row[4]={},hit[8]={};int total=0;
       for(int u=0;u<n;u++)if(u!=x&&u!=y){
         int w=fees[x][u]+fees[y][u];
         keep(row,d,w);int v=mk(u);hit[v]=mx(hit[v],w);
       }
       for(int j=0;j<d;j++)total+=row[j];
       int b[3]={};
       for(int i=0;i<3;i++)for(int j=0;j<8;j++)if(j&(1<<i))b[i]=mx(b[i],hit[j]);
       for(int mask=0;mask<8;mask++){
          int cap=row[d-1];
          for(int i=0;i<3;i++)if(mask&(1<<i))cap=mn(cap,b[i]);
          pair[mask]=mx(pair[mask],total-row[d-1]+cap);
       }
    }
    for(int i=0;i<8;i++){
       int v=pair[i];
       if(!mode)cross[r][i]=v/(2*d);
       else if(mode==1)cross[r][i]=mn(cross[r][i],d*v/6);
       else cross[r][i]=mn(cross[r][i],d*(v+4*cover[d])/8);
    }
}
static int finer[64];
static int partial(int h){
   for(int i=0;i<n;i++)finer[i]=0;
   int v=0;
   for(int r=2;r<=3;r++){
     for(int mode=0;mode<3;mode++)crossing(r,mode);
     for(int start=0;start<n;start++)for(int g=1;start+(r-1)*g<n;g++){
        int ind[3]={start,start+g,start+2*g};
        for(int x=0;x<r;x++)for(int y=0;y<r;y++)if(x!=y){
           int c=ind[x],u=ind[y],t=r==2?-1:ind[3-x-y];
           int M=mk(c),m=M|mk(u),all=m|(t<0?0:mk(t));
           int a=stars[u][1][1][7^M];
           if(r==3){
              a+=stars[t][2][1][7^M];
              a=mx(a,stars[u][1][1][7^M]+stars[t][2][2][7^m]);
           }
           finer[c]=mx(finer[c],a+cross[r][7^all]);
           int val=occupancy[h][c]+root[h][c]+a+cross[r][7^all];
           v=mx(v,val);
        }
     }
   }
   return v;
}
