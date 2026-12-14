static void keep(int*b,int w,int x){
  if(x<=b[w-1])return;
  int i=w-1;
  while(i>0&&b[i-1]<x)b[i]=b[i-1],--i;
  b[i]=x;
}
static inline int mk(int x){return bool(bit(x)&middle)+2*(x<=p)+4*(x>=p);}
static int cross[4][8];
static void crossing(int r){
    const int d=5-r;int fees[64][64]={};
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
       Price pr=adjust[x][y];
       for(int i=0;i<d;i++)for(int j=0;j<d;j++)fees[x][y]+=pr.fee(r+i+j);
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
    for(int i=0;i<8;i++)cross[r][i]=pair[i]/(2*d);
}
static int partial(int h){
   int v=0;
   for(int r=2;r<=3;r++){
     crossing(r);
     for(int start=0;start<n;start++)for(int g=1;start+(r-1)*g<n;g++){
        int ind[3]={start,start+g,start+2*g};
        for(int x=0;x<r;x++)for(int y=0;y<r;y++)if(x!=y){
           int c=ind[x],u=ind[y],t=r==2?-1:ind[3-x-y];
           int M=mk(c),m=M|mk(u),all=m|(t<0?0:mk(t));
           int a=stars[u][1][1][7^M];
           if(r==3){
              a+=stars[t][2][1][7^M];
              a=mx(a,stars[u][1][0][7^M]+stars[t][2][2][7^m]);
           }
           int val=occupancy[h][c]+root[h][c]+a+cross[r][7^all];
           v=mx(v,val);
        }
     }
   }
   return v;
}
