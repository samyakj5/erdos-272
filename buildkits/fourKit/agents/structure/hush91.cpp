// Exact arithmetic twins for hush79.py and extend74.py on boards up to 69.
namespace {
constexpr int R=37,M=1300;
inline int lo(int x,int y){return x<y?x:y;}
inline int hi(int x,int y){return x>y?x:y;}
inline int half(int a){return a>=0?a/2:-((-a+1)/2);}
typedef int tables[R][M];

void slice(int A,int T,int H,int b,int B,int D,int r,int s,int o,tables& out){
  int Q=b+r+1,f=(A+o-3*r-2*s)/3;
  int ext[R+1][R]={},high[R+1][R]={},low[R+1][R]={};
  for(int k=b;k>0;k--){
    int i=k+r,start=hi(Q,T-D/(b+1-k));
    for(int v=1;v<=B;v++){
      int e=lo(v,H/k);
      ext[k][v]=ext[k+1][v]+hi(0,lo(s+e,half(T+o-1-i))-hi(s,half(T-1-i)));
      high[k][v]=high[k+1][v];
      low[k][v]=low[k+1][v];
      for(int j=s+1;j<=s+e;j++) if(i+2*j<T && (i+j)%2==0 && i+3*j>=2*start){
        if(k<f)low[k][v]++;
        else high[k][v]++;
      }
    }
  }
  for(int W=(H+B-1)/B;W<=lo(H,b);W++){
    int w=lo(f-1,W),first[R]={},second[R]={},last[R]={};
    for(int k=1;k<=W;k++){
      int u=b+1-k;
      for(int v=1;v<=lo(B,(H-W+k)/k);v++){
        int a=lo(H-(k-1)*v,(W-k+1)*v);
        int large=hi(0,hi(a-hi(0,f-k)*v,W-hi(f,k)+1));
        large=hi(0,large-ext[k][v]);
        int pen=hi(0,large-high[k][v]),raw=2*a;
        first[u]=hi(first[u],raw-pen);
        int pen2=large,pen3=large;
        if(k<f){
          int g=lo((A+o-r-k-1)/2,w+r+v+s)-r-k-s+ext[k][v];
          pen2=hi(large,a-g-low[k][v]);
          pen3=hi(large,a-g);
        }
        second[u]=hi(second[u],raw-pen2);
        last[u]=hi(last[u],raw-pen3);
      }
    }
    int *val=out[W];
    for(int i=0;i<=D;i++)val[i]=0;
    for(int i=0;i<=b;i++)for(int j=0;j<=lo(b,D-i);j++)
        val[i+j]=hi(val[i+j],first[i]+second[j]);
    for(int i=1;i<=b;i++)for(int j=i;j<=D;j++)
        val[j]=hi(val[j],val[j-i]+last[i]);
    for(int j=1;j<=D;j++)val[j]=hi(val[j],val[j-1]);
  }
}
}
extern "C" int hush91(int A,int T,int H,int Q,int D,int o,int r,int s,int low,tables* scratch){
  if(A<1||T<1||o<0||A+T+o>70||Q<2||Q>lo(A,T)||r<0||s<0||D<0||D>=M||low<0)return -1;
  int a=Q-1-r,b=Q-1-s;
  if(a<=0||b<=0)return -1;
  if(H<=0||H>a*b)return 0;
  slice(A,T,H,a,b,D,r,s,o,scratch[0]);
  slice(T,A,H,b,a,D,s,r,o,scratch[1]);
  int cut=1000000000;
  for(int W=(H+b-1)/b;W<=lo(H,a);W++){
    int arr[M];
    for(int i=0;i<=D;i++)arr[i]=0;
    int lv=(H+W-1)/W,uv=lo(b,H+1-W);
    if(lv>uv)continue;
    for(int V=lv;V<=uv;V++)for(int i=0;i<=D;i++)arr[i]=hi(arr[i],scratch[1][V][i]);
    for(int d=hi(0,D-low);d<=D;d++){
        int best=0;
        for(int i=0;i<=d;i++)best=hi(best,scratch[0][W][i]+arr[d-i]);
        cut=lo(cut,H*d-lo(a,b)*(best/2));
    }
  }
  return cut==1000000000?-1:hi(0,cut);
}
extern "C" int endpoint83(int A,int T,int o,int H,int b,int D,int ask,tables* scratch){
  if(A<1||T<1||o<0||A+T+o>70||b<1||b>=lo(A,T)||D<0||D>=M||H<=0||H>b*b)return -1;
  for(int f=0;f<=lo(b-1,D);f++){
    int q=(D-f)/b,y=(D-f)%b,limit=ask-H*(q+o);
    if(H*(f+y)/b<=limit)continue;
    for(int l=0;l<=o;l++){
      tables *v=scratch,*u=scratch+1;
      int end=lo(b,H);
      for(int j=0;j<=end;j++)for(int t=0;t<=H;t++)(*v)[j][t]=t?-1000000:0;
      for(int i=1;i<=b;i++){
        int best[M];
        for(int t=0;t<=H;t++)best[t]=-1000000;
        for(int j=lo(H/i,end);j>=0;j--){
          int a=j*(i>b-f)+hi(0,j+y-b);
          a-=hi(0,lo(j,A+l-1-2*i)-hi(0,A-1-2*i));
          a-=hi(0,lo(j,half(T+o-l-1-i))-hi(0,half(T-1-i)));
          for(int t=i*j;t<=lo(H,j+b*(i-1));t++)best[t]=hi(best[t],(*v)[j][t-j]+a);
          for(int t=0;t<=H;t++)(*u)[j][t]=best[t];
        }
        tables *tmp=v;v=u;u=tmp;
      }
      if((*v)[0][H]>limit)return 0;
    }
  }
  return 1;
}
