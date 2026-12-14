#include "color422.hpp"
namespace basil {
using namespace color422;
static constexpr int M=24000,D=12;
static int words,target[2];
static W masks[M][2][D],v[M];
static int total[M][2];
static inline bool comp(int u,int w){
    if(!ap(v[u]&v[w]))return false;
    for(int k=0;k<=1;k++){
       if(total[u][k]+total[w][k]<=target[k])continue;
       int lim=target[k];
       for(int j=0;j<words;j++)lim-=__builtin_popcountll(masks[u][k][j]|masks[w][k][j]);
       if(lim<0)return false;
    }
    return true;
}
static bool init(int u,W m,int P,int L,int R){
    v[u]=m;
    for(int k=0;k<=1;k++){
       for(int i=0;i<words;i++)masks[u][k][i]=0;
       total[u][k]=0;
    }
    int s=0;
    for(int i=L;i<=P;i++)for(int j=P;j<=R;j++,s++){
      W t=m&(less(j+1)^less(i));
      if(ap(t))continue;
      int k0=(j-i<4);
      for(int k=k0;k<=!!t;k++){
          masks[u][k][s/64]|=bit(s%64);
          total[u][k]++;
      }
    }
    return total[u][0]<=target[0]&&total[u][1]<=target[1];
}
extern "C" int basil(int n,int p,int a,int t,int z,int e,int q,int rounds,int *info){
 int l=p+1-a,r=p+t-1;
 setup(p,l,r,z,e,5);
 int base=cap(n,l,r,p,z,q,5);
 info[0]=cls.count;info[1]=base;
 if(cls.count>M)return base;
 words=(a*t+63)/64;if(words>D)__builtin_trap();
 target[0]=q;target[1]=z;
 for(int i=l;i<=p;i++)for(int j=p;j<=r&&j<i+4;j++)target[0]--;
 if(target[0]<0)return 0;
 static int row[M],head[M],back[M];
 int nn=0;
 for(int i=0;i<cls.count;i++)if(init(nn,cls.vertex[i],p,l,r)){row[nn]=nn;nn++;}
 info[2]=nn;
 int best=base;
 for(int r=0;r<=rounds;r++){
    int nc=0;
    for(int i=0;i<nn;i++){
       int x=row[i],j=0;
       for(;j<nc;j++){
          int h=head[j];while(h>=0&&!comp(x,h))h=back[h];if(h<0)break;
       }
       if(j==nc)head[nc++]=-1;
       back[x]=head[j];head[j]=x;
    }
    info[r+3]=nc;best=mn(best,nc);
    int a=0;for(int j=nc-1;j>=0;j--)for(int h=head[j];h>=0;h=back[h])row[a++]=h;
    if(a!=nn)__builtin_trap();
 }
 return best;
}
}
