// Direct finite enumeration on the 59-point board, with no precomputed shape list.
// Supports are translated to minimum zero. Reflection is NOT factored out.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <set>
#include <cassert>
#ifdef NDEBUG
#error assertions are required
#endif
using M=std::uint64_t;
constexpr int n=59;
static M span3[n][n][n];
static int m,limit;
static long long examined;
static std::set<M> exception;
static M bit(int i){ assert(i>=0&&i<n);return M(1)<<i; }
static int least(M s){assert(s);return __builtin_ctzll(s);}
static int pop(M s){return __builtin_popcountll(s);}
static void test(M X){
    assert(X&1);assert(pop(X)==m);
    examined++;
    int g=0;
    for(M s=X&(X-1);s && g!=1;s&=s-1)g=std::gcd(g,least(s));
    if(g!=1 || X==bit(m)-1)return;
    int bad=0;
    for(M a=X;a;a&=a-1)for(M b=a&(a-1);b;b&=b-1)
      for(M c=b&(b-1);c;c&=c-1)
       if((span3[least(a)][least(b)][least(c)]&~X) && ++bad>=limit)return;
    if(!exception.insert(X).second)return;
    if(m==5){
       bool has=false;
       for(int i=0;i<n;++i)for(int j=1;i+3*j<n;++j)
          has|=!((bit(i)|bit(i+j)|bit(i+2*j)|bit(i+3*j))&~X);
       assert(has&&bad>=4);
    }else if(m==6) assert(bad>=6);
    else assert(bad>=11);
    std::printf("E %d %d",m,bad);
    for(M s=X;s;s&=s-1)std::printf(" %d",least(s));
    std::printf("\n");
}
static void add(M X,M available,int count){
    if(count==0){test(X);return;}
    while(pop(available)>=count){
        M y=available&-available;
        available^=y;
        add(X|y,available,count-1);
    }
}
int main(){
    for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)for(int k=j+1;k<n;++k){
        int step=std::gcd(j-i,k-i);
        for(int x=i;x<=k;x+=step)span3[i][j][k]|=bit(x);
    }
    for(m=5;m<=13;m++){
        int l=std::min(m,10);
        limit=m==5?7:(l-1)*(l-2)/2;
        examined=0;exception.clear();
        int lower=0;
        for(int L=m-1;L>=2;L--){
            int phi=0,N=0;
            for(int u=1;u<L;u++)phi+=std::gcd(u,L)==1;
            for(int d=1;d*L<m;d++)N+=m-d*L;
            lower+=phi*N;
            if(lower>=limit)break;
            for(int d=1;d*(L-1)<n;d++)for(int a=0;a+d*(L-1)<n;a++){
                M X=1;
                for(int j=0;j<L;j++)X|=bit(a+j*d);
                add(X,((M(1)<<n)-1)^X,m-pop(X));
            }
        }
        std::printf("S %d %d %lld %zu\n",m,limit,examined,exception.size());
        std::fflush(stdout);
    }
    assert(exception.empty());
}
