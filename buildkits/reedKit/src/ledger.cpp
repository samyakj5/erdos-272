// Positive deficits. If a longer set is not a progression, some eight consecutive
// terms have unequal successive gaps. Spanned triples depend only on positions
// between the endpoints. The eight-position test therefore suffices.
#include "lavender.cpp"
#include <array>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
#include <vector>
#include <numeric>
#include <cassert>
#include <ctime>
#include <map>
using namespace std;
using Cells=array<int,8>;
struct Row {W set; int v,l,r,i;array<unsigned char,30> root;};
static vector<Row> cand;
static int lenB,points[8],ctr[9],lowv[9],kept[9];
static W hulls[30][30][30];
static void accept(int m,W u){
    ++ctr[m];
    if(ap(u))return;
    int v=0;Row row{};row.set=u;row.l=0;row.r=points[m-1];row.i=m;
    for(int x=0;x<m;++x)for(int y=x+1;y<m;++y)for(int z=y+1;z<m;++z){
        int i=points[x],j=points[y],k=points[z];
        if(hulls[i][j][k]&~u){
            ++row.root[i];++row.root[j];++row.root[k];
            ++v;
            if(v>=14){lowv[m]=min(lowv[m],14);return;}
        }
    }
    assert(m<=7 && v>0 && v<14);
    lowv[m]=min(lowv[m],v);row.v=v;
    for(int i=0;i+row.r<lenB;++i){
        auto R=row;R.l=i;R.r+=i;R.set<<=i;
        cand.push_back(R);++kept[m];
    }
}
static void visit(int lim,int a,int low,W u){
    if(a==lim){accept(lim,u);return;}
    for(int x=low;x<=lenB+a-lim;x++){
        points[a]=x;visit(lim,a+1,x+1,u|bit(x));
    }
}
static void generate(){
    for(int i=0;i<lenB;i++)for(int j=i+1;j<lenB;j++)for(int k=j+1;k<lenB;k++){
        const int g=std::gcd(j-i,k-i);
        W u=0;
        for(int r=i;r<=k;r+=g)u|=bit(r);
        hulls[i][j][k]=u;
    }
    for(int i=5;i<=8;i++){
        lowv[i]=1000;visit(i,1,1,1);
        printf("FORMS %d %d %d %d %d\n",lenB,i,ctr[i],lowv[i],kept[i]);
    }
}
using Key=array<int,4>;
static map<W,Key> sortkey;
static void keys(){
    for(int m=5;m<=6;m++)for(int g=1;g*(m-2)<lenB;g++)
        for(int a=0;a+g*(m-2)<lenB;a++){
            W u=0;for(int j=0;j<m-1;j++)u|=bit(a+g*j);
            for(int i=0;i<lenB;i++)if(!(u&bit(i))&&i!=a-g&&i!=a+(m-1)*g)
              sortkey[u|bit(i)]={g,i%g,i,a};
        }
}
struct Item{Key k;W row;int weight;};
static int cost(int n,int c,int p,int t,int lev,bool verbose){
    int q=14,result=0;
    int totals=3*(n*(n-1)*(n-2)/6-(n-1)*(n-1)/4)+
        t*((n-1)*(n-2)/2-c/2-(n-1-c)/2-min(c,n-1-c));
    int cap=42*(n*(n-1)/2+(n+3)/4+1)-totals;
    int reserved=0,which=-1,ws[64]={};ws[c]=t;
    for(int d=0;d<n;d++)if(c!=d){
        setup(n,6,42,3,c,p,d,ws);
        int v=smallcap(0,d);
        if(v>reserved)reserved=v,which=d;
    }
    int goal=cap-reserved-1;
    vector<Item> list;
    for(const Row&r:cand)if(r.l<=p&&p<=r.r){
        bool inc=r.set&bit(c);
        if(!inc&&r.i<6)continue;
        int v=42-r.v*3-(inc?t*r.root[c-r.l]:0);
        if(v<=0)continue;
        auto it=sortkey.find(r.set);
        list.push_back({it==sortkey.end()?Key{n+1,0,0,0}:it->second,r.set,v});
    }
    if(list.size()>MaxC){printf("SIZE %d %d %d %d %zu\n",n,c,p,t,list.size());return -2000000;}
    stable_sort(list.begin(),list.end(),[](const Item&a,const Item&b){
        if(a.weight!=b.weight)return a.weight>b.weight;
        if(a.k!=b.k)return a.k<b.k;
        auto x=a.row,y=b.row;
        while(x&&y&&low(x)==low(y)){x&=x-1;y&=y-1;}
        return !x?!!y:!y?false:low(x)<low(y);
    });
    vector<W>x;vector<int> fees;for(auto &y:list)x.push_back(y.row),fees.push_back(y.weight);
    int stat[48]={};
    int v=pricedreg(n,6,q,c,p,t,(int)x.size(),x.data(),fees.data(),goal,lev,stat);
    assert(v>=0);
    if(verbose)printf("TEST %d %d %d %d %d %zu %d %d %d %d %d %d\n",n,c,p,t,lev,list.size(),cap,reserved,which,goal,v,goal-v);
    return goal-v;
}
int main(int argc,char**argv){
  assert(argc>=2);setvbuf(stdout,nullptr,_IOLBF,0);
  int n=lenB=atoi(argv[1]);assert(n>=22&&n<=30);
  generate();keys();
  int nc=0,bad=0;
  for(int i=0;i<=(n-1)/2;i++){
    int c=(n-1)/2-i;if(argc>2&&atoi(argv[2])!=c)continue;
    int failed=0;
    for(int j=0;j<n;j++){
       int p=(n-1)/2+(j%2==1?(j+1)/2:-(j/2));assert(p>=0&&p<n);
       if(argc>3&&atoi(argv[3])!=p)continue;
       bool ok=false;
       nc++;
       for(int t:{4,6,8,5,7,3}){
           int lev=(n==30&&c==13&&p==13)?2:1;
           if(cost(n,c,p,t,lev,true)>=0){ok=true;break;}
       }
       if(!ok){
           if(bad<12)printf("MISS %d %d %d\n",n,c,p);
           bad++;failed++;
       }
    }
    printf("ROW %d %d %d %d %.2f\n",n,c,nc,failed,double(clock())/CLOCKS_PER_SEC);
  }
  assert(nc>0);
  printf("%s %d %d %d\n",bad?"OPEN":"PASS",n,nc,bad);
  return !!bad;
}


