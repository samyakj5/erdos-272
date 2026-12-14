// Build using c++ -O3 -std=c++17 scalar61.cpp -o scalar61
// Run separately with arguments 7 and 8. All board coordinates are zero-based.
#include <cassert>
#ifdef NDEBUG
#error Use assertions
#endif
#include <algorithm>
#include <cstdlib>
#include <cstdio>
#include <cstdint>
#include <numeric>
#include <array>
#include <vector>
#include <unordered_map>
using namespace std;
using M=uint64_t;
inline M bit(int x){return M(1)<<x;}
inline int low(M m){return __builtin_ctzll(m);}
// An AP with initial gap d contains the predecessor of each term except its first.
inline bool aprog(M s) {
 if(!s||!(s&(s-1)))return 1;
 int a=low(s); M t=s&(s-1);int d=low(t)-a;
 return !((t>>d)&~s);
}
const int n=61;
int full[13]; M grids[13][13];

int HH;
using Costs=array<unsigned char,62>;
unordered_map<M,Costs> paid[13][13];
// Project onto residue j at step b. mat[61] counts long intervals, mat[c]
// counts short intervals through c. Each row is a difference array indexed
// by the common grid point of the regular intervals. The last sentinel
// coordinate 63 receives any decrements beyond the end of the board.
Costs loss(int b,int j,M X) {
 M S=grids[b][j]&X;
 auto &tab=paid[b][j];
 auto it=tab.find(S); if(it!=tab.end())return it->second;
 Costs out;
 out.fill(full[b]);
 if(!S) return tab[S]=out;
 int mat[64][64]={};
 for(int l=j;l+5*b<n;l+=b){
  M left=S&-bit(l);
  for(int r=l+5*b;r<n;r+=b){
    M T=left&(bit(r+1)-1);
    if(!T||!aprog(T))continue;
    if(r-l >= b*(HH-1)){
     mat[61][l]++;mat[61][min(63,r+b)]--;
    } else {
     for(int c=l;c<=r;c+=b) mat[c][l]++,mat[c][min(63,r+b)]--;
    }
  }
 }
 for(int i=j,v=0;i<n;i+=b){
   v+=mat[61][i];mat[61][i]=v;out[61]=min<int>(out[61],full[b]-v);
 }
 for(int c=j;c<n;c+=b)
  for(int i=j,v=0;i<n;i+=b) out[c]=min<int>(out[c],full[b]-(v+=mat[c][i])-mat[61][i]);
 return tab[S]=out;
}
struct Row{M S;int a,b,d;array<Costs,13> costs;};
vector<Row> cand[13][61];
void init(int h){
 for(int d=2;d<13;d++){
  int m=1+(n-1)/d;
  for(int i=6;i<=m;i++)full[d]+=min(i,m-i+1);
  assert(full[d]<250);
  for(int i=0;i<n;i++)grids[d][i%d]|=bit(i);
 }
 for(int d=1;(h-2)*d<n && d<=12;d++)for(int a=0;a+(h-2)*d<n;a++)for(int b=a+(h-2)*d;b<n;b+=d){
  M P=0; for(int i=a;i<=b;i+=d)P |=bit(i);
  for(int y=0;y<n;y++){
    M X=P|bit(y);
    if(X==P||aprog(X))continue;
    Row row{X,a,b,d,{}};

    for(int m=2;m<=12;m++){
      int best=full[m];
      for(int j=0;j<m;j++){
       Costs tc=loss(m,j,X);best=min<int>(best,tc[61]);
       for(int c=j;c<n;c+=m)row.costs[m][c]=tc[c];
      }
      for(int c=0;c<n;c++)row.costs[m][c]=min<int>(best,row.costs[m][c]);
    }
    cand[d][y].push_back(row);
  }
 }
}
using V=array<unsigned char,13>;
struct Entry{ V cost; M s;int a;};
using Price=vector<V>;
inline int sizev(const V &x){int s=0;for(int i=2;i<=12;i++)s+=x[i];return s;}
inline bool inside(const V &x,const V &y){for(int i=2;i<=12;i++)if(x[i]>y[i])return 0;return 1;}
inline V joint(V a,const V&b){for(int i=2;i<=12;i++)a[i]=max(a[i],b[i]);return a;}
inline void insert(Price &p,const V&x){
 for(auto &y:p)if(inside(y,x))return;
 for(int i=p.size();i--;)if(inside(x,p[i]))p[i]=p.back(),p.pop_back();
 p.push_back(x);
}
V H;
int R;
struct Slot{int d,j;Price P;};
vector<Slot> slots;
// Charge omitted occurrences after counting one or two primary slots.
int extra(int d,int t){
 if(!t)return 0;
 int L=HH-1,b=(n-1)/d+1;
 if(t==1)return d==1?0:max(3,min(HH,d-1));
 int v=b/(L-1),j=(b-1)/(L-1),a=min(2,v);
 int C=j<=2?0:10+max(j-2,j>=4?8:0);
 if(d==1)return C;
 assert(v>=2);
 return max(3*v,C+v-a+max(a+v,min(2*HH,min(HH,d-1)*j+v-j)));
}
// Compute coordinatewise minimal vectors separately for each slot.
void prepare(int c) {
 slots.clear();
 for(int d=1;d<=12;d++)for(int y=0;y<n;y++){
    vector<Entry> good;Price first,second;
    for(auto &row:cand[d][y]){
      if(row.S&bit(c))continue;
      V q=H;
      for(int m=2;m<=12;m++) q[m]=max(q[m],row.costs[m][c]);
      if(sizev(q)>R)continue;
      insert(first,q);
      good.push_back({q,row.S,row.a});
    }
    if(first.empty())continue;
    slots.push_back({d,1,first});
    // A pair on one residue needs at least twice L minus two grid terms.
    if(1+(n-1)/d<2*(HH-2))continue;
    for(int i=0;i<(int)good.size();i++){
      auto &r=good[i];
      bool dominated=false;
      for(auto &p:second)if(inside(p,r.cost)){dominated=true;break;}
      if(dominated)continue;
      for(int k=i+1;k<(int)good.size();k++){
        auto &q=good[k];
        if((q.a-r.a)%d||!aprog(r.s&q.s))continue;
        V p=joint(q.cost,r.cost);
        if(sizev(p)<=R)insert(second,p);
      }
    }
    if(!second.empty())slots.push_back({d,2,second});
 }
}
int samples[130];
long nodes;
// Simultaneous bounds for every budget at most R within this rectangle.
void split(V lo,V hi,int depth) {
 nodes++;
 int start=sizev(lo);
 if(start>R)return;
 int fees[130][13]={},totals[130]={};
 int votes[13][250]={};
 for(auto &slot:slots) {
   int t=999;
   V least;least.fill(255);
   for(auto &x:slot.P)if(inside(x,hi)){
     V v=joint(x,lo);
     int z=sizev(v);
     if(z>R)continue;
     t=min(t,z);
     for(int i=2;i<=12;i++)least[i]=min(least[i],v[i]);
   }
   if(t>R)continue;
   totals[t]++;
   fees[t][slot.d]=max(fees[t][slot.d],slot.j);
   for(int i=2;i<=12;i++)if(least[i]>lo[i])votes[i][least[i]]++;
 }
 int count=0,ex[13]={},done=1;
 for(int r=start;r<=R;r++){
   count+=totals[r];
   for(int i=1;i<=12;i++)ex[i]=max(ex[i],fees[r][i]);
   int a=count;
   for(int i=1;i<=12;i++)a+=extra(i,ex[i]);
   totals[r]=a;
   if(a>samples[r])done=0;
 }
 if(done)return;
 int best=0,b=-1,x=-1;
 for(int i=2;i<=12;i++){
   int all=0;
   for(int v=min((int)hi[i],R-start+lo[i]);v>lo[i];v--){
     all+=votes[i][v];
     int amount=all*(v-lo[i]);
     if(amount>best)b=i,x=v,best=amount;
   }
 }
 if(depth<=0||best<=0){
    for(int r=start;r<=R;r++)samples[r]=max(samples[r],totals[r]);
    return;
 }
 V low=lo;low[b]=x;
 split(low,hi,depth-1);
 hi[b]=x-1;
 split(lo,hi,depth-1);
}
int main(int argc,char**argv){
 assert(argc==2);
 HH=atoi(argv[1]);assert(HH==7||HH==8);
 int dep=10;R=HH==7?63:80;init(HH);
 if(HH==8)H={0,0,15,9,7,6,5,2,1,0,0,0,0};
 if(HH==7)H={0,0,9,6,5,4,4,2,1,0,0,0,0};
 V U;for(int i=0;i<=12;i++)U[i]=full[i];
 for(int c=30;c>=0;c--){
  prepare(c);int cnt=0;
  for(auto &s:slots)cnt+=s.P.size();
  split(H,U,dep);
  printf("c %d slots %zu prices %d nodes %ld bound",c,slots.size(),cnt,nodes);
  for(int x=sizev(H);x<=R;x+=5)printf(" %d",samples[x]);
  puts("");fflush(stdout);
 }
 assert(is_sorted(samples,samples+R+1));
 printf("FULL %d",HH);
 for(int x=sizev(H);x<=R;x++)printf(" %d:%d",x,samples[x]);
 puts("");
 return 0;
}
