// Audit the short lists by direct membership in the least progression
// of every triple.  This uses no progression-count or totient recurrence.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <map>
#include <numeric>
#include <vector>
using mask=uint64_t;
static constexpr int n=53,depth=11;
static int a[depth],tot[depth+1],minbad[depth+1],alt[depth+1][2],sp[depth+1];
static mask hull[n][n][n];
static std::map<mask,int> input;
static bool has(mask s,int k){
  for(int u=0;u<n;u++)if(s>>u&1)
    for(int d=1;u+(k-1)*d<n;d++){
       int i=1;
       while(i<k && (s>>(u+i*d)&1))++i;
       if(i==k)return true;
    }
  return false;
}
static void visit(int k,mask s,int v){
  ++tot[k];
  if(k>=6 && v) {
    minbad[k]=std::min(minbad[k],v);
    bool one=has(s,k-1);
    bool include=(k>=7 || v<(one?10:16));
    if(v<(one?10:16))sp[k]++;
    auto it=input.find(s);
    if(include){assert(it!=input.end() && it->second==v);input.erase(it);}
    else assert(it==input.end());
    // The q=14 program enumerates sets formed by at most two
    // insertions. At q=15 it also takes all crooked six-sets.
    if(a[k-1]<36 && v<15){
      int lim=(a[k-1]<35 && v<14)?0:1;
      assert(k<=9);
      if(k!=6||lim==0)assert(has(s,k-2));
      alt[k][lim]++;
    }
  }
  if(k==depth)return;
  for(int u=a[k-1]+1;u<n;u++){
    mask w=s|(mask(1)<<u);int newv=v;
    for(int i=0;i<k&&newv<21;i++)for(int j=i+1;j<k;j++){
       newv+=bool(hull[a[i]][a[j]][u]&~w);
    }
    if(newv<21){a[k]=u;visit(k+1,w,newv);}
  }
}
int main(){
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
    int d=std::gcd(k-i,j-i);
    for(int b=i;b<=k;b+=d)hull[i][j][k]|=mask(1)<<b;
  }
  int len,v,one,g,split;
  unsigned long long s;
  while(std::scanf("%llu%d%d%d%d%d",&s,&len,&v,&one,&g,&split)==6){
    assert(s&1 && !(s>>n) && __builtin_popcountll(s)==len && !input.count(s));
    assert(one==int(has(s,len-1)) && v>0 && v<21);
    assert(split==(v<(one?10:16)));
    input[s]=v;
  }
  assert(std::feof(stdin));
  printf("input %zu\n",input.size());std::fill(minbad,minbad+depth+1,21);visit(1,1,0);
  for(int k=6;k<=depth;k++)printf("length %d visits %d min %d split %d alt %d %d\n",k,tot[k],minbad[k],sp[k],alt[k][0],alt[k][1]);
  assert(input.empty() && minbad[6]==6 && minbad[10]==21 && minbad[11]==21);
  puts("PASS direct least-progressions list and small-board exception coverage");
}
