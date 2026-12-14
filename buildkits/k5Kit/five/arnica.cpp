#include "color422.hpp"
#include "leaf.hpp"
using namespace color422;
static int remix(int rounds){
 static W rows[Classes::Max];
 int best=cls.size;
 for(int pass=1;pass<=rounds;pass++){
    int a=0;
    for(int k=cls.size-1;k>=0;k--)for(int j=cls.head[k];j>=0;j=cls.back[j])rows[a++]=cls.vertex[j];
    if(a!=cls.count)__builtin_trap();
    cls.size=cls.count=cls.price=0;
    for(int u=0;u<a;u++)cls.add(rows[u],1);
    best=mn(best,cls.size);
 }
 return best;
}
static int common(int a,int b){while(b){int r=a%b;a=b;b=r;}return a;}
extern "C" int arnica(int n,int p,int goal,int loops,int limit,int mod,int off,int*info){
 setup(p,1,0,0,0,5);
 int z=cap(n,1,0,p,0,0,5);
 info[0]=cls.count;info[1]=z;
 static W all[Classes::Max];
 int t=0;
 for(int j=0;j<cls.count;j++){
    W x=cls.vertex[j];
    if(ap(x)){
       int a=low(x);int d=low(x&(x-1))-a;
       if((a-off)%common(mod,d))continue;
    }
    all[t++]=x;
 }
 cls.size=cls.count=cls.price=0;
 for(int j=0;j<t;j++)cls.add(all[j],1);
 info[2]=remix(loops);info[3]=t;
 if(info[2]<=goal)return info[2];
 return mn(info[2],leaf::bound(goal,info+4,64,limit));
}
