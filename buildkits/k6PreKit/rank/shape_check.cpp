// Independent check via the number of progressions ending at a new maximum.
// No enumeration of missing terms inside triples and no precomputed shape lists.
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <cstdlib>
#include <algorithm>
using Mask=uint64_t;
constexpr int N=53, H=11, stop=21;
int acc[H+2], term[H+1], minimum[H+1];
uint64_t visited[H+1],rankCount[H+1],splitCount[H+1],covered[H+1];
bool apMinus(int n,int omit){
    int last=-1,step=0;
    for(int i=0;i<n;i++) if (i!=omit) {
        if(last>=0) {
            if (step && step!=term[i]-last) return false;
            step=term[i]-last;
        }
        last=term[i];
    }
    return true;
}
void visit(int k,Mask bits,int cost,int g){
    ++visited[k];
    if (k>=6){
        bool ap=apMinus(k,-1);
        assert(ap==(cost==0));
        if (!ap){
            minimum[k]=std::min(minimum[k],cost);
            bool one=false;
            for(int j=0;j<k && !one;j++)one=apMinus(k,j);
            const bool split=cost<(one?10:16);
            if(split) ++splitCount[k];
            bool rank=(k>=7);
            if(rank) ++rankCount[k];
            if (split || rank){
                // All normalizations, including nonprimitive ones. Count their translates.
                printf("%llu %d %d %d %d %d\n",(unsigned long long)bits,k,cost,int(one),g,int(split));
                covered[k]+=N-term[k-1];
            }
        }
    }
    if(k==H)return;
    for(int v=term[k-1]+1;v<N;v++){
        int add=(k*(k-1))/2;
        for(int i=k-1;i>=0;i--){
            int d=v-term[i];
            if (2*d>v)break;
            int next=v-2*d,length=1;
            while(next>=0 && ((bits>>next)&1)){
                ++length;
                next-=d;
            }
            add-=acc[length];
        }
        assert(add>=0);
        if(cost+add>=stop)continue;
        term[k]=v;
        visit(k+1,bits|(Mask(1)<<v),cost+add,std::gcd(g,v));
    }
}
int main(){
    for(int j=2;j<=H;j++){
        acc[j]=acc[j-1];
        for(int i=1;i<j;i++)acc[j]+=std::gcd(i,j)==1;
    }
    std::fill(minimum,minimum+H+1,stop);
    visit(1,1,0,0);
    for(int j=1;j<=H;j++)
        fprintf(stderr,"length %d visited %llu minCrooked %d split %llu rank %llu copies %llu\n",j,
            (unsigned long long)visited[j],minimum[j],(unsigned long long)splitCount[j],
            (unsigned long long)rankCount[j],(unsigned long long)covered[j]);
    assert(minimum[6]==6 && minimum[H]==stop && visited[6]==2598960);
}
