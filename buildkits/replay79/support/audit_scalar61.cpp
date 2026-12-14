// An independent, literal check of the grid costs against the range-add implementation.
#define main table_main
#include "scalar61.cpp"
#undef main
#include <set>
static bool ref_ap(M mask) {
    vector<int> v;
    for(int i=0;i<61;i++) if(mask & bit(i)) v.push_back(i);
    for(size_t j=2;j<v.size();j++) if(v[j]+v[j-2]!=2*v[j-1]) return false;
    return true;
}
int main(int argc,char**argv){
    assert(argc==2);
    HH=atoi(argv[1]);
    assert(HH==7||HH==8);
    init(HH);
    long comparisons=0;
    int all=0;
    for(int d=1;d<=12;d++)for(int y=0;y<61;y++){
        set<M> seen;
        for(auto &r:cand[d][y]){
            assert(!ref_ap(r.S));
            assert(seen.insert(r.S).second);
            assert(ref_ap(r.S^bit(y)));
            assert(__builtin_popcountll(r.S)>=HH);
            all++;
        }
    }
    for(int b=2;b<=12;b++)for(int j=0;j<b;j++){
        int terms=1+(60-j)/b;
        for(auto &entry:paid[b][j]){
            M proj=entry.first;
            auto &ref=entry.second;
            int counts[62][32]={};
            for(int i=0;i<terms;i++){
                M mask=0;
                for(int k=i;k<terms;k++){
                    mask|=bit(j+b*k);
                    if(k-i+1<6 || !(mask&proj) || !ref_ap(mask&proj))continue;
                    for(int t=i;t<=k;t++){
                        if(k-i+1>=HH)counts[61][t]++;
                        else for(int x=i;x<=k;x++)counts[j+b*x][t]++;
                    }
                }
            }
            for(int c=j;c<61;c+=b){
                int best=0;
                for(int t=0;t<terms;t++)best=max(best,counts[c][t]+counts[61][t]);
                assert(ref[c]==full[b]-best);
                comparisons++;
            }
            assert(ref[61]==full[b]-*max_element(counts[61],counts[61]+terms));
        }
    }
    printf("Verified h=%d, %d representations and %ld grid costs.\n",HH,all,comparisons);
}
