// Actual six-member witnesses through a prescribed first point.
// The classes entering 72 have two such witnesses with disjoint tails.
namespace witness {
static int row[64][3];
// Each row sum over a genuine 5-tail is bounded by its largest 5 values.
// This can be combined with the fixed-row-list calculation without
// changing that calculation's exact output.
static void fees(){
    for(int x=0;x<n;x++){
        Top agg[3];
        for(int y=0;y<n;y++)if(x!=y)
            for(int i=0;i<3;i++)agg[i].add(5,fleet::S[x][y][i],y);
        for(int i=0;i<3;i++)row[x][i]=agg[i].sum(5,7);
    }
}
static int bound(int a,int b,int c){return mn(a/25,mn(b/3,(c+10*cover[5])/4));}
static constexpr int MaxPair=192;
static W group[64][MaxPair];
static int pair(W Y,W Z){
    int cost[3]={};
    for(W f=Y;f;f&=f-1)for(W g=Z;g;g&=g-1)
        for(int i=0;i<3;i++)cost[i]+=fleet::S[low(f)][low(g)][i];
    return bound(cost[0],cost[1],cost[2]);
}
// Actual witnesses were enumerated successfully. One uses all candidates
// whose bound exceeds the target. Every other candidate is already covered
// by the target, including when it is the other witness.
static void lists(int h,W active,int target,int *single){
    fees();
    int count[64]={},goal[64]={};
    for(W f=active;f;f&=f-1){
        int x=low(f);
        goal[x]=mx(0,target-peak[h][x]-first[h][x]+deduct[h][x]-2*(h==6?31:mn(h,(n-1)/5)));
        if(goal[x]>=sidecopy[h][x]){single[x]=sidecopy[h][x];active^=bit(x);}
    }
    if(!active)return;
    for(int i=0;i<delta::length[6];i++){
        W Y=delta::bags[6][i];
        if(!(Y&active))continue;
        int cost[3]={};
        for(W t=Y;t;t&=t-1)for(int u=0;u<3;u++)cost[u]+=row[low(t)][u];
        for(W f=Y&active;f;f&=f-1){
            int x=low(f);
            int cutoff=count[x]>MaxPair?single[x]:goal[x];
            int v=bound(cost[0]-row[x][0],cost[1]-row[x][1],cost[2]-row[x][2]);
            if(v<=cutoff){single[x]=mx(single[x],v);continue;}
            W U=Y^bit(x);
            v=fleet::fixed(U,bit(x),5,5,code[x]);
            single[x]=mx(single[x],v);
            if(v>goal[x]&&count[x]<=MaxPair){
                if(count[x]<MaxPair)group[x][count[x]]=U;
                count[x]++;
            }
            if(count[x]>MaxPair&&single[x]>=sidecopy[h][x])active^=bit(x);
        }
        if(!active)break;
    }
    for(W f=active;f;f&=f-1){
        int x=low(f);
        if(count[x]>MaxPair||!count[x])continue;
        int v=goal[x];
        for(int i=0;i<count[x];i++)for(int j=0;j<i;j++)
            if(!(group[x][i]&group[x][j]))v=mx(v,pair(group[x][i],group[x][j]));
        single[x]=mn(single[x],v);
    }
}
}
