// Degree-aware tail bounds. The tails are disjoint in the last case.
namespace degree {
static int cap[10][64][9],last[10][64];
static int maxd(int h){return h==6?6:mn(h,(n-1)/5);}
static int reserve(int h,int d){return h==6?6*d-5:d;}
// Given three edge scores, bound the average of each over ordered
// pairs of distinct tails around one fixed position x.
static void prepare(int h){
    int w[64][64][3],pos[64][64],sum[64][64];
    for(int x=0;x<n;x++){
        last[h][x]=sidecopy[h][x];
        for(int d=2;d<=(h==6?7:maxd(h));d++)cap[h][x][d]=sidecopy[h][x];
        for(int y=0;y<x;y++){
            Weight fee(5,5,1,x,y);
            for(int i=0;i<3;i++)w[x][y][i]=w[y][x][i]=fee.w[i];
        }
    }
    for(int i=0;i<3;i++){
        for(int u=0;u<n;u++){
            int a[64]={},m=0;
            for(int v=0;v<n;v++)if(v!=u){
                int j=m++;
                while(j&&w[u][v][i]>w[u][a[j-1]][i])a[j]=a[j-1],j--;
                a[j]=v;
            }
            sum[u][0]=0;
            for(int j=0;j<m;j++){
                pos[u][a[j]]=j;
                sum[u][j+1]=sum[u][j]+w[u][a[j]][i];
            }
        }
        for(int d=2;d<=(h==6?7:maxd(h));d++){
            int L=5*(d-1),M=5*d;
            int den=i==0?25:i==1?3:4;
            int add=i==2?10*cover[5]:0;
            for(int x=0;x<n;x++){
                int best[40]={},val=0;
                for(int u=0;u<n;u++)if(u!=x){
                    int weight=pos[u][x]<L?sum[u][L+1]-w[u][x][i]:sum[u][L];
                    if(weight<=best[M-1])continue;
                    val+=weight-best[M-1];
                    int j=M-1;
                    while(j&&weight>best[j-1])best[j]=best[j-1],j--;
                    best[j]=weight;
                }
                cap[h][x][d]=mn(cap[h][x][d],(val/(d*(d-1))+add)/den);
            }
        }
    }
}
static int cost(int h,int x){
    int best=0;
    for(int d=2;d<=maxd(h);d++)
        best=mx(best,mn(last[h][x],cap[h][x][d])+2*reserve(h,d));
    return best;
}
static int joint(int h,int x,int C,int numerator){
    const int D6=(n-1)/5;
    int best=0;
    for(int d=2;d<=maxd(h);d++){
        int m=reserve(h,d);
        int Tpay=mn(20*m,14*m+12*D6);
        int val=(C+first[h][x]-deduct[h][x]+mn(last[h][x],cap[h][x][d])+2*m)/2;
        best=mx(best,mn(val,(numerator+Tpay)/20));
    }
    return best;
}
}
