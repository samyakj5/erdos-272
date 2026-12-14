// Split the board into two position classes. Keep the two counts
// of the first class on the two disjoint five-point tails.
namespace rowgroup {
static int sumof(int a,int b,int *r,int *s,int c){
    int best[6][6];
    for(int i=0;i<=a;i++)for(int j=0;j<=b;j++)best[i][j]=-INF;
    best[0][0]=0;
    for(int k=0;k<c;k++){
        for(int i=mn(k+1,a);i>=0;i--)for(int j=mn(k+1-i,b);j>=0;j--){
            if(i)best[i][j]=mx(best[i][j],best[i-1][j]+r[k]);
            if(j)best[i][j]=mx(best[i][j],best[i][j-1]+s[k]);
        }
    }
    return best[a][b];
}
static int gv(int K,int i){return i==0?K/50:i==1?K/6:(K/2+10*cover[5])/4;}
static void split(int w[64][64][3],W mask,int* v,int j){
    int cnt[2]={},cost[2][6][64];
    for(int x=0;x<n;x++){
        int top[2][6]={};
        for(int y=0;y<n;y++)if(x!=y){
            int *u=top[!!(mask&bit(y))],f=w[x][y][j];
            if(f<=u[5])continue;
            int i=5;
            while(i>1&&f>u[i-1])u[i]=u[i-1],i--;
            u[i]=f;
        }
        int bin=!!(mask&bit(x));
        for(int i=0;i<2;i++)for(int k=2;k<=5;k++)top[i][k]+=top[i][k-1];
        for(int i=0;i<=5;i++)cost[bin][i][cnt[bin]]=top[1][i]+top[0][5-i];
        cnt[bin]++;
    }
    int out[2]={};
    for(int r=0;r<=5;r++)for(int s=r;s<=5;s++){
        if(r+s>cnt[1]||10-r-s>cnt[0])continue;
        int score=sumof(r,s,cost[1][s],cost[1][r],cnt[1]);
        score+=sumof(5-r,5-s,cost[0][s],cost[0][r],cnt[0]);
        int val=gv(score,j);
        if(r+s<cnt[1])out[1]=mx(out[1],val);
        if(10-r-s<cnt[0])out[0]=mx(out[0],val);
    }
    for(int x=0;x<n;x++)v[x]=mn(v[x],out[!!(mask&bit(x))]);
}
static void improve(int h,int *v){
    if(!a)return;
    int values[64][64][3];
    for(int x=0;x<n;x++)for(int y=0;y<x;y++){
        Weight f(5,5,1,x,y);
        for(int j=0;j<3;j++)values[x][y][j]=values[y][x][j]=f.w[j];
    }
    for(int delta=0;delta<=2;delta++){
        int L=p-a+1+delta,R=p+t-1-delta;
        if(L>R)continue;
        W mask=less(n)^(less(R+1)^less(L));
        for(int j=0;j<3;j++)split(values,mask,v,j);
    }
}
}
