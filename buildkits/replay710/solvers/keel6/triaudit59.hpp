// Prefix audit on positions 0..58 at threshold 20.
namespace triaudit {
using W=unsigned long long;
static W bit(int x){return W(1)<<x;}
static W hull[59][59][59],missing[200000];
static int miss[200000],cat[200000],count;
static int pos[10],num[11],tally[11],minimum[11];
static int gcd(int x,int y){while(y){int z=x%y;x=y;y=z;}return x;}
static bool reg(int k,int omit){
    int delta=0,prev=-1;
    for(int i=0;i<k;i++){
        if(i==omit)continue;
        if(prev>=0){
            int step=pos[i]-prev;
            if(delta&&step!=delta)return false;
            delta=step;
        }
        prev=pos[i];
    }
    return true;
}
static void check(int k,W row,int paid){
    num[k]++;
    if(k>=7&&!reg(k,-1)){
        minimum[k]=paid<minimum[k]?paid:minimum[k];
        int one=0;
        for(int i=0;i<k;i++)if(reg(k,i)){one=1;break;}
        if(paid<(one?12:20)){
            tally[k]++;
            int g=0;for(int i=1;i<k;i++)g=gcd(g,pos[i]);
            if(g==1){
                if(count>=200000)__builtin_trap();
                missing[count]=row;miss[count]=paid;cat[count++]=one;
            }
        }
    }
    if(k==10)return;
    for(int u=pos[k-1]+1;u<59;u++){
        W x=row|bit(u);int cost=paid;
        for(int i=0;i<k&&cost<20;i++)for(int j=i+1;j<k;j++)
            if(hull[pos[i]][pos[j]][u]&~x)cost++;
        if(cost<20){pos[k]=u;check(k+1,x,cost);}
    }
}
extern "C" int audit6(W*out,int*stats){
 for(int i=0;i<59;i++)for(int j=i+1;j<59;j++)for(int k=j+1;k<59;k++){
     W m=0;int d=gcd(j-i,k-j);
     for(int b=i;b<=k;b+=d)m|=bit(b);
     hull[i][j][k]=m;
 }
 count=0;for(int i=0;i<=10;i++)minimum[i]=20,num[i]=tally[i]=0;
 pos[0]=0;check(1,1,0);
 for(int i=0;i<count;i++)out[i]=missing[i];
 for(int i=0;i<=9;i++)stats[i]=num[i],stats[10+i]=tally[i],stats[20+i]=minimum[i];
 stats[0]=num[10];stats[10]=tally[10];stats[20]=minimum[10];
 if(minimum[10]!=20)__builtin_trap();
 return count;
}
}
