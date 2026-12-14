// Consecutive-triple and quadruple charge. All positions are indexed from zero.
namespace {
int mn(int a,int b){return a<b?a:b;}
int mx(int a,int b){return a>b?a:b;}
void put(int *p,int k,int v){
    for(int i=0;i<k;i++)if(v>p[i]){int t=p[i];p[i]=v;v=t;}
}
using Mask=unsigned long long;
struct Edge{int price,extra,both;Mask grid,miss,qset;};
struct Count{
 Edge cells[2048];int nc=0;
 Mask qset[64][64]={};
 int n,A,T,o,Q,z,e,h,k,p,l,r;
 bool poss[70][70]={};
 int mmax[36][36],tmax[36][36];
 int total[70],pairs[70][70];
 int val[70][70],base[70][70],delta[70][70],jump[70][70];
 void prep(){
    for(int a=1;a<=Q;a++)for(int b=1;b<=Q;b++){
        if(a*b<=e){mmax[a][b]=tmax[a][b]=n;continue;}
        int t=0;
        for(int i=0;i<a;i++){
            int left=a-i;
            int right=(a*b-e+left-1)/left;
            if(right<=b)t=mx(t,i+b-right+1);
        }
        tmax[a][b]=t;
        int j=0;
        for(int i=1;i<=a+b-1;i++){
            j+=mn(i,a)-mx(0,i-b);
            if(j>e){mmax[a][b]=i;break;}
        }
    }
 }
 bool central(int x,int w,int y){
    if(x>=p||y<=p)return true;
    int a=mn(Q,p-x),b=mn(Q,y-p);
    int loss=w<p?mn(a,p-w)*b:mn(b,w-p)*a;
    return loss<=e;
 }
 bool candidate(int x,int w,int y){
    return x>=0&&y<n&&x<w&&w<y&&x+y!=2*w&&poss[x][y]&&central(x,w,y);
 }
 bool extension(int x,int w,int y){
    if(2*x-w>=0||2*y-w<n)return true;
    for(int u=0;u<x;u++)if(candidate(u,x,w))return true;
    for(int u=y+1;u<n;u++)if(candidate(w,y,u))return true;
    return false;
 }
 void setup(int M){
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++){
       if(x>=l&&y<=r){
          if(x>=p||y<=p)continue;
          if((x-l+1)*(r-y+1)>z)continue;
       }
       poss[x][y]=true;
    }
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++)if(poss[x][y]){
       int d=y-x,three=0,supply=0;
       bool used[70]={};
       for(int c=x+1;c<y;c++)if(candidate(x,c,y)&&extension(x,c,y)){
           three++;used[c]=true;
       }
       int excess=0,counts[14]={},overlap[70]={};
       counts[1]=three;
       for(int b=1;2*b<d;b++)for(int side=0;side<2;side++){
           int qtop=0;
           for(int q=2;q<=M-2&&q*b<d;q++){
               if((q+1)*b==d)continue;
               bool ok=!side?candidate(x+(q-1)*b,x+q*b,y):candidate(x,y-q*b,y-(q-1)*b);
               if(!ok)continue;
               counts[q]++;qtop=q;
               for(int j=1;j<=q;j++)used[side?y-j*b:x+j*b]=true;
           }
           if(!qtop||d%b)continue;
           int D=d/b;bool seen[70]={},active=false;
           for(int t=2;t<D;t++)if(D%t==0&&D-D/t<=qtop){
               active=true;
               for(int j=1;j<t;j++)seen[j*d/t]=true;
           }
           if(active){
               excess++;
               for(int k=1;k<d;k++)if(seen[k])overlap[k]++;
           }
       }
       int both=mx(0,excess-1);
       if(both)for(int i=0;i<n;i++){
           int j=(i+d-(x%d))%d;
           if(j==0||overlap[j]>=2)qset[x][y]|=1ULL<<i;
       }
       for(int c=x+1;c<y;c++)supply+=used[c];
       for(int c=1;c<d;c++)supply+=mx(0,overlap[c]-1);
       int limit=n+both;
       if(x<p&&p<y){
           int a=mn(Q,p-x),b=mn(Q,y-p);
           limit=mmax[a][b]+both;
           three=mn(three,tmax[a][b]);
       }
       if(x<d&&y+d>=n)three=mn(three,n-1-d);
       counts[1]=three;
       int available=0,weighted=supply;
       for(int q=1;q<=M-2;q++){
           limit=mn(limit,weighted/q);
           available+=counts[q];weighted+=available;
       }
       limit=mn(limit,available);
       int lo=mn(limit,k+(int)both),hi=mn(limit,h+(int)both);
       jump[x][y]=both;base[x][y]=lo;delta[x][y]=hi-lo;val[x][y]=limit-hi;
       if(M==4&&limit){
           Mask miss=0,grid=0;
           for(int j=x+1;j<y;j++)if(!used[j])miss|=1ULL<<j;
           for(int j=x%d;j<n;j+=d)grid|=1ULL<<j;
           cells[nc++]={hi,limit-hi,(int)both,grid,miss,qset[x][y]};
       }
    }
 }
 int rooted(int rate,int count,int forced=0){
    int cols[140]={},rem=z,cap=0,out[70]={},extra=0;
    for(int x=0;x<n;x++){
       total[x]=0;
       for(int y=0;y<n;y++)pairs[x][y]=0;
    }
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++)if(poss[x][y]){
       int upper=base[x][y]+delta[x][y];
       int covered=mn(upper,count+jump[x][y]);
       int standard=mn(upper,count);
       int risk=mn(val[x][y],rate);
       int add=upper-standard+val[x][y]-risk;
       if(x>=l&&y<=r)cols[standard]++;else extra+=standard;
       if(!add&&!risk)continue;
       int d=y-x,a=x%d;
       if(covered>standard){
          for(int u=(x+d/2)%d;u<n;u+=d)out[u]+=covered-standard;
       }
       for(int u=a;u<n;u+=d){
           out[u]+=add;total[u]+=risk;
           for(int v=a;v<n;v+=d)if(v!=u)pairs[u][v]+=risk;
       }
    }
    for(int t=139;t>0&&rem;t--){int u=mn(rem,cols[t]);cap+=u*t;rem-=u;}
    int both[11]={},score[70]={};
    for(int u=0;u<n;u++){
       int best[11]={};
       for(int v=0;v<n;v++)put(best,h,pairs[u][v]);
       int b=0;for(int i=0;i<h;i++)b+=best[i];
       score[u]=out[u]+mn(total[u],b);
       put(both,count,score[u]);
    }
    if(!forced){
       for(int b=0;b<count;b++)cap+=both[b];return cap+extra;
    }
    int best=-100000;
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++)if(poss[x][y]){
        int d=y-x,b=x%d;
        if(1+(n-1-b)/d!=count)continue;
        int sum=0;
        for(int i=b;i<n;i+=d)sum+=score[i];
        best=mx(sum,best);
    }
    return best+cap+extra;
 }
 int allowed(int k,int *f,int guard){
    int best[11]={},left[65]={},right[65]={};
    for(int i=0;i<n;i++)put(best,k,f[i]);
    int total=0;
    for(int i=0;i<k-1;i++)total+=best[i];
    int end=best[k-1];
    for(int i=1;i<=A;i++)left[i]=mx(left[i-1],f[p-i+1]);
    for(int j=1;j<=T;j++)right[j]=mx(right[j-1],f[p+j-1]);
    if(guard<0||guard>p)end=mn(end,left[A]);
    if(guard<0||guard<p)end=mn(end,right[T]);
    for(int i=1;i<=Q;i++){
        int j=e/i+1;
        if(j>Q)continue;
        if(p-i<guard&&guard<p+j)continue;
        end=mn(end,mx(left[i],right[j]));
    }
    return total+end;
 }
 int exact(){
    int hull[64]={},cover[64][64]={};
    for(int d=2;3*d<n;d++){
        int cnt[64]={};
        for(int i=0;i<=p;i++)for(int j=i+3*d;j<n;j+=d)if(j>=p){
            hull[d]=mx(hull[d],++cnt[i%d]);
            for(int u=i;u<=j;u+=d)cover[d][u]++;
        }
    }
    int totalrisk[64]={},fees[64][64]={},value[64]={};
    for(int i=0;i<nc;i++){
       auto &a=cells[i];
       if(!a.extra)continue;
       for(Mask m=a.grid;m;m&=m-1){
          int u=__builtin_ctzll(m);
          totalrisk[u]+=a.extra;
          for(Mask k=m&(m-1);k;k&=k-1){
              int v=__builtin_ctzll(k);
              fees[u][v]+=a.extra;fees[v][u]+=a.extra;
          }
       }
    }
    for(int u=0;u<n;u++){
        int best[11]={};for(int v=0;v<n;v++)put(best,h,fees[u][v]);
        int sum=0;for(int i=0;i<h;i++)sum+=best[i];
        value[u]=mn(totalrisk[u],sum);
    }
    int best=-100000;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
        Mask set=(1ULL<<a)|(1ULL<<b);
        int box[13]={},risks=0,adjust=value[a]+value[b];
        int apart[64]={},side[64]={},other[64]={};
        for(int t=0;t<n;t++)if(t!=a&&t!=b){
            apart[t]=fees[a][t]+fees[b][t];
            side[t]=fees[a][t];other[t]=fees[b][t];
        }
        int ll=Q,rr=Q;
        if(a<=p)ll=mn(ll,p-a);if(b<=p)ll=mn(ll,p-b);
        if(a>=p)rr=mn(rr,a-p);if(b>=p)rr=mn(rr,b-p);
        int first=allowed(h,apart,-1),diam=n;
        if(ll*rr>e){
            int big[11]={};
            for(int t=0;t<n;t++)put(big,h-2,apart[t]);
            int rest=0;for(int i=0;i<h-2;i++)rest+=big[i];
            int two=0;diam=0;
            for(int i=0;i<ll;i++)for(int j=0;j<rr;j++)if(i+j>0&&ll*rr-(ll-i)*(rr-j)<=e){
                diam=mx(diam,i+j);int pair[2]={};
                for(int t=p-i;t<=p+j;t++)put(pair,2,apart[t]);
                two=mx(two,pair[0]+pair[1]);
            }
            first=mn(first,rest+two);
        }
        int second=fees[a][b]+allowed(h-1,side,b)+allowed(h-1,other,a);
        adjust=mn(adjust,mx(first,second));
        for(int i=0;i<nc;i++){
            auto &c=cells[i];
            int v=c.price;
            if(set&c.grid)risks+=c.extra;
            else{
                int m=2-__builtin_popcountll(set&c.miss);
                v=mn(v,m?m+int((set&c.qset)!=0):0);
            }
            box[v]++;
        }
        int rem=z,raw=0;
        for(int i=h+1;i>0&&rem;i--){
            int take=mn(rem,box[i]);raw+=take*i;rem-=take;
        }
        int left=Q,right=Q;
        if(a<=p)left=mn(left,p-a);if(b<=p)left=mn(left,p-b);
        if(a>=p)right=mn(right,a-p);if(b>=p)right=mn(right,b-p);
        int rebate=(left*right>e+1)?2:0;
        for(int d=mx(2,diam+1);3*d<n;d++)rebate+=2*mx(0,hull[d]-cover[d][a]-cover[d][b]);
        best=mx(best,raw+mn(risks,adjust)-rebate);
    }
    return best;
 }
 int run(int low,int rate){
    int ledger[140]={},exterior=0;
    for(int x=0;x<n;x++){
       total[x]=0;
       for(int y=0;y<n;y++)pairs[x][y]=0;
    }
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++)if(poss[x][y]){
       int price=base[x][y]+(low?0:delta[x][y]);
       int risk=val[x][y]+(low?delta[x][y]:0);
       if(rate!=n&&price>h){
           int fee=price-h;price=h;
           Mask m=qset[x][y];
           for(Mask k=m;k;k&=k-1){
               int u=__builtin_ctzll(k);total[u]+=fee;
               for(Mask v=k&(k-1);v;v&=v-1){
                   int b=__builtin_ctzll(v);pairs[u][b]+=fee;pairs[b][u]+=fee;
               }
           }
       }
       price+=mx(0,risk-rate);
       risk=mn(rate,risk);
       if(x>=l&&y<=r)ledger[price]++;else exterior+=price;
       if(!risk)continue;
       int d=y-x,a=x%d;
       for(int u=a;u<n;u+=d){
           total[u]+=risk;
           for(int v=a;v<n;v+=d)if(v!=u)pairs[u][v]+=risk;
       }
    }
    int cap=0,rem=z;
    for(int v=139;v>=0&&rem;v--){
       int used=mn(rem,ledger[v]);
       cap+=used*v;rem-=used;
    }
    int top[12]={},incl[12]={};
    int inner=0;
    for(int u=0;u<n;u++){
       int best[11]={};
       if(!low)for(int v=0;v<n;v++)put(best,h,pairs[u][v]);
       int b=0;
       for(int i=0;i<h;i++)b+=best[i];
       int term=low?total[u]:mn(total[u],b);
       put(top,h+1,term);
       if(p-Q<u&&u<p+Q)inner=mx(inner,term);
       if(u!=p)put(incl,h,term);
    }
    int pay=0;
    if(e<Q*Q)incl[h-1]=mn(incl[h-1],inner);
    for(int i=0;i<(low?k:h);i++)pay+=low?top[i]:mn(top[i+1],incl[i]);
    // Compare two independent witnesses, avoiding the largest position or avoiding p.
    if(!low){
       int pp=0,qq=0;
       for(int i=0;i<h;i++){pp+=top[i+1];qq+=incl[i];}
       pay=mn(pp,qq);
    }
    if(!low){
        int c[70][11]={},order[70];
        for(int u=0;u<n;u++){
            int best[11]={};
            for(int v=0;v<n;v++)put(best,h,pairs[u][v]);
            for(int j=1;j<=h;j++)c[u][j]=mn(total[u],c[u][j-1]+best[j-1]);
            int t=u;
            while(t&&c[order[t-1]][h]<c[u][h]){order[t]=order[t-1];t--;}
            order[t]=u;
        }
        // A small member omitting the largest-fee vertex exists, and has a greatest-fee
        // point omitted by a second small member. Both members hit every expensive lattice.
        int best=0;
        for(int t=1;t<h;t++){
            const int k=h-t;
            int dp[11][11];
            for(int a=0;a<=t;a++)for(int b=0;b<=k;b++)dp[a][b]=a+b?-1000000:0;
            for(int i=1;i<n;i++){
                int u=order[i];
                for(int a=t;a>=0;a--)for(int b=k;b>=0;b--){
                    int val=dp[a][b];
                    if(a&&b)val=mx(val,dp[a-1][b]+c[u][h]);
                    if(b)val=mx(val,dp[a][b-1]+c[u][k]);
                    dp[a][b]=val;
                }
            }
            int temp[21]={},same[11]={};
            for(int i=0;i<n;i++){
                int u=order[i];put(temp,2*k,c[u][k]);
                if(i>1)put(same,t,c[u][h]);
            }
            int mix=0;
            for(int i=0;i<k*2;i++)mix+=temp[i];
            for(int i=0;i<t;i++)mix+=2*same[i];
            best=mx(best,mn(dp[t][k],mix/2));
        }
        pay=mn(pay,best);
    }
    return cap+exterior+pay;
 }
 void trim(int low,int t){
    for(int x=0;x<n;x++)for(int y=x+3;y<n;y++)if(poss[x][y]){
        int d=y-x;
        if(1+(n-1-x%d)/d<low){
            val[x][y]=mn(val[x][y],mx(0,t-h));
            base[x][y]=mn(base[x][y],t+jump[x][y]);
        }
    }
 }
 int upper(){
    int v=run(0,n);
    for(int t=1;t<=4;t++)v=mn(v,run(0,t==4?n+1:t));
    return v;
 }
};
}
extern "C" int span295(int n,int A,int T,int z,int e,int h,int ell,int M,int *trace){
    if(M<5||M>12||n<8||n>64||A<1||T<1||A+T>n+1||h<4||h>10||h>=n||z<0||e<0)return -1;
    Count u{};u.n=n;u.A=A;u.T=T;u.o=n+1-A-T;u.h=u.k=h;u.z=z;u.e=e;
    if(ell<0||ell>u.o)return -1;
    u.l=ell;u.p=ell+A-1;u.r=u.p+T-1;
    for(u.Q=1;u.Q<A&&u.Q<T&&(A-u.Q)*(T-u.Q)>z;u.Q++){}
    u.prep();Count v=u;
    u.setup(4);
    v.setup(M);
    int result=0,tight=0;
    int root=u.rooted(n,2)/2; if(!u.o&&n<=36&&h==4)root=mn(root,u.exact()/2);
    Count ou=u,ov=v;
    for(int a=M-1;a>=2;a--){
        int s=a==2?4:a==M-1?2:3;
        if(a==2){u=ou;v=ov;u.trim(4,M-1);v.trim(4,M-1);}
        else if(a<M-1){u.trim(3,a+1);v.trim(3,a+1);}
        int r2=u.upper()/2;
        if(r2<=result&&mn(r2,root)<=tight)continue;
        int A=a>=4?mn(r2,u.rooted(n,2,1)/2):0;
        int B=s==3?mn(r2,u.rooted(n,3,1)/2):0;
        if(A<0||B<0)continue;
        int extra=mx(0,a-3)*A+(s==3?(M-1-a)*B:s==4?(M-4)*r2:0);
        int bill=v.upper();
        int cap=mn(r2,(bill+extra)/(M-2));
        if(cap>result){
            trace[0]=a;trace[1]=A;trace[2]=B;trace[3]=r2;
            trace[4]=bill;trace[5]=extra;
        }
        result=mx(result,cap);
        tight=mx(tight,mn(cap,root));
    }
    trace[12]=tight;
    return result;
}
