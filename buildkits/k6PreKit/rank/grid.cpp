// Joint charge allocation across all regular grids.
using W=unsigned long long;
static inline W bit(int x){return W(1)<<x;}
static inline int low(W x){return __builtin_ctzll(x);}
static inline int high(W x){return 63-__builtin_clzll(x);}
static inline int mn(int x,int y){return x<y?x:y;}
static inline int mx(int x,int y){return x>y?x:y;}
static inline int gcd(int x,int y){while(y){int r=x%y;x=y;y=r;}return x;}
static inline bool ap(W x){
 if(!x)return false;x>>=low(x);
 if(x==1)return true;
 return !((x-1)&~(x<<low(x-1)));
}
static int N,H,Q,T,C,P,S,B;
static constexpr int scale=16;
static int AW[64],A;
struct Lot{int a,b,w,m,d[10],v[10];};
static Lot lot[40000];
static int priced[16][64][64],end[16][64],forced[16][64][64];
static int count,highstep;
static void initialize(int n,int h,int q,int t,int c,int p,int minlen){
 N=n;H=h;Q=q;T=t;C=c;P=p;S=minlen;B=q*scale;
 highstep=(n-1)/(S-1);count=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(i+k!=2*j){
    int g=gcd(j-i,k-j);Lot&r=lot[count++];r.a=i;r.b=k;
    r.w=scale*(A+AW[i]+AW[j]+AW[k]);r.m=0;
    for(int d=1;d<=highstep;d++)if(g%d==0&&1+(n-1-i%d)/d>=S){
      r.d[r.m]=d;r.v[r.m++]=0;
    }
    if(!r.m||r.m>=10)__builtin_trap();
    // Put the initial weight on the finest divisor other than one, if present.
    if(r.m>1)r.v[0]=r.w/2,r.v[1]=r.w-r.v[0];
    else r.v[0]=r.w;
 }
}
static int grids(int d){
 int best=-1;
 int dp[64][64],ptr[64][64];
 for(int i=0;i<N;i++)end[d][i]=i;
 for(int r=0;r<d;r++){
   int n=1+(N-1-r)/d;
   for(int a=n-1;a>=0;a--){
      int x=r+d*a,t=0;
      dp[a][a]=0;
      for(int b=a+1;b<n;b++){
         int y=r+d*b;
         t-=priced[d][x][y];
         if(b-a+1>=S&&x<=P&&P<=y&&((y-x)/d+1>=H||(x<=C&&C<=y&&(C-x)%d==0))&&!forced[d][x][y])t+=B;
         dp[a][b]=t;
      }
      if(a+1<n){
         int z=-999999999,j=-1;
         for(int b=n-1;b>=a;b--){
            if(b>a&&dp[a+1][b]>z)z=dp[a+1][b],j=b;
            dp[a][b]+=z;ptr[a][b]=j;
         }
      }
   }
   int m=-999999999,i=-1;
   for(int j=0;j<n;j++)if(dp[0][j]>m)m=dp[0][j],i=j;
   if(m>best){
      for(int j=0;j<N;j++)end[d][j]=j;
      for(int j=0;j<n;j++){
        end[d][r+d*j]=r+d*i;
        if(j+1<n)i=ptr[j][i];
      }
      best=m;
   }
 }
 return best;
}
static int solve(int rounds,int*met){
 int best=999999999;
 for(int u=0;u<rounds;u++){
    for(int d=1;d<=highstep;d++)
      for(int i=0;i<N;i++)for(int j=i+d;j<N;j+=d)priced[d][i][j]=0;
    for(int i=0;i<count;i++){
       Lot&r=lot[i];
       for(int j=0;j<r.m;j++)priced[r.d[j]][r.a][r.b]+=r.v[j];
    }
    int t=0;for(int d=1;d<=highstep;d++)t+=grids(d);
    if(u==0)met[0]=t;
    if(t<best)best=t,met[1]=u;
    int delta=mx(1,scale*8/(8+u)),change=0;
    for(int i=0;i<count;i++){
       Lot&r=lot[i]; if(r.m<2)continue;
       int in[10],m=0,s=0;
       for(int j=0;j<r.m;j++){
          if(end[r.d[j]][r.a]>=r.b)in[m++]=j;
       }
       if(!m||m==r.m)continue;
       for(int j=0;j<r.m;j++)if(end[r.d[j]][r.a]<r.b){
          int b=mn(r.v[j],delta);
          r.v[j]-=b;s+=b;
       }
       if(!s)continue;
       for(int j=0;j<m;j++)r.v[in[j]]+=s/m+int(j<s%m);
       change++;
    }
    if(!change)break;
 }
 return best;
}

// Conditional short-member charge at a fixed pair C,D and optional compatible witness X.
static W good,off;
struct Mini{W m;int fee;};
static Mini single[64][5],zero[12];
static int len[64],nz;
static int shortfee(W x){
 int v=0;
 for(W a=x;a;a&=a-1)for(W b=a&(a-1);b;b&=b-1)for(W d=b&(b-1);d;d&=d-1){
    int i=low(a),j=low(b),k=low(d),g=gcd(j-i,k-i);
    for(int l=i+g;l<k;l+=g)if(!(x&bit(l))){
       v+=A+AW[i]+AW[j]+AW[k];
       break;
    }
 }
 return Q-v;
}
static void setpair(int d){
 W pair=bit(C)|bit(d);good=pair;off=(bit(N)-1)&~pair;nz=0;
 for(W a=off;a;a&=a-1)if(ap(pair|bit(low(a))))good|=bit(low(a));
 off&=~good;
 W free=good&~pair;
 for(W s=free;;s=(s-1)&free){
   if(__builtin_popcountll(s)<=2){
      W x=pair|s;if(low(x)<=P&&P<=high(x))zero[nz++]={x,shortfee(x)};
   }
   if(!s)break;
 }
 for(W a=off;a;a&=a-1){
    int i=low(a);W x=pair|bit(i);len[i]=0;
    if(low(x)<=P&&P<=high(x))single[i][len[i]++]={x,shortfee(x)};
    for(W b=free;b;b&=b-1){
       W t=x|bit(low(b));
       if(low(t)<=P&&P<=high(t))single[i][len[i]++]={t,shortfee(t)};
    }
 }
}
static int smallcap(W X,int d){
 int t=0,hits=0;W ok=0;int cash[64]={};int right=0;
 for(int i=0;i<nz;i++)if(!X||ap(zero[i].m&X))t+=zero[i].fee;
 int a=Q/2;int u=0,w=0;
 bool either=!X||X&(bit(C)|bit(d)),both=(X&bit(C))&&(X&bit(d));
 W rebate=0;
 if(both){
    int a=mn(C,d),b=mx(C,d);
    for(int r=1;r<=3;r++)if((b-a)%r==0){
       int g=(b-a)/r;
       for(int i=0;i+r<=3;i++){
          int x=a-i*g;
          if(x<0||x+3*g>=N)continue;
          W Z=bit(x)|bit(x+g)|bit(x+2*g)|bit(x+3*g);
          if(!(Z&~X))rebate|=Z;
       }
    }
 }
 for(W k=off;k;k&=k-1){
   int i=low(k),s=0;
   for(int j=0;j<len[i];j++)if(single[i][j].fee>s&&(!X||ap(X&single[i][j].m)))s=single[i][j].fee;
   u+=mx(2*s,both&&(X&bit(i))&&!(rebate&bit(i))?0:Q);
   if(either)w+=2*mx(s,Q);
   else w+=2*mx(s,(X&bit(i))?Q:0);
 }
 return t+mn(u,w)/2;
}


static constexpr int MaxC=29568;
static int bestprice[16][64][64],bestend[16][64],budget0;
static W interval[16][64][64],ball[MaxC];
static int times[MaxC],weight0[MaxC],order[MaxC],next0[MaxC],classes[MaxC],pot[MaxC],head[MaxC],contrib[MaxC];
static int bestgrid(int d,W v){
 int best=0;
 for(int r=0;r<d;r++){
   int n=1+(N-1-r)/d;
   int dp[64]={},table[64];
   for(int a=n-2;a>=0;a--){
      int x=r+d*a,s=0;
      table[a]=dp[a+1];
      for(int b=a+1;b<n;b++){
          int y=r+d*b;
          s-=bestprice[d][x][y];
          if(!forced[d][x][y]&&y>=P&&x<=P&&b-a>=6&&(b-a+1>=H||(interval[d][x][y]&bit(C)))&&(!v||ap(interval[d][x][y]&v)))s+=B;
          table[b]=s+dp[b];
      }
      int z=-999999999;
      for(int b=n-1;b>=a;b--)dp[b]=z=mx(z,table[b]);
   }
   best=mx(best,dp[0]);
 }
 return best;
}
static int after(W row){
 int s=0;
 for(int g=1;g<=highstep;g++)s+=bestgrid(g,row);
 return s/scale;
}
static int layout(int n,int h,int q,int c,int p,int rounds){
 for(int i=0;i<n;i++)AW[i]=i==c?q-6:0;
 A=3;initialize(n,h,3*q,0,c,p,7);
 for(int g=1;g<=highstep;g++)for(int x=0;x<n;x++){
    W m=0;
    for(int y=x;y<n;y+=g)interval[g][x][y]=m|=bit(y);
 }
 int best=999999999;
 for(int i=0;i<rounds;i++){
    int met[3]={};
    int v=solve(1,met);
    if(v<best){
      best=v;
      __builtin_memcpy(bestprice,priced,sizeof(priced));
    }
 }
 budget0=after(0);
 if(budget0!=best/scale)__builtin_trap();
 return budget0;
}
static int bound(int len,W Z,int extra,int maxFee){
 int m=0,e=extra;
 for(int i=0;i<len;i++)if((!Z||ap(Z&ball[i]))&&times[i]+weight0[i]>=maxFee){
   int c=0;
   for(;c<m;c++){
      int t=head[c];
      while(t>=0&&!ap(ball[i]&ball[t]))t=next0[t];
      if(t<0)break;
   }
   if(c==m){head[m]=-1;m++;e+=weight0[i];}
   next0[i]=head[c];head[c]=i;
 }
 return e;
}
extern "C" int shrink(int n,int h,int q,int c,int p,int rounds,int len,const W*x,const int*fees,int threshold,int mode,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||rounds<=0)return -1;
 int grid=layout(n,h,q,c,p,rounds);
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];times[j]=after(x[j]);
 }
 int raw=bound(len,0,0,-1);out[0]=grid;out[1]=raw;out[2]=grid+raw;
 int best=grid;
 // Pick an actual exception giving smallest individual regular ceiling.
 // Others must be compatible with it and pay no more loss on regulars.
 for(int j=0;j<len;j++)order[j]=j;
 for(int k=1;k<len;k++){
   int i=k,j=order[k];
   while(i&&times[j]>times[order[i-1]])order[i]=order[i-1],i--;
   order[i]=j;
 }
 int m=0;
 for(int k=0;k<len;k++){
   int i=order[k];W Z=ball[i];int use=times[i];
   if(k>0&&use+raw<=best)break;
   int fee=weight0[i];
   if(!mode){
      if(!k||times[order[k-1]]!=use){
        int b=bound(len,0,0,use);
        best=mx(best,use+b);
        if(use+b>=out[3])out[3]=use+b,out[4]=k,out[5]=use,out[6]=b;
      }
      continue;
   }
   m=0;int e=fee;
   for(int j=0;j<len;j++)if(times[j]>=use&&ap(Z&ball[j])){
       int u=0;
       for(;u<m;u++){
          int v=head[u];
          while(v>=0&&!ap(ball[j]&ball[v]))v=next0[v];
          if(v<0)break;
       }
       if(u==m){head[m]=-1;m++;e+=weight0[j];}
       next0[j]=head[u];head[u]=j;
   }
   best=mx(best,use+e);
   if(use+e>=out[3])out[3]=use+e,out[4]=k,out[5]=use,out[6]=e;
 }
 return best;
}

// Largest total E+T for each first chosen exceptional row.
namespace tree {
static constexpr int blocks=(MaxC+63)/64;
static W adj[MaxC][blocks],mask[blocks],pending[blocks],color[blocks];
static int greed(int len,int nw,int x,int stop){
 int answer=weight0[x];
 for(int b=0;b<nw;b++)pending[b]=mask[b]&adj[x][b];
 for(int b=0;b<nw;b++)while(pending[b]){
    int prior=b;
    int k=64*b+low(pending[b]);
    answer+=weight0[k];
    if(answer>stop)return answer;
    for(int d=b;d<nw;d++){
       color[d]=pending[d]&~adj[k][d];
    }
    color[b]&=~bit(k%64);pending[b]&=~bit(k%64);
    for(int j=b;j<nw;j++)while(color[j]){
       int u=64*j+low(color[j]);
       color[j]&=color[j]-1;pending[j]&=~bit(u%64);
       for(int d=j;d<nw;d++)color[d]&=~adj[u][d];
    }
 }
 return answer;
}
static int joint(int len,int target,int* details){
 int nw=(len+63)/64;
 for(int j=0;j<nw;j++)mask[j]=0;
 for(int x=0;x<len;x++){
   order[x]=x;
   for(int b=0;b<nw;b++){
      W a=0;
      int top=mn(len,64*b+64);
      for(int y=64*b;y<top;y++)if(x!=y&&ap(ball[x]&ball[y]))a|=bit(y%64);
      adj[x][b]=a;
   }
 }
 for(int k=1;k<len;k++){
   int x=order[k],j=k;
   while(j&&times[order[j-1]]<times[x])order[j]=order[j-1],j--;
   order[j]=x;
 }
 int best=budget0,tail=0;
 for(int j=0;j<len;j++){
    int x=order[j];
    int v=greed(len,nw,x,target?target-times[x]:999999999);
    if(times[x]+v>best){
      best=v+times[x];details[0]=j;details[1]=x;details[2]=v;details[3]=times[x];
      if(target&&best>target)return best;
    }
    mask[x/64]|=bit(x%64);
 }
 return best;
}
}
extern "C" int roof(int n,int h,int q,int c,int p,int rounds,int len,const W*x,const int*fees,int target,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||rounds<=0)return -1;
 int grid=layout(n,h,q,c,p,rounds);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];times[j]=after(x[j]);
 }
 int w=tree::joint(len,target,out+1);
 return w;
}

namespace grove {
static int lim[MaxC][16],tmp[MaxC],stats[24];
static W feasible[tree::blocks];
static int joinedgrid(int d,W x0,W x1){
 int best=0;
 for(int r=0;r<d;r++){
   int n=1+(N-1-r)/d;
   int dp[64]={},table[64];
   for(int a=n-2;a>=0;a--){
      int x=r+d*a,s=0;
      table[a]=dp[a+1];
      for(int b=a+1;b<n;b++){
          int y=r+d*b;
          W t=interval[d][x][y];
          s-=bestprice[d][x][y];
          if(!forced[d][x][y]&&y>=P&&x<=P&&b-a>=6&&(b-a+1>=H||(t&bit(C)))&&ap(t&x0)&&ap(t&x1))s+=B;
          table[b]=s+dp[b];
      }
      int z=-999999999;
      for(int b=n-1;b>=a;b--)dp[b]=z=mx(z,table[b]);
   }
   best=mx(best,dp[0]);
 }
 return best;
}
static int price(int nw,int x,W*allowed){
 using namespace tree;
 int answer=weight0[x];
 for(int b=0;b<nw;b++)pending[b]=allowed[b];
 for(int b=0;b<nw;b++)while(pending[b]){
    int k=64*b+low(pending[b]);
    answer+=weight0[k];
    for(int d=b;d<nw;d++)color[d]=pending[d]&~adj[k][d];
    color[b]&=~bit(k%64);pending[b]&=~bit(k%64);
    for(int j=b;j<nw;j++)while(color[j]){
       int u=64*j+low(color[j]);
       color[j]&=color[j]-1;pending[j]&=~bit(u%64);
       for(int d=j;d<nw;d++)color[d]&=~adj[u][d];
    }
 }
 return answer;
}
static int weigh(int len,int target,int level,int*out){
 using namespace tree;
 int nw=(len+63)/64;
 for(int j=0;j<nw;j++)mask[j]=0;
 for(int x=0;x<len;x++){
   order[x]=x;
   for(int b=0;b<nw;b++){
      W a=0;
      int top=mn(len,64*b+64);
      for(int y=64*b;y<top;y++)if(x!=y&&ap(ball[x]&ball[y]))a|=bit(y%64);
      adj[x][b]=a;
   }
 }
 for(int k=1;k<len;k++){
   int x=order[k],j=k;
   while(j&&times[order[j-1]]<times[x])order[j]=order[j-1],j--;
   order[j]=x;
 }
 int best=mx(budget0,target);
 for(int j=0;j<len;j++){
    int x=order[j];int t=times[x];
    for(int b=0;b<nw;b++)feasible[b]=mask[b]&adj[x][b];
    mask[x/64]|=bit(x%64);
    int e=price(nw,x,feasible);
    if(t+e<=best)continue;
    out[0]++;
    for(int d=0;d<=mn(level,highstep);d++){
       for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
          int y=64*b+low(a);
          if(!d){
             int score=0;
             for(int i=1;i<=highstep;i++)score+=mn(lim[x][i],lim[y][i]);
             tmp[y]=score;
          }else{
             tmp[y]+=joinedgrid(d,ball[x],ball[y])-mn(lim[x][d],lim[y][d]);out[6]++;
          }
       }
       for(;;){
         int removed=0;
         for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
           int y=64*b+low(a);
           if(tmp[y]/scale+e<=best){
               feasible[b]^=bit(y%64);removed++;
           }
         }
         if(!removed)break;
         int w=price(nw,x,feasible);
         if(w>=e)break;
         e=w;
         if(t+e<=best)break;
       }
       if(t+e<=best)break;
    }
    if(t+e>best){
       best=t+e;out[1]=j;out[2]=x;out[3]=e;out[4]=t;out[5]++;
    }
 }
 return best;
}
}
extern "C" int cones(int n,int h,int q,int c,int p,int rounds,int len,const W*x,const int*fees,int target,int level,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||rounds<=0)return -1;
 int grid=layout(n,h,q,c,p,rounds);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
   int t=0;
   for(int d=1;d<=highstep;d++)t+=grove::lim[j][d]=bestgrid(d,x[j]);
   times[j]=t/scale;
 }
 return grove::weigh(len,target,level,out+1);
}

namespace grove {
static int rank0[MaxC],arg[MaxC],tips[MaxC];
static W earlier[tree::blocks],app[tree::blocks],temp[tree::blocks],done[tree::blocks];
static inline int paid(int x,int y,int old){
 int each[16],t=0;
 for(int i=1;i<=highstep;i++){
    each[i]=mn(lim[x][i],lim[y][i]);t+=each[i];
 }
 for(int i=1;i<=highstep&&t/scale>old;i++)t+=joinedgrid(i,ball[x],ball[y])-each[i];
 return t/scale;
}
static int twice(int nw,int x,int best,int sub,int*out){
 using namespace tree;
 int m=0,t=times[x];
 for(int j=0;j<nw;j++){
    earlier[j]=0;
    for(W r=feasible[j];r;r&=r-1){
       int y=j*64+low(r);
       int v=0;
       for(int g=1;g<=highstep;g++)v+=mn(lim[x][g],lim[y][g]);
       rank0[y]=v/scale;
       int k=m++;
       while(k&&rank0[arg[k-1]]<rank0[y])arg[k]=arg[k-1],k--;
       arg[k]=y;
    }
 }
 for(int i=0;i<m;i++){
    int y=arg[i];
    for(int j=0;j<nw;j++)app[j]=earlier[j]&adj[y][j];
    earlier[y/64]|=bit(y%64);
    int mass=weight0[x]+price(nw,y,app),r=rank0[y];
    if(mass+r<=best)continue;
    r=paid(x,y,best-mass);
    if(mass+r<=best)continue;
    if(sub==1)best=mx(best,mass+r);
    else{
       best=mx(best,r+weight0[x]+weight0[y]);
       int floor=best-r-weight0[x]-weight0[y],peak=0;
       for(int j=0;j<nw;j++)done[j]=0;
       for(int k=0;k<i;k++){
          int z=arg[k];
          if(!(app[z/64]&bit(z%64)))continue;
          for(int j=0;j<nw;j++)temp[j]=done[j]&adj[z][j];
          done[z/64]|=bit(z%64);
          int w=price(nw,z,temp);
          if(w<=floor)continue;
          int target=best-weight0[x]-weight0[y]-w;
          int supply=mn(r,mn(paid(x,z,target),paid(y,z,target)));
          if(supply>target)best=supply+w+weight0[x]+weight0[y];
          if(best>=mass+r)break;
       }
    }
 }
 return best;
}
static int seek(int len,int target,int level,int*out){
 using namespace tree;
 int nw=(len+63)/64;
 for(int j=0;j<nw;j++)mask[j]=0;
 for(int x=0;x<len;x++){
   order[x]=x;
   for(int b=0;b<nw;b++){
      W a=0;
      int top=mn(len,64*b+64);
      for(int y=64*b;y<top;y++)if(x!=y&&ap(ball[x]&ball[y]))a|=bit(y%64);
      adj[x][b]=a;
   }
 }
 for(int k=1;k<len;k++){
   int x=order[k],j=k;
   while(j&&times[order[j-1]]<times[x])order[j]=order[j-1],j--;
   order[j]=x;
 }
 int best=mx(budget0,target);
 for(int j=0;j<len;j++){
    int x=order[j],t=times[x];
    for(int b=0;b<nw;b++)feasible[b]=mask[b]&adj[x][b];
    mask[x/64]|=bit(x%64);
    int e=price(nw,x,feasible);
    if(t+e<=best)continue;
    out[0]++;
    for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
       int y=64*b+low(a);
       int value=0;
       for(int i=1;i<=highstep;i++)value+=mn(lim[x][i],lim[y][i]);
       tmp[y]=value/scale;
    }
    for(;;){
       int removed=0;
       for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
         int y=64*b+low(a);
         if(tmp[y]+e<=best){feasible[b]^=bit(y%64);removed++;}
       }
       if(!removed)break;
       int w=price(nw,x,feasible);
       if(w>=e)break;e=w;
       if(t+e<=best)break;
    }
    if(t+e<=best)continue;
    int old=best;
    if(level){
       out[6]++;
       int sub=mx(best,t+weight0[x]);
       best=mn(t+e,twice(nw,x,sub,level,out));
    }else best=t+e;
    if(best>old){out[1]=j;out[2]=x;out[3]=e;out[4]=t;out[5]++;}
 }
 return best;
}
}
extern "C" int obtain(int n,int h,int q,int c,int p,int rounds,int len,const W*x,const int*fees,int target,int level,int*out){
 if(n<22||n>54||len>MaxC||len<0||c<0||c>=n||p<0||p>=n||rounds<=0)return -1;
 int grid=layout(n,h,q,c,p,rounds);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
   int t=0;
   for(int d=1;d<=highstep;d++)t+=grove::lim[j][d]=bestgrid(d,x[j]);
   times[j]=t/scale;
 }
 return grove::seek(len,target,level,out+1);
}

static int initmask(int n,int h,int q,int c,int p,W cover,int t,int rounds,int limit,W actual,int extra){
 for(int i=0;i<n;i++)AW[i]=i==c?t:((cover&bit(i))?extra:0);
 A=3;initialize(n,h,3*q,0,c,p,7);
 for(int g=1;g<=highstep;g++)for(int x=0;x<n;x++){
    W m=0;
    for(int y=x;y<n;y+=g){
      interval[g][x][y]=m|=bit(y);
      forced[g][x][y]=((y-x)/g<limit&&!(cover&m))||(actual&&!ap(m&actual));
    }
 }
 int best=999999999;
 for(int i=0;i<rounds;i++){
    int met[3]={};
    int v=solve(1,met);
    if(v<best){
      best=v;
      __builtin_memcpy(bestprice,priced,sizeof(priced));
    }
 }
 budget0=after(0);
 if(budget0!=best/scale)__builtin_trap();
 return budget0;
}
extern "C" int maskscore(int n,int h,int q,int c,int p,W cover,int t,int limit,W actual,int extra,int len,const W*x,const int*fees,int target,int level,int*out){
 if(n<22||n>54||len>MaxC||len<0||p<0||p>=n||t<0||t>60||extra<0||extra>10)return -1;
 int grid=initmask(n,h,q,c,p,cover,t,18,limit,actual,extra);out[0]=grid;
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
   int s=0;
   for(int d=1;d<=highstep;d++)s+=grove::lim[j][d]=bestgrid(d,x[j]);
   times[j]=s/scale;
 }
 return grove::seek(len,target,level,out+1);
}

namespace bay {
static constexpr int MH=54,blocks=tree::blocks;
static W maskL[MH],maskR[MH];
static int Lmid,Rmid,reachL[MaxC],reachR[MaxC],side[MaxC],T1[MH][MH],time1[MaxC];
static int ord(int l,int r,W v=0){
 int dp[64]={},table[64];
 for(int x=P+r-1;x>=P-l;x--){
   int s=0;table[x]=dp[x+1];
   for(int y=x+1;y<=P+r;y++){
      s-=bestprice[1][x][y];
      if(x<=P&&y>=P&&y-x>=6&&(y-x+1>=H||interval[1][x][y]&bit(C))&&(!v||ap(interval[1][x][y]&v)))s+=B;
      table[y]=s+dp[y];
   }
   int m=-999999999;
   for(int y=P+r;y>=x;y--)dp[y]=m=mx(m,table[y]);
 }
 return dp[P-l];
}
static int extra[64][64],n,NW,overall;
static W active[blocks],prior[blocks],child[blocks],mini[blocks],colored[blocks];
static int prefix[MaxC],labels[MaxC],road[MaxC],heavy[MaxC];
static void build(int length){
 n=length;NW=(n+63)/64;overall=0;
 for(int d=2;d<=highstep;d++)overall+=bestgrid(d,0);
 Lmid=P;Rmid=N-P-1;
 for(int l=0;l<=Lmid;l++)maskL[l]=interval[1][P-l][P];
 for(int r=0;r<=Rmid;r++)maskR[r]=interval[1][P][P+r];
 for(int l=0;l<=Lmid;l++)for(int r=0;r<=Rmid;r++)T1[l][r]=ord(l,r);
 if((T1[Lmid][Rmid]+overall)/scale!=budget0)__builtin_trap();
 for(int j=0;j<n;j++){
   int l=0,r=0;W X=ball[j];
   while(l<Lmid&&(!(X&maskL[l+1])||ap(X&maskL[l+1])))l++;
   while(r<Rmid&&(!(X&maskR[r+1])||ap(X&maskR[r+1])))r++;
   reachL[j]=l;reachR[j]=r;
   side[j]=0;
   for(int b=0;b<NW;b++){
      W a=0;
      int top=mn(n,64*b+64);
      for(int y=64*b;y<top;y++)if(j!=y&&ap(X&ball[y]))a|=bit(y%64);
      tree::adj[j][b]=a;
   }
 }
}
static int greedy(W*vec,int max){
 using namespace tree;
 for(int i=0;i<NW;i++)pending[i]=vec[i];
 int answer=0;
 for(int b=0;b<NW;b++)while(pending[b]){
    int k=64*b+low(pending[b]);
    answer+=weight0[k];
    if(answer>max)return answer;
    for(int d=b;d<NW;d++)color[d]=pending[d]&~adj[k][d];
    color[b]&=~bit(k%64);pending[b]&=~bit(k%64);
    for(int j=b;j<NW;j++)while(color[j]){
       int u=64*j+low(color[j]);
       color[j]&=color[j]-1;pending[j]&=~bit(u%64);
       for(int d=j;d<NW;d++)color[d]&=~adj[u][d];
    }
 }
 return answer;
}
static int cover(int la,int lb,int ra,int rb,int goal,int level,int*out){
 int reg=(T1[lb][rb]+overall)/scale;
 out[0]=reg;
 if(reg>goal&&goal>=0)return 0;
 W whole=interval[1][P-lb][P+rb];
 int k=0;
 for(int b=0;b<NW;b++)active[b]=prior[b]=0;
 for(int j=0;j<n;j++){
   if(reachL[j]<la||reachR[j]<ra||((la>0||ra>0)&&!(ball[j]&whole)))continue;
   active[j/64]|=bit(j%64);road[k++]=j;
 }
 out[1]=k;
 int cheap=greedy(active,999999999);
 out[2]=cheap;
 if(reg+cheap<=goal)return 1;
 if(level<0)return 0;
 int worst=reg,witness=-1,progress=0;
 for(int j=0;j<k;j++){
   int x=road[j];
   int t=mn(time1[x],T1[lb][rb]);
   if(level>=1)t=ord(lb,rb,ball[x]);
   grove::lim[x][1]=t;
   times[x]=(side[x]+t)/scale;
   int i=j;
   while(i&&times[road[i-1]]<times[x])road[i]=road[i-1],i--;
   road[i]=x;
 }
 int cutoff=mx(goal,worst);
 for(int j=0;j<k;j++){
   int x=road[j],t=times[x];
   if(cheap+t<=cutoff)break;
   for(int b=0;b<NW;b++)child[b]=prior[b]&tree::adj[x][b];
   prior[x/64]|=bit(x%64);
   int price=weight0[x]+greedy(child,999999999);
   if(price+t<=cutoff)continue;
   progress++;
   if(level>=2){
     for(int b=0;b<NW;b++)for(W a=child[b];a;a&=a-1){
       int y=64*b+low(a);
       int price2=0;
       for(int d=1;d<=highstep;d++)price2+=mn(grove::lim[x][d],grove::lim[y][d]);
       labels[y]=price2/scale;
     }
     for(;;){
       int del=0;
       for(int b=0;b<NW;b++)for(W a=child[b];a;a&=a-1){
          int y=64*b+low(a);
          if(price+labels[y]<=cutoff)child[b]^=bit(y%64),del++;
       }
       if(!del)break;
       int value=weight0[x]+greedy(child,999999999);
       if(value>=price)break;
       price=value;
       if(t+price<=cutoff)break;
     }
   }
   if(t+price>cutoff){
      cutoff=t+price;worst=cutoff;witness=x;
      if(goal>=0)break;
   }
 }
 out[3]=worst;out[4]=witness;out[5]=progress;
 return worst<=goal?2:0;
}
}
extern "C" int makebay(int n,int h,int q,int c,int p,int t,int len,const W*x,const int*fees){
 if(n<25||n>53||len>MaxC||len<0||p<0||p>=n||t<0||t>60||c<0||c>=n)return -1;
 int grid=initmask(n,h,q,c,p,0,t,20,0,0,0);
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
 }
 bay::build(len);
 return grid;
}
extern "C" int testbay(int la,int lb,int ra,int rb,int goal,int level,int*out){
 if(la<0||ra<0||la>lb||ra>rb||lb>bay::Lmid||rb>bay::Rmid)return -1;
 return bay::cover(la,lb,ra,rb,goal,level,out);
}

// Append after bayleaf.cpp. Transfer uncovered ordinary shares to eligible other grids.
namespace bloom {
using namespace bay;
static int delta[16][64][64],wl[40000],tmpprice[40000],newlim[MaxC][16],sw[MaxC];
static void layout2(int n,int h,int q,int c,int p,int t){
 for(int i=0;i<n;i++)AW[i]=i==c?t:0;
 A=3;initialize(n,h,3*q,0,c,p,7);
 for(int g=1;g<=highstep;g++)for(int x=0;x<n;x++){
    W m=0;
    for(int y=x;y<n;y+=g){
      interval[g][x][y]=m|=bit(y);
      forced[g][x][y]=0;
      delta[g][x][y]=0;
    }
 }
 int best=999999999;
 for(int i=0;i<20;i++){
    int met[3]={};
    for(int j=0;j<count;j++)tmpprice[j]=lot[j].v[0];
    int v=solve(1,met);
    if(v<best){
      best=v;
      __builtin_memcpy(bestprice,priced,sizeof(priced));
      for(int j=0;j<count;j++)wl[j]=tmpprice[j];
    }
 }
 for(int j=0;j<count;j++){
    Lot&r=lot[j];
    if(r.m>=2)delta[r.d[1]][r.a][r.b]+=wl[j];
 }
 budget0=after(0);
 if(budget0!=best/scale)__builtin_trap();
}
static void shift(int l,int r,int dir,bool hit){
 for(int d=2;d<=highstep;d++)for(int i=0;i<N;i++)for(int j=i+d;j<N;j+=d){
    if(i<P-l||j>P+r)bestprice[d][i][j]+=dir*delta[d][i][j];
    forced[d][i][j]=dir>0&&hit&&!(interval[d][i][j]&interval[1][P-l][P+r]);
 }
}
static void sort0(int k){
 // Nonincreasing regular ceiling within road.
 for(int step=1;step<k;step*=2){
   for(int i=0;i<k;i+=2*step){
     int a=i,b=mn(k,i+step),j=b,end=mn(k,i+2*step);
     for(int x=i;x<end;x++)sw[x]=(j==end||(a<b&&times[road[a]]>=times[road[j]]))?road[a++]:road[j++];
   }
   for(int i=0;i<k;i++)road[i]=sw[i];
 }
}
static int trial(int la,int lb,int ra,int rb,int goal,int level,int*out){
 shift(lb,rb,1,la+ra>0);
 int cap[16],reg=T1[lb][rb];
 for(int d=2;d<=highstep;d++)reg+=cap[d]=bestgrid(d,0);
 reg/=scale;out[0]=reg;
 if(reg>goal&&goal>=0){shift(lb,rb,-1,false);return 0;}
 W whole=interval[1][P-lb][P+rb];
 int k=0;
 for(int b=0;b<NW;b++)active[b]=prior[b]=0;
 for(int j=0;j<n;j++){
   if(reachL[j]<la||reachR[j]<ra||((la>0||ra>0)&&!(ball[j]&whole)))continue;
   active[j/64]|=bit(j%64);road[k++]=j;
 }
 out[1]=k;
 int cheap=greedy(active,999999999);out[2]=cheap;
 if(reg+cheap<=goal||level<0){shift(lb,rb,-1,false);return reg+cheap<=goal;}
 for(int j=0;j<k;j++){
    int x=road[j];
    int t=newlim[x][1]=ord(lb,rb,ball[x]);
    for(int d=2;d<=highstep;d++){
      int a=mn(cap[d],grove::lim[x][d]);
      if(level>=2)a=bestgrid(d,ball[x]);
      t+=newlim[x][d]=a;
    }
    times[x]=t/scale;
 }
 shift(lb,rb,-1,false);
 sort0(k);
 int worst=reg,witness=-1,progress=0,done=0;
 int cutoff=mx(goal,worst);
 for(int j=0;j<k;j++){
   int x=road[j],t=times[x];
   if(cheap+t<=cutoff)break;
   if(j%128==0){
     int top=mn(k,j+128);
     for(int b=0;b<NW;b++)mini[b]=prior[b];
     for(int i=j;i<top;i++)mini[road[i]/64]|=bit(road[i]%64);
     if(greedy(mini,cutoff-t)+t<=cutoff){
       for(int b=0;b<NW;b++)prior[b]=mini[b];
       j=top-1;continue;
     }
   }
   for(int b=0;b<NW;b++)child[b]=prior[b]&tree::adj[x][b];
   prior[x/64]|=bit(x%64);
   int price=weight0[x]+greedy(child,999999999);done++;
   if(price+t<=cutoff)continue;
   progress++;
   if(level>=1){
     for(int b=0;b<NW;b++)for(W a=child[b];a;a&=a-1){
       int y=64*b+low(a);
       int price2=0;
       for(int d=1;d<=highstep;d++)price2+=mn(newlim[x][d],newlim[y][d]);
       labels[y]=price2/scale;
     }
     for(;;){
       int del=0;
       for(int b=0;b<NW;b++)for(W a=child[b];a;a&=a-1){
          int y=64*b+low(a);
          if(price+labels[y]<=cutoff)child[b]^=bit(y%64),del++;
       }
       if(!del)break;
       int value=weight0[x]+greedy(child,999999999);
       if(value>=price)break;
       price=value;
       if(t+price<=cutoff)break;
     }
   }
   if(t+price>cutoff){
      cutoff=t+price;worst=cutoff;witness=x;
      if(goal>=0)break;
   }
 }
 out[3]=worst;out[4]=witness;out[5]=progress;out[6]=done;
 return worst<=goal?2:0;
}
}
extern "C" int makebloom(int n,int h,int q,int c,int p,int t,int len,const W*x,const int*fees){
 if(n<25||n>53||len>MaxC||len<0||p<0||p>=n||t<0||t>60||c<0||c>=n)return -1;
 bloom::layout2(n,h,q,c,p,t);
 for(int j=0;j<len;j++){
   if(!fees[j]||(j&&fees[j-1]<fees[j]))__builtin_trap();
   ball[j]=x[j];weight0[j]=fees[j];
 }
 bay::build(len);
 return budget0;
}
extern "C" int testbloom(int la,int lb,int ra,int rb,int goal,int level,int*out){
 if(la<0||ra<0||la>lb||ra>rb||lb>bay::Lmid||rb>bay::Rmid)return -1;
 return bloom::trial(la,lb,ra,rb,goal,level,out);
}

// Fractional cover of exceptional crooked rows and measured regular progressions.
namespace salvia {
static int flow_calls;
extern "C" int flow_use(){return flow_calls;}
using namespace bay;
static constexpr int verts=4096,maxE=16000,maxR=3000;
static int link[verts],cur[verts],dest[maxE],nxt[maxE],val[maxE],nedge,dist[verts],queue[verts];
static int arc(int a,int b,int w){
 int id=nedge; if(id+1>=maxE)__builtin_trap();
 dest[id]=b;val[id]=w;nxt[id]=link[a];link[a]=id;
 dest[id+1]=a;val[id+1]=0;nxt[id+1]=link[b];link[b]=id+1;
 nedge+=2;return id;
}
static bool bfs(){
 for(int i=0;i<verts;i++)cur[i]=link[i],dist[i]=-1;
 int m=1;queue[0]=0;dist[0]=0;
 for(int i=0;i<m;i++){
    int v=queue[i];
    for(int k=link[v];k!=-1;k=nxt[k])if(val[k]&&dist[dest[k]]<0)
       queue[m++]=dest[k],dist[dest[k]]=dist[v]+1;
 }
 return dist[1]>=0;
}
static int flow(int v,int money){
 if(v==1)return money;
 int rem=money;
 for(int&k=cur[v];k!=-1;k=nxt[k]){
    int x=dest[k];
    if(!val[k]||dist[x]!=dist[v]+1)continue;
    int w=flow(x,mn(val[k],rem)); val[k]-=w;val[k^1]+=w;rem-=w;
    if(!rem)break;
 }
 return money-rem;
}
static inline int number(int x,int y){return 2+64*x+y;}
struct Interval{W row;int w,d,g,x,y;};
static int lowarc[54][54],ind[maxR],nr,spanL[16][16],spanR[16][16];
static Interval rows[maxR];
static W compat[maxR][blocks],remain[blocks],eligible[blocks];
static int debt[MaxC],scratch[MaxC];
static int slots(int d,int g,int l,int r,W mandatory=0){
 int left=g,right=g+(N-1-g)/d*d;
 if(d==1)left=P-l,right=P+r;
 for(int i=0;i<verts;i++)link[i]=-1;
 nedge=0;
 for(int x=left;x<right;x+=d)for(int y=x+d;y<=right;y+=d){
   int z=number(x,y);
   if(x>left)arc(z,number(x-d,y),999999999);
   if(y<right)arc(z,number(x,y+d),999999999);
   int value=bestprice[d][x][y];if(value)arc(0,z,value);
   int k=0;W u=interval[d][x][y];
   if(x<=P&&y>=P&&(y-x)/d>=6&&((y-x)/d+1>=H||(u&bit(C)))&&!forced[d][x][y]&&(!mandatory||ap(u&mandatory)))k=arc(z,1,B)+1;
   lowarc[x][y]=k;
 }
 while(bfs())flow(0,999999999);
 int total=0;spanL[d][g]=nr;
 for(int x=left;x<right;x+=d)for(int y=x+d;y<=right;y+=d){
    int k=lowarc[x][y]-1;
    if(k<0||!val[k])continue;
    if(nr>=maxR)__builtin_trap();
    rows[nr]={interval[d][x][y],val[k],d,g,x,y};
    ind[nr]=nr;nr++; total+=val[k];
 }
 spanR[d][g]=nr;return total;
}
static int place(int lb,int rb,W anchor){
 ++flow_calls;
 int base=0;nr=0;
 for(int d=1;d<=highstep;d++){
   int best=0;
   for(int g=0;g<d;g++)best=mx(best,slots(d,g,lb,rb,anchor));
   int b=d==1?ord(lb,rb,anchor):bestgrid(d,anchor);
   if(best!=b)__builtin_trap();
   base+=best;
 }
 for(int j=0;j<nr;j++){
    W m=rows[j].row;
    for(int b=0;b<NW;b++){
      W v=0;
      for(W a=active[b];a;a&=a-1){
        int i=low(a);
        if(ap(m&ball[64*b+i]))v|=bit(i);
      }
      compat[j][b]=v;
    }
 }
 return base;
}
static inline int relation(int j,int how) {
 Interval &R=rows[j];
 if(!how)return -R.w;
 if(how==1)return R.y-R.x;
 if(how==2)return R.x-R.y;
 return 0;
}
static int payment(int how,int backwards,int*out){
 for(int i=0;i<n;i++)debt[i]=scale*weight0[i];
 for(int b=0;b<NW;b++)remain[b]=active[b];
 int total=0;
 for(int loop=1;loop<=highstep;loop++){
    int d=backwards?highstep+1-loop:loop;
    int ptr[16]={},extra[16]={};
    for(int g=0;g<d;g++){
      int L=ptr[g]=spanL[d][g],U=spanR[d][g];
      for(int j=L;j<U;j++){
        int i=j,key=relation(j,how);
        while(i>L&&relation(ind[i-1],how)>key)ind[i]=ind[i-1],i--;
        ind[i]=j;
      }
      if(L<U)extra[g]=rows[ind[L]].w;
    }
    for(;;){
      int w=999999999;
      for(int g=0;g<d;g++)if(extra[g]>0)w=mn(w,extra[g]);
      if(w==999999999)break;
      total+=w;
      for(int b=0;b<NW;b++)eligible[b]=remain[b];
      for(int g=0;g<d;g++)if(extra[g]>0){
          int z=ind[ptr[g]];
          for(int b=0;b<NW;b++)eligible[b]&=~compat[z][b];
          extra[g]-=w;
          if(!extra[g]&&++ptr[g]<spanR[d][g])extra[g]=rows[ind[ptr[g]]].w;
      }
      for(int b=0;b<NW;b++)while(eligible[b]){
         int i=64*b+low(eligible[b]);
         debt[i]=mx(0,debt[i]-w);
         if(!debt[i])remain[b]&=~bit(i%64);
         eligible[b]&=eligible[b]-1;
         for(int y=b;y<NW;y++)eligible[y]&=~tree::adj[i][y];
      }
    }
 }
 int extra=0,colors=0;
 for(int b=0;b<NW;b++)while(remain[b]){
    int first=64*b+low(remain[b]),w=debt[first];
    for(int y=b;y<NW;y++)eligible[y]=remain[y]&~tree::adj[first][y];
    for(int j=b;j<NW;j++)while(eligible[j]){
       int k=64*j+low(eligible[j]);
       w=mx(w,debt[k]);
       remain[j]&=~bit(k%64);
       eligible[j]&=eligible[j]-1;
       for(int y=j;y<NW;y++)eligible[y]&=~tree::adj[k][y];
    }
    extra+=w;colors++;
 }
 out[0]=colors;out[1]=extra;
 return total+extra;
}
static int trial(int la,int lb,int ra,int rb,int how,int*out){
 W whole=interval[1][P-lb][P+rb];
 int k=0;
 for(int b=0;b<NW;b++)active[b]=0;
 for(int j=0;j<n;j++){
   if(reachL[j]<la||reachR[j]<ra||((la>0||ra>0)&&!(ball[j]&whole)))continue;
   active[j/64]|=bit(j%64);k++;
 }
 bloom::shift(lb,rb,1,la+ra>0);
 int base=place(lb,rb,0);
 bloom::shift(lb,rb,-1,false);
 int raw=greedy(active,999999999);
 out[0]=base/scale;out[1]=raw;out[2]=nr;out[3]=k;
 int best=base+raw*scale;
 for(int v=0;v<8;v++)if(how&bit(v)){
    int info[2]={};int s=payment(v%4,v/4,info);
    out[4+v]=s/scale;
    best=mn(s,best);
    if(s<base)__builtin_trap();
 }
 return best/scale;
}
}
extern "C" int testflower(int la,int lb,int ra,int rb,int how,int*out){
 if(la<0||ra<0||la>lb||ra>rb||lb>bay::Lmid||rb>bay::Rmid)return -1;
 return salvia::trial(la,lb,ra,rb,how,out);
}

// All actual measured progressions have pairwise compatible residues.
namespace mint {
using namespace bay;
static int phases[MaxC+1][12],single[16][16];
static int price(int d,int g,W v){
 int n=1+(N-1-g)/d;
 int dp[64]={},table[64];
 for(int a=n-2;a>=0;a--){
    int x=g+d*a,s=0;
    table[a]=dp[a+1];
    for(int b=a+1;b<n;b++){
       int y=g+d*b;
       s-=bestprice[d][x][y];
       if(!forced[d][x][y]&&y>=P&&x<=P&&b-a>=6&&(b-a+1>=H||(interval[d][x][y]&bit(C)))&&(!v||ap(interval[d][x][y]&v)))s+=B;
       table[b]=s+dp[b];
    }
    int z=-999999999;
    for(int b=n-1;b>=a;b--)dp[b]=z=mx(z,table[b]);
 }
 return dp[0];
}
static int evaluate(int x,W anchor,int*limits,int to){
 int common=to;
 limits[1]=to;
 for(int d=2;d<=highstep;d++){
   int v=0;
   for(int g=0;g<d;g++)v=mx(v,single[d][g]=price(d,g,anchor));
   limits[d]=v;
   if(d==5&&highstep<10||d==7||d==11)common+=v;
 }
 int ans=0;
 for(int t=0;t<12;t++){
   int v=common;
   for(int d=2;d<=highstep;d++)if(12%d==0)v+=single[d][t%d];
   if(highstep>=8)v+=mx(single[8][t%4],single[8][t%4+4]);
   if(highstep>=9)v+=mx(single[9][t%3],mx(single[9][t%3+3],single[9][t%3+6]));
   if(highstep>=10){
     int cash=0;
     for(int g=t%2;g<10;g+=2)cash=mx(cash,single[5][g%5]+single[10][g]);
     v+=cash;
   }
   phases[x][t]=v;ans=mx(ans,v);
 }
 return ans;
}
static inline int pair(int x,int y,int raw){
 int second=0;
 for(int t=0;t<12;t++)second=mx(second,mn(phases[x][t],phases[y][t]));
 return mn(raw,second);
}
}

// Additional filtering after the grid flow has exposed interval prices.
namespace salvia {
static int pointcap[MaxC];
static W test[blocks];
static bool eliminated[maxR];
static bool prune(int x,int t,int raw,int ceiling,int &estimate){
 // child and active begin equal; raw contains x's fee.
 int fixed=weight0[x],need=ceiling-fixed;
 for(int b=0;b<NW;b++)for(W u=active[b];u;u&=u-1){
    int y=64*b+low(u);W flag=bit(y%64);
    int bill=0;
    for(int d=1;d<=highstep;d++){
       int step=0;
       for(int g=0;g<d;g++){
          int v=0;
          for(int i=spanL[d][g];i<spanR[d][g];i++)if(compat[i][b]&flag)v+=rows[i].w;
          step=mx(step,v);
       }
       bill+=step;
    }
    pointcap[y]=mn(labels[y],bill/scale);
 }
 for(;;){
    bool any=false;
    for(int b=0;b<NW;b++)for(W u=active[b];u;u&=u-1){
      int y=64*b+low(u);if(pointcap[y]+raw<=ceiling)active[b]^=bit(y%64),any=true;
    }
    if(!any)break;
    int q=fixed+greedy(active,999999999);
    if(q>=raw)break;
    raw=q;
    if(raw+t<=ceiling){estimate=raw+t;return true;}
 }
 int aux[2];int v=fixed+payment(1,1,aux)/scale;
 estimate=mn(estimate,v);
 if(estimate<=ceiling)return true;
 // Test possible regular vertices. The original conditional T bound remains valid if one more regular is required.
 int running=t,retired=0;
 for(int i=0;i<nr;i++){
    for(int b=0;b<NW;b++)test[b]=active[b]&compat[i][b];
    int bound=greedy(test,need-running);
    eliminated[i]=bound+running<=need;
    retired+=eliminated[i];
 }
 if(retired){
    int k=0,total=0;
    for(int d=1;d<=highstep;d++){
       int top=0;
       for(int g=0;g<d;g++){
          int lo=spanL[d][g],hi=spanR[d][g],s=0;
          spanL[d][g]=k;
          for(int i=lo;i<hi;i++)if(!eliminated[i]){
             if(i!=k){rows[k]=rows[i];for(int b=0;b<NW;b++)compat[k][b]=compat[i][b];}
             ind[k]=k;s+=rows[k].w;k++;
          }
          spanR[d][g]=k;top=mx(top,s);
       }
       total+=top;
    }
    nr=k;
    estimate=mn(estimate,raw+total/scale);
    if(estimate<=ceiling)return true;
 }
 for(int i=0;i<4;i++){
    v=fixed+payment((i+1)%4,1,aux)/scale;
    estimate=mn(estimate,v);
    if(estimate<=ceiling)return true;
 }
 return false;
}
}

// Given the last possible drop in regular score, color prior vertices with the stricter pair costs.
namespace bloom {
using namespace bay;
static inline bool twook(int x,int y,int floor){
 int t=0;
 for(int d=1;d<=highstep;d++)t+=mn(newlim[x][d],newlim[y][d]);
 return t>=floor&&mint::pair(x,y,t)>=floor;
}
static int constrained(W*vec,int threshold,int target){
 using namespace tree;
 int answer=0;
 for(int b=0;b<NW;b++)pending[b]=vec[b];
 for(int b=0;b<NW;b++)while(pending[b]){
    int k=64*b+low(pending[b]);
    answer+=weight0[k];
    if(answer>target)return answer;
    for(int d=b;d<NW;d++)color[d]=pending[d];
    for(int j=b;j<NW;j++)while(color[j]){
       int x=64*j+low(color[j]);pending[j]&=~bit(x%64);
       color[j]&=color[j]-1;
       for(int d=j;d<NW;d++)for(W a=color[d]&adj[x][d];a;a&=a-1){
           int y=64*d+low(a);
           if(twook(x,y,threshold))color[d]^=bit(y%64);
       }
    }
 }
 return answer;
}
static int threshold(int goal,int k,int cheap){
 int low=goal-cheap+1,ptr=k;
 for(int b=0;b<NW;b++)mini[b]=active[b];
 while(true){
   while(ptr>0 && times[road[ptr-1]]<low){int x=road[--ptr];mini[x/64]^=bit(x%64);}
   if(ptr==0)return 0;
   int cost=constrained(mini,low*scale,goal-low);
   if(cost>goal-low)return ptr;
   low=goal-cost+1;
 }
}
}

namespace bloom {
static int withflow(int la,int lb,int ra,int rb,int goal,int level,int*out){
 shift(lb,rb,1,la+ra>0);
 int cap[16],reg=mint::evaluate(MaxC,0,cap,T1[lb][rb]);
 reg/=scale;out[0]=reg;
 if(reg>goal&&goal>=0){shift(lb,rb,-1,false);return 0;}
 W whole=interval[1][P-lb][P+rb];
 int k=0;
 int required=level>>4;level&=15;
 W O[900];int registered=0;
 for(int i=P-lb;i<=P;i++)for(int j=P;j<=P+rb;j++)
   if(j-i>=5||(j-i==4&&i<=C&&C<=j))O[registered++]=interval[1][i][j];
 for(int b=0;b<NW;b++)active[b]=prior[b]=0;
 for(int j=0;j<n;j++){
   if(reachL[j]<la||reachR[j]<ra||((la>0||ra>0)&&!(ball[j]&whole)))continue;
   if(required){
      int need=required;
      for(int i=0;i<registered&&need>0&&registered-i>=need;i++)need-=ap(O[i]&ball[j]);
      if(need)continue;
   }
   active[j/64]|=bit(j%64);road[k++]=j;
 }
 out[1]=k;
 int cheap=greedy(active,999999999);out[2]=cheap;
 if(reg+cheap<=goal||level<0){shift(lb,rb,-1,false);return reg+cheap<=goal;}
 for(int j=0;j<k;j++){
    int x=road[j];
    int t=mint::evaluate(x,ball[x],newlim[x],ord(lb,rb,ball[x]));
    times[x]=t/scale;
 }
 shift(lb,rb,-1,false);
 sort0(k);
 int worst=reg,witness=-1,progress=0,done=0;
 int cutoff=mx(goal,worst),calls=0,saved=0;
 k=threshold(cutoff,k,cheap);if(level==2)return k==0;
 for(int j=0;j<k;j++){
   int x=road[j],t=times[x];
   if(cheap+t<=cutoff)break;
   if(j%128==0){
     int top=mn(k,j+128);
     for(int b=0;b<NW;b++)mini[b]=prior[b];
     for(int i=j;i<top;i++)mini[road[i]/64]|=bit(road[i]%64);
     if(greedy(mini,cutoff-t)+t<=cutoff){
       for(int b=0;b<NW;b++)prior[b]=mini[b];
       j=top-1;continue;
     }
   }
   for(int b=0;b<NW;b++)child[b]=prior[b]&tree::adj[x][b];
   prior[x/64]|=bit(x%64);
   int price=weight0[x]+greedy(child,999999999);done++;
   if(price+t<=cutoff)continue;
   progress++;
   if(level>=1){
     for(int b=0;b<NW;b++)for(W a=child[b];a;a&=a-1){
       int y=64*b+low(a);
       int price2=0;
       for(int d=1;d<=highstep;d++)price2+=mn(newlim[x][d],newlim[y][d]);
       labels[y]=mint::pair(x,y,price2)/scale;
     }
     for(;;){
       int del=0;
       for(int b=0;b<NW;b++)for(W a=child[b];a;a&=a-1){
          int y=64*b+low(a);
          if(price+labels[y]<=cutoff)child[b]^=bit(y%64),del++;
       }
       if(!del)break;
       int value=weight0[x]+greedy(child,999999999);
       if(value>=price)break;
       price=value;
       if(t+price<=cutoff)break;
     }
   }
   if(t+price>cutoff&&level>=3){
      calls++;
      int regtop=0;
      for(int b=0;b<NW;b++)active[b]=child[b];
      shift(lb,rb,1,la+ra>0);
      int base=salvia::place(lb,rb,ball[x]);
      shift(lb,rb,-1,false);
      if(base/scale<t)__builtin_trap();
      int original=price;
      for(int h=0;h<1;h++){
         int f[2]={},value=salvia::payment((h+1)%4,1,f)/scale+weight0[x];
         if(value<=cutoff){saved++;price=value-t;break;}
         price=mn(price,value-t);
         if(h+1>=level-2)break;
      }
      if(t+price>cutoff){
        int estimate=t+price;
        if(salvia::prune(x,t,original,cutoff,estimate))saved++;
        price=estimate-t;
      }
   }
   if(t+price>cutoff){
      cutoff=t+price;worst=cutoff;witness=x;
      if(goal>=0)break;
   }
 }
 out[3]=worst;out[4]=witness;out[5]=progress;out[6]=done;out[7]=calls;out[8]=saved;
 return worst<=goal?2:0;
}
}
extern "C" int testpetal(int la,int lb,int ra,int rb,int goal,int level,int*out){
 if(la<0||ra<0||la>lb||ra>rb||lb>bay::Lmid||rb>bay::Rmid)return -1;
 return bloom::withflow(la,lb,ra,rb,goal,level,out);
}

// Charge all nonprogression triples on the two compulsory ordinary arms, before the grid calculations.
namespace bloom {
static int saved[16][64][64];
static int witharms(int la,int lb,int ra,int rb,int goal,int level,int*out){
 if(la<0||ra<0||la>lb||ra>rb||lb>bay::Lmid||rb>bay::Rmid||level<2)return -1;
 int amount=0;
 for(int d=1;d<=highstep;d++)
   for(int i=P-la;i<P+ra;i++)for(int j=i+d;j<=(i<P?P:P+ra);j+=d){
      amount+=saved[d][i][j]=bestprice[d][i][j];
      bestprice[d][i][j]=0;
   }
 int cap=T1[lb][rb]; T1[lb][rb]=ord(lb,rb);
 int ok=withflow(la,lb,ra,rb,goal+amount/scale,level,out);
 out[9]=amount/scale;
 T1[lb][rb]=cap;
 for(int d=1;d<=highstep;d++)
   for(int i=P-la;i<P+ra;i++)for(int j=i+d;j<=(i<P?P:P+ra);j+=d)bestprice[d][i][j]=saved[d][i][j];
 return ok;
}
}
extern "C" int testarms(int la,int lb,int ra,int rb,int goal,int level,int*out){
 return bloom::witharms(la,lb,ra,rb,goal,level,out);
}


