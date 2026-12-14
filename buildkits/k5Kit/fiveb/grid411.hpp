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
static constexpr int scale=256;
struct Lot{int a,b,w,m,d[10],v[10];};
static Lot lot[40000];
static int priced[16][64][64],end[16][64],forced[16][64][64];
static int bestprice[16][64][64];
static int count,highstep;
static void initialize(int n,int h,int q,int t,int c,int p,int minlen){
 N=n;H=h;Q=q;T=t;C=c;P=p;S=minlen;B=3*q*scale;
 highstep=(n-1)/(S-1);count=0;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++)if(i+k!=2*j){
    int g=gcd(j-i,k-j);Lot&r=lot[count++];r.a=i;r.b=k;
    r.w=scale*(3+t*int(i==c||j==c||k==c));r.m=0;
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
    if(t<best){best=t;met[1]=u;__builtin_memcpy(bestprice,priced,sizeof(priced));}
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
static constexpr int MaxC=22000;
static int bestend[16][64],budget0;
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
          if(!forced[d][x][y]&&y>=P&&x<=P&&b-a>=5&&(b-a+1>=H||(interval[d][x][y]&bit(C)))&&(!v||ap(interval[d][x][y]&v)))s+=B;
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
 return s/(3*scale);
}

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
          if(!forced[d][x][y]&&y>=P&&x<=P&&b-a>=5&&(b-a+1>=H||(t&bit(C)))&&ap(t&x0)&&ap(t&x1))s+=B;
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
           if(tmp[y]/(3*scale)+e<=best){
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

namespace grove {
static int rank0[MaxC],arg[MaxC],tips[MaxC];
static W earlier[tree::blocks],app[tree::blocks],temp[tree::blocks],done[tree::blocks];
static inline int paid(int x,int y,int old){
 int each[16],t=0;
 for(int i=1;i<=highstep;i++){
    each[i]=mn(lim[x][i],lim[y][i]);t+=each[i];
 }
 for(int i=1;i<=highstep&&t/(3*scale)>old;i++)t+=joinedgrid(i,ball[x],ball[y])-each[i];
 return t/(3*scale);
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
       rank0[y]=v/(3*scale);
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
static bool relevant(W a,W b){if(__builtin_popcountll(a)==5&&__builtin_popcountll(b)==5&&__builtin_popcountll(a&b)!=1&&__builtin_popcountll(a&b)!=4)return false;return ap(a&b);}
static int press=0,priority[MaxC];
static int seek(int len,int target,int level,int*out){
 using namespace tree;
 int nw=(len+63)/64;
 for(int j=0;j<nw;j++)mask[j]=0;
 for(int x=0;x<len;x++){
   order[x]=x;
   for(int b=0;b<nw;b++){
      W a=0;
      int top=mn(len,64*b+64);
      for(int y=64*b;y<top;y++)if(x!=y&&relevant(ball[x],ball[y]))a|=bit(y%64);
      adj[x][b]=a;
   }
 }
 for(int x=0;x<len;x++)priority[x]=times[x];
 for(int k=1;k<len;k++){
   int x=order[k],j=k;
   while(j&&priority[order[j-1]]>priority[x])order[j]=order[j-1],j--;
   order[j]=x;
 }
 int best=mx(budget0,target);
 for(int j=0;j<nw;j++)mask[j]=~W(0);
 int remains=len;
 for(int pass=0;pass<35;pass++){
   int nleft=0,high=0,lowb=999999999,xlow=-1;
   for(int j=0;j<remains;j++){
     int x=order[j],t=times[x];
     for(int b=0;b<nw;b++)feasible[b]=mask[b]&adj[x][b];
     int e=price(nw,x,feasible);
     if(t+e>best){
        for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
            int y=64*b+low(a),value=0;
            for(int i=1;i<=highstep;i++)value+=mn(lim[x][i],lim[y][i]);
            tmp[y]=value/(3*scale);
        }
        for(;;){
           int removed=0;
           for(int b=0;b<nw;b++)for(W a=feasible[b];a;a&=a-1){
             int y=64*b+low(a);
             if(tmp[y]+e<=best){
               feasible[b]^=bit(y%64);adj[x][b]&=~bit(y%64);adj[y][x/64]&=~bit(x%64);removed++;
             }
           }
           if(!removed)break;
           int w=price(nw,x,feasible);
           if(w>=e) break;
           e=w;
           if(t+e<=best)break;
        }
     }
     if(t+e<=best){mask[x/64]&=~bit(x%64);out[0]++;continue;}
     priority[x]=t+e;
     if(t+e<lowb)lowb=t+e,xlow=x;
     high=mx(high,t+e);
     order[nleft++]=x;
   }
   out[1]=pass;out[2]=nleft;out[3]=lowb;out[4]=high;out[5]=xlow;
   if(!nleft)return best;
   if(remains==nleft)return high;
   remains=nleft;
   for(int k=1;k<remains;k++){
     int x=order[k],j=k;
     while(j&&priority[order[j-1]]>priority[x])order[j]=order[j-1],j--;
     order[j]=x;
   }
 }
 return best+1;
}
}
