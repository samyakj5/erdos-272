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
static int pool[16][64][64];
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
    if(t<best){best=t;met[1]=u;for(int d=1;d<=highstep;d++) for(int i=0;i<N;i++)for(int j=i+d;j<N;j+=d)pool[d][i][j]=priced[d][i][j];}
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

// A branch consists of a family of short cores with one additional position.
static const int LIMIT=16384,WORDS=LIMIT/64;
static W row[LIMIT], ordermask[LIMIT], link[LIMIT][WORDS],full[WORDS];
struct Slot{W mask;int d,i,j;};
static Slot regular[12000];
static int M,R,TW,worst,calls,stage,maxops,visited[1024],maxbill[1024],mybase,scheduled;
static inline int add(W* set,int i){set[i>>6]|=bit(i&63);return i;}
static inline bool includes(const W* set,int i){return (set[i>>6]>>(i&63))&1;}
static W need6[64][64];
static void minitrip(int n) {
 for(int i=1;i<n;i++)for(int j=i+1;j<n;j++){
   int d=gcd(i,j);W m=0;
   for(int k=0;k<=j;k+=d)m|=bit(k);
   need6[i][j]=m;
 }
}
static int priv(W x,int q=1000){
    int v=0;
    for(W z=x;z;z&=z-1) {
        int i=low(z);W y=x>>i;
        for(W j=y-1;j;j&=j-1)
          for(W k=j&(j-1);k;k&=k-1)
             v+=!!(need6[low(j)][low(k)]&~y);
        if(v>=q)return v;
    }
    return v;
}
static W following(W z){W u=z&-z;W v=z+u;return v|(((v^z)>>2)/u);}

static int wt[LIMIT];
static W key(W w,int n,int u,int style){
    W pay=W(u)<<55;
    if(!style)return pay+w;
    int best=2,d0=n,b=-1;
    for(W x=w;x;x&=x-1){
        int i=low(x);
        for(W y=x&(x-1);y;y&=y-1){
            int j=low(y),d=j-i,h=2;
            while(i+h*d<n&&(w&bit(i+h*d)))h++;
            if(h>best||(h==best&&d<d0)){d0=d;best=h;b=i;}
        }
    }
    if(b<0)return pay+w;
    W rest=w;for(int t=0;t<best;t++)rest^=bit(b+t*d0);
    return pay+(W(d0)<<47)+(style==1?(rest<<6)+b:(W(b)<<41)+rest);
}
static int graph(int n,int k,int p,int order){
   M=R=0;
   for(int i=0;i<WORDS;i++)full[i]=0;
   for(int d=1;d*(k-2)<n;d++){
      W mask=0;for(int j=0;j<k-1;j++)mask|=bit(j*d);
      for(int i=0;i+(k-2)*d<n;i++){
         W s=mask<<i;
         for(int j=i+(k-1)*d;j<n;j+=d){
             s|=bit(j);if(i>p||j<p)continue;
             if(R>=12000)return 0;
             regular[R++]={s,d,i,j};
         }
      }
   }
   minitrip(n);
   for(int len=6;len<=7;len++)for(W z=bit(len-1)-1;z<bit(n-1);z=following(z)){
      W w=2*z+1;if(ap(w))continue;
      int v=priv(w,Q);
      if(v>=Q)continue;
      int l=high(w);
      for(int i=mx(0,p-l);i<=p&&i+l<n;i++){
         if(M>=LIMIT)return 0;
         row[M]=w<<i;ordermask[M]=key(row[M],n,v,order);
         add(full,M++);
      }
   }
   for(int i=1;i<M;i++){
      int u=i;W m=ordermask[i],v=row[i];
      while(u>0&&ordermask[u-1]>m){ordermask[u]=ordermask[u-1];row[u]=row[u-1];u--;}
      ordermask[u]=m;row[u]=v;
   }
   for(int i=0;i<M;i++)wt[i]=Q-priv(row[i]);
   TW=(M+63)/64;
   for(int i=0;i<M;i++)for(int b=0;b<TW;b++)link[i][b]=0;
   for(int i=0;i<M;i++)for(int j=0;j<i;j++){
     if(row[i]==row[j])return -1;
     if(ap(row[i]&row[j])){add(link[i],j);add(link[j],i);}
   }
   return 1;
}
// An upper bound for q times the number of allowed regular cells minus
// the non-trivial triples covered by at least one regular cell.

namespace sd {
static constexpr int U=3*scale,NE=8,ST=64;
static constexpr int levels[NE]={1,2,3,4,6,8,12,18};
static int worst[NE],pwin[NE],peak,plain,loans[64],costs[ST],cur,nodes;
static W rows[ST],terms[ST],ok[ST],u,V,ray[64],avoid;
static int weight(W v) {int s=0;for(;v;v&=v-1)s+=loans[low(v)];return s;}
static void visit(W avail,W paid,int fee){
   cur=mx(cur,fee);
   while(avail){
     int i=low(avail);avail&=avail-1;
     visit(avail&ok[i],paid|terms[i],fee+costs[i]-weight(terms[i]&~paid));
   }
}
static void project(int a,int b,W x){
 if(high(x)<P||low(x)>P)return;
 W pair=bit(a)|bit(b),labels=x&~pair,m=0;
 for(W y=labels;y;y&=y-1)if(ray[low(y)]&~x)m|=bit(low(y));
 int v=Q-priv(x);
 if(v<=0)return;
 if(!m){
   int i=nodes++;
   if(i>=ST-1)__builtin_trap();
   rows[i]=x;terms[i]=labels;costs[i]=v*U;
   return;
 }
 int w=v*U/__builtin_popcountll(m);
 for(;m;m&=m-1)loans[low(m)]=mx(loans[low(m)],w);
}
static void prepare(int*out){
 plain=grids(1);peak=0;
 for(int j=0;j<NE;j++)worst[j]=pwin[j]=0;
 for(int a=0;a<N;a++)for(int b=a+1;b<N;b++){
   W pair=bit(a)|bit(b),all=(bit(N)-1)^pair;
   u=pair;nodes=0;
   for(W y=all;y;y&=y-1){
      int i=low(y);loans[i]=0;
      int g=gcd(b-a,i<a?a-i:i-a),c=mn(i,a),d=mx(i,b);
      W w=0;for(int x=c;x<=d;x+=g)w|=bit(x);
      ray[i]=w;
      if((d-c)/g<=4)u|=bit(i);
   }
   project(a,b,pair);
   for(W i=all;i;i&=i-1){
     W x=pair|bit(low(i));project(a,b,x);
     for(W j=i&(i-1);j;j&=j-1){
        W y=x|bit(low(j));project(a,b,y);
        for(W k=j&(j-1);k;k&=k-1)project(a,b,y|bit(low(k)));
     }
   }
   for(int j=0;j<nodes;j++){
     ok[j]=0;
     for(int i=j+1;i<nodes;i++)if(ap(rows[i]&rows[j]))ok[j]|=bit(i);
   }
   cur=0;visit(bit(nodes)-1,0,weight(all));
   peak=mx(peak,cur);
   W bonus=all&~u;
   for(int j=0;j<NE;j++){
     int f=levels[j],v=f*cur;
     if(v+plain<=worst[j])continue;
     for(W z=bonus;z;z&=z-1){
       int i=low(z);
       priced[1][mn(i,a)][mx(i,b)]+=f*loans[i];
     }
     int d=grids(1);
     for(W z=bonus;z;z&=z-1){
       int i=low(z);
       priced[1][mn(i,a)][mx(i,b)]-=f*loans[i];
     }
     if(v+d>worst[j])worst[j]=v+d,pwin[j]=100*a+b;
   }
 }
 out[72]=peak/U;out[73]=plain/U;
 for(int j=0;j<NE;j++){
   int f=levels[j];
   out[74+j]=(worst[j]-plain)/(f*U);out[82+j]=pwin[j];
 }
}
}
static int rate(){
 int ord=grids(1);
 int val=ord+sd::peak;
 for(int j=0;j<sd::NE;j++){
    int f=sd::levels[j];
    val=mn(val,(sd::worst[j]+(f-1)*ord)/f);
 }
 for(int d=2;d<=highstep;d++)val+=grids(d);
 return val/(3*scale);
}

static int seq[LIMIT],idx[LIMIT],tax[LIMIT];
static int ord(int *A,const W* mask){
    int h=0;for(int b=0;b<TW;b++)for(W m=mask[b];m;m&=m-1)A[h++]=b*64+low(m);
    return h;
}
static int colors(const W* start,int cap,int* to=nullptr,int* bound=nullptr){
    int count=0,j=0;
    W todo[WORDS],next[WORDS];for(int b=0;b<TW;b++)todo[b]=start[b];
    for(int f=0;f<TW;){
       if(!todo[f]){f++;continue;}
       count+=wt[64*f+low(todo[f])];if(count>=cap&&!bound)return cap;
       for(int d=f;d<TW;d++)next[d]=todo[d];
       for(int b=f;b<TW;b++)while(next[b]){
          int i=64*b+low(next[b]);next[b]&=next[b]-1;todo[b]^=bit(i%64);
          for(int d=b;d<TW;d++)next[d]&=~link[i][d];
          if(bound){to[j]=i;bound[j++]=count;}
       }
    }
    return bound?j:count;
}
static int move(W s,int delta){
   int z=0;
   for(int i=0;i<R;i++){
      Slot&a=regular[i];if(ap(s&a.mask))continue;
      forced[a.d][a.i][a.j]+=delta;
   }
   return z;
}
static bool test(W* todo,int size,int base,int cap,int id,int cost){
   if(++calls>maxops)return false;
   if(size>=1024)return false;
   visited[size]++;
   int need=cap-base;
   if(need<=0)return false;
   if(colors(todo,need)<need)return true;
   int better=rate()+cost;
   need=cap-better;
   if(need<=0)return false;
   static int aa[512][LIMIT],ww[512][LIMIT]; if(size>=512)return false;int *a=aa[size],*w=ww[size];
   int x=colors(todo,0,a,w);if(!x)return true;int top=w[x-1];maxbill[size]=mx(maxbill[size],better+top);
   if(top<need)return true;
   W tmp[WORDS];
   for(;x>0;x--){
     if(w[x-1]<need)return true;
     int i=a[x-1];todo[i>>6]^=bit(i%64);
     for(int b=0;b<TW;b++)tmp[b]=todo[b]&link[i][b];
     move(row[i],1);
     bool ok=test(tmp,size+1,better+wt[i],cap,i,cost+wt[i]);
     move(row[i],-1);
     if(!ok)return false;
   }
   return true;
}
extern "C" int clique(int n,int k,int p,int q,int goal,int order,int steps,int limit,int*out,int stride,int offset){
   if(stride<1||offset<0||offset>=stride)return -4;
   if(!(20<=n&&n<=52&&k==6&&p>=0&&p<n&&(q==14||q==15)&&n<=41&&steps>0))return -2;
   initialize(n,k,q,0,0,p,k);
   for(int d=1;d<=highstep;d++)for(int i=0;i<n;i++)for(int j=0;j<n;j++)forced[d][i][j]=0;
   int pass=graph(n,k,p,order);
   if(pass!=1)return -3;
   int best=solve(steps,out);
   for(int d=1;d<=highstep;d++)for(int i=0;i<n;i++)for(int j=i+d;j<n;j+=d)priced[d][i][j]=pool[d][i][j];
   sd::prepare(out);int base=rate();
   out[0]=M;out[1]=R;out[2]=base;out[3]=colors(full,1000000);
   for(int i=0;i<1024;i++)visited[i]=maxbill[i]=0;
   calls=0;maxops=limit;
   int best2=base,worst2=-1,err=0;
   W open[WORDS],tmp[WORDS],still[WORDS];
   for(int b=0;b<TW;b++)open[b]=still[b]=0;
   for(int i=0;i<M;i++){
      move(row[i],1);tax[i]=rate();move(row[i],-1);
      int k=i;
      for(;k&&tax[seq[k-1]]<tax[i];k--)seq[k]=seq[k-1];
      seq[k]=i;
   }
   int ff=0;bool result=base<goal;
   for(int t=0;t<M;t++){
      int i=seq[t];
      for(int b=0;b<TW;b++)tmp[b]=open[b]&link[i][b];
      int col=colors(tmp,1000000);
      int score=tax[i]+wt[i]+col;
      if(score>=goal){ff++;if(t%stride==offset)out[92]++;}
      if(score>best2){worst2=i;best2=score;}
      if(score>=goal&&result&&(t%stride==offset)){
         out[93]++;
         move(row[i],1);
         result=test(tmp,1,tax[i]+wt[i],goal,i,wt[i]);
         move(row[i],-1);
      }
      add(open,i);
   }
   visited[0]=ff;maxbill[0]=best2;
   out[90]=stride;out[91]=offset;
   out[70]=worst2>=0?tax[worst2]:0;
   out[71]=worst2;
   out[4]=calls;
   for(int i=0;i<32;i++){out[5+i]=visited[i];out[37+i]=maxbill[i];}
   return result;
}

