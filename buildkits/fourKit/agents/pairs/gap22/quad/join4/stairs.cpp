namespace mark {
using W=unsigned long long;
static inline int low(W x){return __builtin_ctzll(x);}
static inline int high(W x){return 63-__builtin_clzll(x);}
static inline W bit(int x){return W(1)<<x;}
static inline W less(int x){return bit(x)-1;}
static inline int mn(int a,int b){return a<b?a:b;}
static inline int mx(int a,int b){return a>b?a:b;}
static inline int gc(int a,int b){while(b){int c=a%b;a=b;b=c;}return a<0?-a:a;}
static inline int pop(W x){return __builtin_popcountll(x);}
static int width(int g){
 int a[8]={},v=0;
 for(int d=1;d<=g;d++)if(g%d==0){
  int k=0,t=d;
  for(int q=2;q<=t;q++)while(t%q==0){k++;t/=q;}
  v=mx(v,++a[k]);
 }
 return v;
}
static int price[64][64][64], lastN;
struct Levy {W m;int bonus;};
static int cz[64][64];
static Levy charge[64][64][64];
static W ray[64][64];
static void plan(int n,int x,int y){
   int g=y-x,f[64]={},p[64]={},r=0;
   W div[64]={},pm=0,hits[64]={};
   for(int i=1;i<=g;i++)if(g%i==0){
      int gr=0;
      for(int j=2;j<i;j++)if(i%j==0){
          div[i]|=bit(j);if(pm&bit(j))gr++;
      }
      f[i]=gr;if(!gr&&i>1)pm|=bit(i);
      if(i>1)p[r++]=i;
   }
   for(int j=1;j<g;j++)hits[g/gc(g,j)]|=bit(x+j);
   int cnt=0;
   for(int a=0;a<(1<<r);a++){
     W s=bit(1),m=0;int fee=0;
     for(int j=0;j<r;j++)if(a&(1<<j))s|=bit(p[j]);
     bool ok=true;
     for(int j=0;j<r;j++){
        int d=p[j];
        if(s&bit(d)){
           if(div[d]&~s){ok=false;break;}
           m|=hits[d];
        }else if(f[d]>=2&&!(div[d]&~s))fee+=2;
     }
     if(!ok)continue;
     for(W t=s;t;t&=t-1){
       int d=low(t),cost=0,w=g/d;
       for(W q=pm;q;q&=q-1){int k=d*low(q);if(k<=g&&s&bit(k))cost+=2;}
       if(!cost)continue;
       if(w<=x)m|=bit(x-w),fee+=cost;
       if(y+w<n)m|=bit(y+w),fee+=cost;
     }
     charge[x][y][cnt++]={m,fee};
   }
   cz[x][y]=cnt;
}
static int hullmark(int x,int y,int n,int k,W marks,int tax){
   if(!marks)return tax;
   int best=tax,g=y-x;W fixes=bit(x)|bit(y);
   for(int d=1;d<=g;d++)if(g%d==0){
      int len=mx(k-1,g/d+1);
      if(d*(len-1)>=n)continue;
      int lo=mx(0,len-1-(n-1-x)/d);
      int hi=mn(len-1-g/d,x/d);
      if(lo>hi)continue;
      W b=(ray[d][len]<<(x-hi*d));
      for(int i=hi;i>=lo;i--,b<<=d){
        if(!(marks&~b))continue;
        W t=b&~fixes;
        int r=pop(marks&~b);
        for(int u=0;u<cz[x][y];u++){
           Levy v=charge[x][y][u];
           int q=v.bonus-pop(v.m|t)+r-pop((marks&~b)&v.m);
           best=mx(best,q);
        }
      }
   }
   return best;
}
static int mandatory(int x,int y,int n,int k,W marks,W obs){
   marks&=~obs;
   int best=-999,g=y-x;W fixes=bit(x)|bit(y);
   for(int u=0;u<cz[x][y];u++){
      Levy v=charge[x][y][u];
      best=mx(best,v.bonus-pop(v.m|obs));
   }
   if(!marks)return best;
   for(int d=1;d<=g;d++)if(g%d==0){
      int len=mx(k-1,g/d+1);
      if(d*(len-1)>=n)continue;
      int lo=mx(0,len-1-(n-1-x)/d);
      int hi=mn(len-1-g/d,x/d);
      if(lo>hi)continue;
      W b=(ray[d][len]<<(x-hi*d));
      for(int i=hi;i>=lo;i--,b<<=d){
        if(!(marks&~b))continue;
        W t=(b&~fixes)|obs;
        int r=pop(marks&~b);
        for(int u=0;u<cz[x][y];u++){
           Levy v=charge[x][y][u];
           int q=v.bonus-pop(v.m|t)+r-pop((marks&~b)&v.m);
           best=mx(best,q);
        }
      }
   }
   return best;
}
static void init(int n){
 if(lastN==n)return;
 for(int i=1;i<n;i++)for(int j=1;(j-1)*i<n;j++)ray[i][j]=ray[i][j-1]|bit((j-1)*i);
 int wt[64];for(int i=1;i<n;i++)wt[i]=width(i);
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
   plan(n,x,y);int *v=price[x][y];v[0]=0;
   for(int t=0;t<n;t++)v[t+1]=v[t]+wt[gc(y-x,t-x)];
 }
 lastN=n;
}
}
using W=unsigned long long;int max(int x,int y){return x<y?y:x;}int min(int x,int y){return x<y?x:y;}
int mn(int a,int b,int c){return min(a,min(b,c));}int mx(int a,int b,int c){return max(a,max(b,c));}
W bit(int x){return 1ULL<<x;}W less(int x){return bit(x)-1;}W rng(int x,int y){return less(y+1)^less(x);}
int card(W x){return __builtin_popcountll(x);}int low(W x){return __builtin_ctzll(x);}int high(W x){return 63-__builtin_clzll(x);}
int C(int n){return n*(n-1)/2;}
bool ap(W s){if(!s)return false;s>>=low(s);if(s==1)return true;int d=low(s-1);return ((s-1)&~(s<<d))==0;}
int eta(int K,int x,int y,int n,int c){
  if(y<x)return eta(K,y,x,n,c);
  int g=y-x;
  if(x<g||n-1-y<g)return 0;
  if((K==4||K==5)&&(g==6||g==12||g==18))return 1;
  if(K==6&&g==12)return 1;
  return 0;
}
struct Save { W marks,obs;int x,y,n,k,hull,fixed; };
static Save cache[262144];


static W accepted[12000][128];
struct Clip { W span;int a,b; };
static Clip partners[1100000];
static int lower[12000],upper[12000];
struct Receipt {W a[2][2],b[3];int late,loss2,loss3,age;};
static int epoch;static Receipt receipts[900000];
static W shapes[100000];
struct Board{
 int imposed,spent,idx[4],res[4];
 W chosen[4];
 bool clears(W s){
    return (!chosen[2]||ap(chosen[2]&s))&&(!chosen[3]||ap(chosen[3]&s));
 }
 bool protectedBy(int i,int j,int k){
    W t=bit(i)|bit(j)|bit(k);
    return !(t&~chosen[2])||!(t&~chosen[3]);
 }

 int n,h,c,p,goal,ct,limit;const int* guard;
 int Left[64],Right[64],lB[64],rB[64],S[64][64],Q[64][64];
 int possible[64],stack[64],left[64],right[64],free[64][64],allow[64][64],cost[64][64],hit[64][4],rows[64][4],inside[64],through[64],exception[64],open[64][64],owed[64][64];
 int bad[64],degree[64],height[64];int worst[16];
 int area(int x,int y){return x<0||y>=n?0:S[min(x,p)][max(y,p)];}
 int uncovered(int x,int y){return x<0||y>=n?0:Q[min(x,p)][max(y,p)];}
 int largest(int x,int y){return right[min(x,y)];}
 int smallest(int x,int y){return left[max(x,y)];}
 int pairfree(int x,int y){return largest(x,y)>=max(x,y)&&smallest(x,y)<=min(x,y);}
 int twiceUp[64][64], outside[64][64];W marks[64][64];int staticCap[64][64][12];
 struct Core {int i,j,u,v,l,r,d;W marks,half;};
 Core core[12000];int count;
 W grids[5000];
 int begin[64][64],end[64][64],capacity[64],budget;
 short known[170000];const int *clip;int offset;
 void setupgrid(){
   imposed=1;spent=0;chosen[2]=chosen[3]=0;epoch++;

   int k=0;
   for(int d=2;3*d<n;d++){
      capacity[d]=0;
      for(int r=0;r<d;r++){
          begin[d][r]=k;
          for(int i=r;i<=p;i+=d){
             W s=0;
             for(int j=i;j<n;j+=d){
                s|=bit(j);
                if(j<p||j-i<3*d||(!(s&bit(c))&&j-i<(h-1)*d))continue;
                grids[k++]=s;
             }
          }
          end[d][r]=k;
          if(d<=3)
             for(int a=begin[d][r];a<k;a++)for(int b=a+1;b<k;b++)if(card(grids[b])>card(grids[a])){
                W x=grids[a];grids[a]=grids[b];grids[b]=x;
             }
          capacity[d]=max(capacity[d],k-begin[d][r]);
      }
   }
   for(int i=0;i<170000;i++)known[i]=0;
 }
 int extra(W s){
    int t=0;
    for(int d=2;3*d<n;d++){
       int hit=0;
       for(int r=0;r<d;r++){
          if(end[d][r]-begin[d][r]<=hit)continue;
          int u=0;
          for(int j=begin[d][r];j<end[d][r];j++)u+=ap(grids[j]&s);
          hit=max(hit,u);
       }
       t+=capacity[d]-hit;
    }
    return t;
 }
 int current(W s,int ix){
    Receipt& e=receipts[ix];
    if(e.age!=epoch){
       e.age=epoch;e.late=0;
       for(int d=2;d<=3;d++){
          int mx=0;
          for(int r=0;r<d;r++){
             W a=0,b=0;
             for(int j=begin[d][r];j<end[d][r];j++)if(ap(grids[j]&s)){
                int k=j-begin[d][r];
                if(k<64)a|=bit(k);else b|=bit(k-64);
             }
             mx=max(mx,card(a)+card(b));
             if(d==2)e.a[r][0]=a,e.a[r][1]=b;else e.b[r]=a;
          }
          if(d==2)e.loss2=capacity[d]-mx;else e.loss3=capacity[d]-mx;
       }
       for(int d=4;3*d<n;d++){
          int mx=0;
          for(int r=0;r<d;r++){
             if(end[d][r]-begin[d][r]<=mx)continue;
             int count=0;
             for(int j=begin[d][r];j<end[d][r];j++)count+=ap(grids[j]&s);
             mx=max(mx,count);
          }
          e.late+=capacity[d]-mx;
       }
    }
    int debit=e.late;
    for(int d=2;d<=3;d++){
       if(d>imposed){debit+=d==2?e.loss2:e.loss3;continue;}
       if(!chosen[d])continue;
       int r=res[d],k=idx[d]-begin[d][r];
       W a=d==2?e.a[r][0]:e.b[r],b=d==2?e.a[r][1]:0;
       W m=k<64?a:b;
       if(!(m&bit(k%64)))return n*n;
       debit+=end[d][r]-idx[d]-card(m&~less(k%64))-(k<64?card(b):0);
    }
    return debit;
 }
 int debt(W s,int ix){
    if(imposed>1)return current(s,ix)+rejected[high(s&less(p+1))+1][low(s&~less(p))];

    if(!known[ix])known[ix]=1+extra(s);
    return known[ix]-1+rejected[high(s&less(p+1))+1][low(s&~less(p))];
 }
 void support(int q,W P,W labels){
   W total[12]={};
   for(int d=2;3*d<n;d++){
      if(!capacity[d])continue;
      W best[9];
      for(int k=0;k<9;k++)best[k]=~W(0);
      for(int r=0;r<d;r++){
         if(end[d][r]==begin[d][r])continue;
         int off=capacity[d]-(end[d][r]-begin[d][r]);
         W f[9];
         for(int k=0;k<9;k++)f[k]=(off&(1<<k))?~W(0):0;
         for(int j=begin[d][r];j<end[d][r];j++){
            W Q=grids[j],R=Q&P,add=0;
            if(!R)add=~Q;
            else if(R&(R-1)){
                int a=low(R),b=high(R),step=low(R&(R-1))-a;
                add=Q;
                if(a>=step)add&=~bit(a-step);
                if(b+step<n)add&=~bit(b+step);
                if(b-a==step&&!(step%2))add&=~bit(a+step/2);
            }
            add&=labels;
            for(int u=0;add;u++){W w=f[u]&add;f[u]^=add;add=w;}
         }
         W take=0;
         for(int k=0;k<9;k++)take=(take&~(f[k]^best[k]))|(best[k]&~f[k]);
         for(int k=0;k<9;k++)best[k]=(best[k]&~take)|(f[k]&take);
      }
      W carry=0;
      for(int k=0;k<9||carry;k++){
         W u=total[k],v=k<9?best[k]:0;
         total[k]=u^v^carry;
         carry=(u&v)|(u&carry)|(v&carry);
      }
   }
   for(int j=0;j<128;j++)accepted[q][j]=0;
   for(W s=labels;s;s&=s-1){
      int z=low(s),fee=0;
      for(int j=0;j<12;j++)fee+=((total[j]>>z)&1)<<j;
      if(fee<128)accepted[q][fee]|=bit(z);
   }
   for(int j=1;j<128;j++)accepted[q][j]|=accepted[q][j-1];
 }
 void init(){
    setupgrid();
    shapeCount=0;
    for(int i=0;i<=n;i++){
       choose3[i]=i*(i-1)*(i-2)/6;
       choose4[i]=choose3[i]*(i-3)/4;
    }
    count=0;offset=0;
    for(int d=1;2*d<n;d++)for(int a=0;a<d;a++){
       for(int i=a;i+d<n;i+=d)for(int j=a+d*((n-1-a)/d);j>i;j-=d){
          bool rooted=(c>=i&&c<=j&&(c-i)%d==0);
          int k=rooted?4:h;
          W marks=0,half=0;
          int l=-1,r=n;
          if(j-i>=(k-2)*d){
             marks=less(n)&~bit(c);
             for(int z=i;z<=j;z+=d){
                marks&=~bit(z);
                if(z<=p)l=max(l,z);
                if(z>=p)r=min(r,z);
                if(!(d%2)&&z!=j)half|=bit(z+d/2);
             }
             if(i>=d)marks&=~bit(i-d);
             if(j+d<n)marks&=~bit(j+d);
             if(l<0)marks&=less(p+1);
             if(r>=n)marks&=~less(p);
          }
          lower[count]=offset;
          if(marks){
             for(int x=i;x<j;x+=d)for(int y=x+d;y<=j;y+=d){
                 if(rooted&&x!=c&&y!=c)continue;
                 W m=(x+y)%2==0?bit((x+y)/2):0;
                 for(int step=2*d;step<=y-x;step+=d)if((y-x)%step==0){
                    int a=x-step*(1+(x-i)/step),b=y+step*(1+(j-y)/step);
                    if(a>=0)m|=bit(a);
                    if(b<n)m|=bit(b);
                 }
                 partners[offset++]={m,x,y};
             }
             W P=0;
             for(int z=i;z<=j;z+=d)P|=bit(z);
             support(count,P,marks);
          }
          upper[count]=offset;
          core[count++]={i,j,i>=d?i-d:-1,j+d<n?j+d:-1,l,r,d,marks,half};
       }
    }
 }
 int required[66];
 int rejected[66][66];
 int registerPairs(){
    W used[64]={};
    int count=0;
    for(int i=0;i<=min(p,c);i++)for(int j=max(c,p);j<n-Right[i];j++)if(j-i>=3){
       int x=i==c?j-1:i,y=j==c?i+1:j;
       if(right[min(x,c)]>=max(y,c)||protectedBy(c,x,y))continue;
       used[x]|=bit(y);count++;
    }
    for(int d=2;3*d<n;d++){
       int r=c%d;
       int usedCap=0;
       for(int i=0;i<d;i++)if(i!=r)usedCap=max(usedCap,end[d][i]-begin[d][i]);
       int start=begin[d][r],need=end[d][r]-start-usedCap;
       if(d<=imposed){
           if(!chosen[d]||res[d]!=r)continue;
           start=idx[d];need=end[d][r]-start;
       }
       for(int i=start;i<end[d][r]&&need>0;i++){
          W cell=grids[i];if(!(cell&bit(c)))continue;
          int a=low(cell),b=high(cell),x=a==c?b-d:a,y=b==c?a+d:b;
          if((used[x]&bit(y))||right[min(x,c)]>=max(y,c)||protectedBy(c,x,y))continue;
          used[x]|=bit(y);count++;need--;
       }
    }
    return count;
 }
 bool feasible(W s){
    int u=high(s&less(p+1)),v=low(s&~less(p));
    return u>=required[v]&&clears(s);
 }

 W keep[66][66];
 void fill(int room){
    for(int j=p;j<=n;j++){
        int k=-1;
        for(int i=0;i<=p;i++)if(right[i]>=p&&uncovered(i,j)==0)k=max(k,right[i]);
        required[j]=-1;
        if(k>=0){
           int q=0;while(q<p&&uncovered(q,k)==0)q++;
           required[j]=q;
        }
    }
    for(int i=-1;i<=p;i++)for(int j=p;j<=n;j++){
       rejected[i+1][j]=uncovered(p,p)-uncovered(i,p)-uncovered(p,j)+uncovered(i,j);
       if(i<required[j])rejected[i+1][j]=n*n;
       keep[i+1][j]=~W(0);
    }
    int l=0,r=0;
    for(int j=p;j<=n;j++){
        while(l<p&&rejected[l+1][j]>room)l++;
        for(int i=-1;i<=p;i++)if(rejected[i+1][j]>room)keep[i+1][j]&=~less(l);
    }
    r=n-1;
    for(int i=-1;i<=p;i++){
        while(r+1<n&&rejected[i+1][r+1]<=room)r++;
        while(r>p&&rejected[i+1][r]>room)r--;
        for(int j=p;j<=n;j++)if(rejected[i+1][j]>room)keep[i+1][j]&=less(r+1);
    }

    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)marks[i][j]=twiceUp[i][j]=0;
    for(int q=0;q<count;q++){
       auto& t=core[q];int i=t.i,j=t.j,d=t.d;
       W w=t.marks;
       if(w){
          if(room+spent<128)w&=accepted[q][room+spent];
          w&=keep[t.l+1][t.r];
          int t0=room+spent-rejected[t.l+1][t.r];
          if(t0<128){
             W centre=t.l<t.r?(less(t.r)&~less(t.l+1)):0;
             w&=centre|(t0<0?0:accepted[q][t0]);
          }
          for(int z=i;w&&z<j;z+=d)if(right[z]>=z+d){
             int b=j-d;while(right[b]<b+d)b-=d;
             W overlap=rng(left[z+d],right[b]);
             W m=w&overlap&t.half;
             w&=~overlap;
             while(m){
                int v=low(m);m&=m-1;
                int a=v-d-d/2,e=v+d+d/2;
                if((a<i||right[a]<v)&&(e>j||right[v]<e))w|=bit(v);
             }
             break;
          }
       }
       if(!w)continue;
       if(imposed>1){
          W mask=0;for(int k=i;k<=j;k+=d)mask|=bit(k);
          for(W p=w;p;p&=p-1){
             int z=low(p);
             if(debt(mask|bit(z),170000+q*52+z)>room)w&=~bit(z);
          }
       }
       if(!w)continue;
       for(int v=lower[q];v<upper[q];v++){
          auto u=partners[v];
          marks[u.a][u.b]|=w&~u.span;
          twiceUp[u.a][u.b]+=card(w&u.span);
       }
    }
 }
 void fees(){
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
      int g=y-x;bool root=x==c||y==c;
      int k=root?4:h,m=root?n:n-1;
      W w=marks[x][y],occ=root?0:bit(c);
      if(2*x>=y)occ|=bit(2*x-y);
      if(2*y-x<n)occ|=bit(2*y-x);
      if(!(g%2))occ|=bit((x+y)/2);
      w&=~occ;
      if(pairfree(x,y))occ|=rng(left[y],right[x]);
      for(int d=2;d<=imposed;d++)if((chosen[d]&bit(x))&&(chosen[d]&bit(y)))occ|=chosen[d];
      occ&=~(bit(x)|bit(y));
      W hash=w*879674581ULL+occ*15485863ULL+unsigned(317*x+7919*y);
      auto& entry=cache[(hash^(hash>>18)^(hash>>36))&262143];
      if(entry.n!=n||entry.k!=k||entry.x!=x||entry.y!=y||entry.marks!=w||entry.obs!=occ){
         entry={w,occ,x,y,n,k,mark::hullmark(x,y,n,k,w,tax[n*x+y]),mark::mandatory(x,y,n,k,w,occ)};
      }
      int cap=(n-2+entry.fixed)/2;
      outside[x][y]=cap;
      int all=min(m-2+entry.hull,m-k+2+card(w)+twiceUp[x][y]+clip[n*k+g]);
      int raw=m-k+1+eta(k,x,y,n,c);
      for(int j=0;j<=10;j++)staticCap[x][y][j]=min(raw-j,(all-j)/2);
   }
 }
 int gate(int x,int y,int j){return x<y?staticCap[x][y][j]:staticCap[y][x][j];}
 void panel(){
   for(int i=0;i<=p;i++)for(int j=n-1;j>=p;j--){
      int d=j-i+1;int e=d>=4&&((i<=c&&j>=c)||d>=h);
      S[i][j]=e+area(i-1,j)+area(i,j+1)-area(i-1,j+1);
   }
 }
 bool set(int r,int a,int b){return a>=0&&b<n&&pairfree(a,b)&&smallest(a,b)<=r&&r<=largest(a,b);}
 bool may(W a){
   if(low(a)>p||high(a)<p||!clears(a))return false;
   if(ap(a))return true;
   int x=low(a);a&=a-1;int y=low(a);a&=a-1;
   for(;a;a&=a-1) {
      int z=low(a);
      if(y-x!=z-y&&right[x]>=z)return false;
      x=y;y=z;
   }
   return true;
 }
 void add(W s,int x){
    if(!may(s))return;
    if(x!=c&&s&bit(c))return;
    exception[x]++;
 }
 void setup(int i,int* vals,int* top){
   for(int j=0;j<i;j++){
      int a=vals[j];
      for(int k=0;k<3;k++)if(a>top[k]){int b=top[k];top[k]=a;a=b;}
   }
 }
 int rootrate(int x,int count){
   int k=0,result=0;
   for(int i=0;i<count;i++){
      int t=0;
      for(int y=0;y<n;y++)if(y!=x&&(x==c||y!=c)){
         int pay=min(cost[x][y],allow[x][y]-i);
         int j=k++;
         while(j>0&&stack[j-1]<pay){stack[j]=stack[j-1];j--;}
         stack[j]=pay;
      }
      result+=stack[0];k=0;
   }
   return result;
 }
 int degree4[64],shapeCount,merit;
 int val(int x,int y,int j){return min(cost[x][y],gate(x,y,j));}
 int choose3[64],choose4[64];
 int netR,rcap[64],fourth,rcapPair[64][64],netPair[64][64],net[64];
 bool banned(W t,int x){
    return (t&bit(x))&&!(t&bit(c))&&card(t)==4;
 }
 int barring(int x){
    int loss=0;W pair=bit(c)|bit(x);
    for(int i=0;i<=p;i++){
       int j=i+3;
       if(j>=p&&j<n-Right[i]&&banned(rng(i,j),x))loss++;
    }
    for(int d=2;3*d<n;d++){
      if(d<=imposed){
         if(!chosen[d])continue;
         if(banned(chosen[d],x))return n*n;
         for(int t=idx[d];t<end[d][res[d]];t++)loss+=banned(grids[t],x);
      }else{
         int mx=0;
         for(int r=0;r<d;r++){
            int z=0;
            for(int t=begin[d][r];t<end[d][r];t++)z+=!banned(grids[t],x);
            mx=max(mx,z);
         }
         loss+=capacity[d]-mx;
      }
    }
    return loss;
 }
 bool barred(W t,W x){
    return card(t)==4&&card(t&x)<2;
 }
 int forbidden(W x){
    int loss=0;
    for(int i=0;i<=p;i++){
       int j=i+3;
       if(j>=p&&j<n-Right[i]&&barred(rng(i,j),x))loss++;
    }
    for(int d=2;3*d<n;d++){
      if(d<=imposed){
         if(!chosen[d])continue;
         if(barred(chosen[d],x))return n*n;
         for(int t=idx[d];t<end[d][res[d]];t++)loss+=barred(grids[t],x);
      }else{
         int mx=0;
         for(int r=0;r<d;r++){
            int z=0;
            for(int t=begin[d][r];t<end[d][r];t++)z+=!barred(grids[t],x);
            mx=max(mx,z);
         }
         loss+=capacity[d]-mx;
      }
    }
    return loss;
 }
 struct Item {W H;int debt,cap,index;};
 static Item *candidate(){
    static Item opt[100000];return opt;
 }
 void estimateRoot(){
    Item *opt=candidate();
    int adj[64];
    int best=0;netR=0;fourth=0;
    for(int x=0;x<n;x++)if(x!=c){
       rcap[x]=net[x]=-10000;adj[x]=0;
       for(int y=0;y<n;y++)rcapPair[x][y]=netPair[x][y]=-10000;
       for(int j=0;j<4;j++)adj[x]+=val(c,x,j);
    }
    auto insert=[&](W H,int a,int b,int i,int e){
       if(!feasible(H))return;
       int j=a+C(b)+choose3[i]+choose4[e];
       int fee=current(H,800000+j)+rejected[high(H&less(p+1))+1][low(H&~less(p))];
       if(fee>budget)return;
       int sum=adj[a]+adj[b]+adj[i]+adj[e];
       int cap=min(through[c],sum/4);
       opt[fourth++]={H,fee,cap,j};
       best=max(best,cap);
       netR=max(netR,cap-fee);
       int arr[4]={a,b,i,e};
       for(int t=0;t<4;t++){
          int x=arr[t];rcap[x]=max(rcap[x],cap);net[x]=max(net[x],cap-fee);
          for(int m=t+1;m<4;m++){
             int y=arr[m];
             rcapPair[x][y]=max(rcapPair[x][y],cap);
             netPair[x][y]=max(netPair[x][y],cap-fee);
          }
       }
    };
    W labels=less(n)&~bit(c);
    for(int a=0;a<=p;a++)if(a!=c)for(int b=a+1;b<n-2;b++)if(b!=c){
       W next=labels&~less(b+1);
       if(right[a]>b)next&=~less(right[a]+1)|(2*b-a<n?bit(2*b-a):0);
       for(;next;next&=next-1){
          int i=low(next);
          W ends=labels&~less(max(p,i+1));
          if(right[b]>i)ends&=~less(right[b]+1)|(2*i-b<n?bit(2*i-b):0);
          for(;ends;ends&=ends-1)insert(bit(a)|bit(b)|bit(i)|bit(low(ends)),a,b,i,low(ends));
       }
    }
    through[c]=best;
 }
 bool hard(int A){
    int need=goal-A+1,r=through[c];
    for(int x=0;x<n;x++)if(x!=c){
       int m=degree4[x];if(m+r+n-1<need)continue;
       int lim=barring(x);
       if(r+m+n-1<need+lim||lim>budget)continue;
       W possible=0;
       int tc[64],uc[64],rc[64];
       for(int y=0;y<n;y++)if(y!=x&&y!=c) {
          W t=bit(c)|bit(x)|bit(y);
          if(may(t)&&feasible(t)){
             tc[y]=debt(t,150000+min(x,y)*52+max(x,y));
             if(tc[y]<=budget)possible|=bit(y);
          }
          uc[y]=0;rc[y]=0;
          for(int j=0;j<4;j++){
             uc[y]+=min(val(x,y,j),n-5-j+eta(5,x,y,n,c));
             rc[y]+=val(c,y,j);
          }
       }
       if(card(possible)<2)continue;
       Item* opt=candidate();
       for(int i=0;i<fourth;i++){
          auto b=opt[i];int j=b.index;W H=b.H;
          if(H&bit(x))continue;
          W q=possible&H;
          int t=card(q);if(t<2)continue;

          int small=0,root=0;
          for(W s=H;s;s&=s-1){small+=uc[low(s)];root+=rc[low(s)];}
          int cap=min(small/4,m)+min(root/4,r);
          if(cap+n-1<need+lim)continue;
          int debt=b.debt;
          int price=max(debt,lim);
          if(price>budget||cap+n-1<need+price)continue;
          for(W s=q;s;s&=s-1)for(W w=s&(s-1);w;w&=w-1){
             int a=low(s),b=low(w),greatest=mx(price,tc[a],tc[b]);
             int upper=min(n-1,t+val(a,b,1));
             if(cap+upper>=need+greatest){worst[2]=3;worst[3]=x;worst[4]=j;return true;}
          }
       }
    }
    return false;
 }

 int singles(int x,int j,int require4=0){
   int target=x==c||require4?4:3;
   int total=0,k=0;
   for(int y=0;y<n;y++)if(y!=x&&(x==c||y!=c)) {
       if(allow[x][y]<=0)continue;
       int s=0;
       for(int v=0;v<target;v++)s+=min(cost[x][y],gate(x,y,j+v));
       int i=k++;
       while(i>0&&stack[i-1]<s){stack[i]=stack[i-1];i--;}
       stack[i]=s;
   }
   for(int i=0;i<target;i++)total+=stack[i];
   return total/target;
 }
 int miss(int i,int j){
    int m=mn(c,i,j),M=mx(c,i,j);
    if(m>p||M<p)return n*n;
    if(i==p||j==p||c==p)return 0;
    int a=mn(c>p?c:n,i>p?i:n,j>p?j:n),b=mx(c<p?c:-1,i<p?i:-1,j<p?j:-1);
    // Eligible candidates with b<left<=p and p<=right<a.
    return uncovered(p,p)-uncovered(b,p)-uncovered(p,a)+uncovered(b,a);
 }
 int unionwide(){
   int best=-10000;
   for(int x=0;x<n;x++)if(x!=c){
      int count=0;
      for(int y=0;y<n;y++)if(x!=y&&y!=c){
         if(!may(bit(c)|bit(x)|bit(y)))continue;
         count++;
         if(x>y)continue;
         int u=min(degree[x]+height[y],degree[y]+height[x])+1;
         if(u>best){best=u;worst[2]=0;worst[3]=x;worst[4]=y;}
      }
      if(count>=2&&degree4[x]+min(n-1,count+n-h)>best){best=degree4[x]+min(n-1,count+n-h);worst[2]=1;worst[3]=x;worst[4]=-1;}
      if(may(bit(c)|bit(x))&&1+degree[x]+count>best){best=1+degree[x]+count;worst[2]=2;worst[3]=x;worst[4]=-1;}
   }
   return best;
 }
 int rate[64][64][4],both[64][64];

 // Extra omissions of mandatory progression intersections, including
 // a nearest single-hit convention for size-four rows when S is given.
 int joint(W Y,W Z,W H,W S=0){
    auto yes=[&](W m)->bool {
        if((Y&&!ap(m&Y))||(Z&&!ap(m&Z))||(H&&!ap(m&H)))return false;
        if(S&&card(m)==4&&card(S&m)==1){
           int x=low(S&m);if(max(x-p,p-x)<max(c-p,p-c))return false;
        }
        return true;
    };
    int debt=0;
    for(int i=0;i<=p;i++)for(int j=max(p,i+3);j<n-Right[i];j++){
        W m=rng(i,j);
        if(!(m&bit(c))&&card(m)<h)continue;
        debt+=!yes(m);
    }
    for(int d=2;3*d<n;d++){
        if(d<=imposed){
            if(!chosen[d])continue;
            if(!yes(chosen[d]))return n*n;
            for(int j=idx[d]+1;j<end[d][res[d]];j++)debt+=!yes(grids[j]);
        }else{
            int mx=0;
            for(int r=0;r<d;r++){
                int count=0;
                if(end[d][r]-begin[d][r]<=mx)continue;
                for(int j=begin[d][r];j<end[d][r];j++)count+=yes(grids[j]);
                mx=max(mx,count);
            }
            debt+=capacity[d]-mx;
        }
    }
    return debt;
 }
 bool cross(int x,int y,int a,int b,int d,int cap,int debt,int need){
    int w[3]={a,b,d};
    int g=0;
    for(int i=0;i<3;i++)g+=both[x][w[i]]+both[y][w[i]];
    g=min(g/6,cap);
    if(g+through[c]<need+debt)return false;
    for(int k=0;k<2;k++)for(int j=0;j<3;j++)for(int l=0;l<3;l++)if(l!=j){
       int v[3]={w[j],w[l],w[3-j-l]},z=0;
       for(int i=0;i<3;i++)z+=rate[k?x:y][v[i]][i]+rate[k?y:x][v[i]][1+i];
       g=min(g,z);
    }
    if(g+through[c]<need+debt)return false;
    W Y=bit(c)|bit(a)|bit(b)|bit(d);
    int fee=max(debt,this->debt(Y,(a*52+b)*52+d));
    if(fee>budget||g+through[c]<need+fee)return false;
    auto *opt=candidate();
    int u=max(c-p,p-c);
    for(int j=0;j<fourth;j++){
       auto H=opt[j];int bill=max(fee,H.debt);
       if(g+H.cap<need+bill)continue;
       W inter=H.H&(bit(x)|bit(y));
       if(!inter)continue;
       if(card(inter)==1&&max(low(inter)-p,p-low(inter))<u)continue;
       if(!ap(H.H&Y))continue;
       W S=bit(c)|bit(x)|bit(y);
       if(g+H.cap<need+joint(Y,S,H.H,S))continue;
       return true;
    }
    return false;
 }
 int five(int x,int y,int j){
    return min(rate[x][y][j],n-5-j+eta(5,x,y,n,c));
 }
 int paired(int len,int target){
    W permitted[64]={};
    for(int x=0;x<n;x++)if(x!=c)for(int y=0;y<n;y++)if(y!=x&&y!=c){
       for(int j=0;j<4;j++)rate[x][y][j]=min(cost[x][y],gate(x,y,j));
       both[x][y]=rate[x][y][0]+2*rate[x][y][1]+2*rate[x][y][2]+rate[x][y][3];
       W T=bit(x)|bit(y)|bit(c);
       if(may(T)&&(budget>=100||debt(T,150000+min(x,y)*52+max(x,y))<=budget))permitted[x]|=bit(y);
    }
    int best=-10000,raw=-10000;
    for(int x=0;x<n;x++)if(x!=c){
       W q=permitted[x];
       int t=card(q);
       if(may(bit(x)|bit(c))&&rcap[x]>=0&&max(x-p,p-x)>=max(c-p,p-c)){
          raw=max(raw,degree[x]+1+t);
          int cap=degree[x]+1+t+min(net[x],rcap[x]-debt(bit(c)|bit(x),145000+x))-through[c];
          if(cap>best){best=cap;worst[2]=2;worst[3]=x;worst[4]=cap;}
       }
       if(t>=2&&degree4[x]+n-1>best){
          if(degree4[x]+n-1<=target){raw=max(raw,degree4[x]+n-1);continue;}
          int mx=0,net=-10000;
          for(W s=q;s;s&=s-1)for(W u=s&(s-1);u;u&=u-1){
             int y=low(s),z=low(u);
             int w=rate[y][z][1],A=debt(bit(c)|bit(x)|bit(y),150000+min(x,y)*52+max(x,y)),B=debt(bit(c)|bit(x)|bit(z),150000+min(x,z)*52+max(x,z));
             mx=max(mx,w);net=max(net,w-max(A,B));
          }
          raw=max(raw,degree4[x]+min(n-1,t+mx));
          int cap=min(degree4[x]+min(n-1,t+net)+rcap[x],degree4[x]+min(n-1,t+mx)+this->net[x])-through[c];
          if(cap>best){best=cap;worst[2]=1;worst[3]=x;worst[4]=cap;}
       }
    }
    int coarse=raw;
    for(int x=0;x<n;x++)if(x!=c)for(W q=permitted[x]&~less(x+1);q;q&=q-1){
       int y=low(q);
       coarse=max(coarse,min(degree[x]+height[y],degree[y]+height[x])+1);
    }
    worst[7]=coarse;
    if(best>target||coarse<=target)return max(best,coarse);
    for(int x=0;x<n;x++)if(x!=c)for(W q=permitted[x]&~less(x+1);q;q&=q-1){
       int y=low(q),simple=min(degree[x]+height[y],degree[y]+height[x]);
       if(simple+1<=target)continue;
       int D=debt(bit(c)|bit(x)|bit(y),150000+x*52+y);
       if(simple+1-D<=target)continue;
       int need=target+through[c];
       int a=-10000,b=-10000;
       int primary=max(c-p,p-c);
       int rcap1=rcapPair[x][y],net1=netPair[x][y];
       if(max(x-p,p-x)>=primary)rcap1=max(rcap1,rcap[x]),net1=max(net1,net[x]);
       if(max(y-p,p-y)>=primary)rcap1=max(rcap1,rcap[y]),net1=max(net1,net[y]);
       if(simple+min(net1,rcap1-D)<need)continue;
       for(int k=0;k<len;k++){
          int u=wa[k],v=wb[k],w=wd[k];
          W mask=bit(u)|bit(v)|bit(w);
          if(!(mask&(bit(x)|bit(y)))){
              if(cross(x,y,u,v,w,simple,D,need)){
                  worst[2]=5;worst[3]=x*100+y;worst[4]=u*10000+v*100+w;return coarse;
              }
          }else if(!(mask&bit(x))){
             if(u==y)u=w;if(v==y)v=w;
             a=max(a,min(five(x,u,1)+five(x,v,2),five(x,v,1)+five(x,u,2)));
          }else if(!(mask&bit(y))){
             if(u==x)u=w;if(v==x)v=w;
             b=max(b,min(five(y,u,1)+five(y,v,2),five(y,v,1)+five(y,u,2)));
          }
       }
       if(max(x-p,p-x)<primary||max(y-p,p-y)<primary)continue;
       int g=min(simple,a+b+rate[x][y][0]);
       if(g+min(netPair[x][y],rcapPair[x][y]-D)<need)continue;
       int fourcost=forbidden(bit(c)|bit(x)|bit(y));
       if(g+min(netPair[x][y],rcapPair[x][y]-max(D,fourcost))>=need){
          worst[2]=6;worst[3]=x;worst[4]=y;return coarse;
       }
    }
    worst[7]=coarse;return best;
 }
 W neighbours[64];int wa[24000],wb[24000],wd[24000];
 int four(){
    for(int a=0;a<n;a++)if(a!=c){
       neighbours[a]=0;
       for(int b=0;b<n;b++)if(b!=a&&b!=c){
          if(right[mn(a,b,c)]<mx(a,b,c)||ap(bit(a)|bit(b)|bit(c)))neighbours[a]|=bit(b);
       }
    }
    int k=0;
    for(int a=0;a<n;a++)if(a!=c&&min(a,c)<=p)for(W q=neighbours[a]&~less(a+1);q;q&=q-1){
        int b=low(q);
        W tr=neighbours[a]&neighbours[b]&~less(b+1);
        if(c<p)tr&=~less(p);
        if(right[a]>b)tr&=~less(right[a]+1)|(2*b-a<n?bit(2*b-a):0);
        for(;tr;tr&=tr-1){
           int d=low(tr);
           if(right[min(c,a)]>=max(c,d))continue;
           if(!feasible(bit(c)|bit(a)|bit(b)|bit(d)))continue;
           if(budget<100&&debt(bit(c)|bit(a)|bit(b)|bit(d),(a*52+b)*52+d)>budget)continue;
           wa[k]=a;wb[k]=b;wd[k++]=d;
        }
    }
    for(int d=1;3*d<n;d++)for(int i=0;i<4;i++){
        int a=c-i*d;
        if(a<0||a+3*d>=n||a>p||a+3*d<p)continue;
        W S=bit(a)|bit(a+d)|bit(a+2*d)|bit(a+3*d);
        if(!feasible(S))continue;
        W U=S&~bit(c);
        if(budget<100&&debt(S,(low(U)*52+low(U&(U-1)))*52+high(U))>budget)continue;
        wa[k]=a+(i==0)*d;wb[k]=a+(1+(i<=1))*d;wd[k++]=a+(2+(i<=2))*d;
    }
    return k;
 }
 void repair(int total,int target) {
    int b=0;for(int x=0;x<n;x++)if(x!=c)b=max(b,degree[x]);
    for(int x=0;x<n;x++)if(x!=c&&degree[x]+max(n,b+1)>target){
       int val[64][2];
       for(int t=0;t<n;t++)if(x!=t&&t!=c){
          int p=cost[x][t];
          int u=min(p,gate(x,t,1))+min(p,gate(x,t,2));
          val[t][0]=u+min(p,gate(x,t,0));val[t][1]=u+min(p,gate(x,t,3));
       }
       int cap=0,alt=0;
       for(int j=0;j<total;j++){
          int a=wa[j],b=wb[j],d=wd[j];
          if(x==a||x==b||x==d)continue;
          cap=max(cap,(val[a][0]+val[b][0]+val[d][0])/3);
          alt=max(alt,(val[a][1]+val[b][1]+val[d][1])/3);
          if(cap>=degree[x]&&alt>=height[x])break;
       }
       degree[x]=min(degree[x],cap);height[x]=min(height[x],cap);
    }
 }

 int excharge(int x,W mask) {
    int len=card(mask);
    if(!len)return 0;
    int total=0;
    for(W a=mask;a;a&=a-1){
       int y=low(a);for(int j=0;j<len;j++)total+=min(cost[x][y],gate(x,y,j));
    }
    return total/len;
 }
 int solo(int x,int L,int R,int stop) {
    int total=0,step=-1,residue=-1,bound=n;
    int size=x==c?4:h;
    for(int q=count-1;q>=0;q--){
       auto t=core[q];
       int i=t.i,j=t.j,d=t.d;
       if(i<L||j>R||j-i<(size-2)*d)continue;
       if(x!=c&&i<=c&&c<=j&&(c-i)%d==0)continue;
       if(min(i,x)>p||max(j,x)<p)continue;
       int r=i%d;
       if(d!=step||r!=residue){bound=n;step=d;residue=r;}
       if(j>bound)continue;
       W S=bit(x);
       for(int a=i;a<=j;a+=d)S|=bit(a);
       if(ap(S)||!may(S)||!feasible(S))continue;
       int loss=current(S,170000+52*q+x)+rejected[high(S&less(p+1))+1][low(S&~less(p))];
       if(loss>budget)continue;
       total++;bound=i;
       if(total>=stop)return total;
    }
    return total;
 }
 void exterior(){
    int high=-1;
    for(int i=0;i<=p;i++)if(right[i]>high){
       int b=high=right[i];
       if(i+n-b-1>7)continue;
       W out=less(n)&~rng(i,b);
       for(int x=0;x<n;x++){
          bool root=x==c;
          W ext=out&~bit(c)&~bit(x);
          int cap0=root?through[c]:degree[x];
          if(!root)cap0=max(cap0,degree4[x]);
          int cap=excharge(x,ext);
          if(out&bit(x)){
             if(cap>=cap0)continue;
             cap+=solo(x,i,b,cap0-cap);
          }
          if(root)through[c]=min(through[c],cap);
          else{degree[x]=min(degree[x],cap);height[x]=min(height[x],cap);degree4[x]=min(degree4[x],cap);}
       }
    }
 }
 int eval(int baseline, int room){
   for(int x=0;x<n;x++){left[x]=n;right[x]=-1;exception[x]=0;}
   for(int i=0;i<=p;i++)if(Left[i]<n-p){
       right[i]=n-1-Left[i];
       int y=right[i];
       for(int j=p;j<=y;j++)left[j]=min(left[j],i);
   }
   for(int i=0;i<=p;i++)left[i]=left[p];
   for(int j=p;j<n;j++)right[j]=right[p];
   for(int i=0;i<=p;i++)for(int j=n-1;j>=p;j--){
      int d=j-i+1;int e=d>=4&&((i<=c&&j>=c)||d>=h)&&n-1-j>=Right[i];
      Q[i][j]=e+uncovered(i-1,j)+uncovered(i,j+1)-uncovered(i-1,j+1);
   }
   budget=room;fill(room);fees();
   for(int x=0;x<n;x++){
     int avo=x!=c;
     int free=C(n-1-avo);
     for(int y=0;y<n;y++)if(y!=x&&(!avo||y!=c)){
        int i=min(x,y),j=max(x,y);
        int lim=outside[i][j];
        if(pairfree(i,j)){
            int a=left[j],b=right[i];
            lim=min(lim,n-1-b+a-(avo&&(c<a||c>b))+guard[i*n+j]);
            int t=max(0,b-y)-int(x>y&&x<=b)-int(avo&&c>y&&c<=b);
            free-=t;
        }
        cost[x][y]=lim;allow[x][y]=n-(avo?h:3)+eta(avo?h:4,x,y,n,c);
     }
     for(int d=-n/2;d<=n/2;d++)if(d&&x+d>=0&&x+d<n&&x+2*d>=0&&x+2*d<n){
        W z=bit(x)|bit(x+d)|bit(x+2*d);
        if(x-2*d>=0&&x-2*d<n)add(z|bit(x-2*d),x);
        if(x+4*d>=0&&x+4*d<n){
           int m=exception[x];W q=z|bit(x+4*d);
           add(q,x);
           if(exception[x]==m&&(avo?h:4)<=6&&x+6*d>=0&&x+6*d<n)add(q|bit(x+3*d)|bit(x+6*d),x);
        }
     }
     for(int d=2;d<=imposed;d++)if(chosen[d]&bit(x)){
        W a=chosen[d]&~bit(x)&(avo?~bit(c):~W(0));
        for(;a;a&=a-1)for(W b=a&(a-1);b;b&=b-1){
           int y=low(a),z=low(b);
           if(right[min(x,y)]>=max(x,z))continue;
           if(d==3&&!((bit(x)|bit(y)|bit(z))&~chosen[2]))continue;
           free--;
        }
     }
     inside[x]=(free+exception[x])/2;
     if(x==c){
       merit=free+exception[x];

       through[x]=min(inside[x],singles(x,0));
       through[x]=min(through[x],h*(n-3)-C(h)+(n<=36?1:2));
     }else{
       degree[x]=min(inside[x],singles(x,0));
       degree4[x]=min(inside[x],singles(x,0,1));
       height[x]=min(inside[x],singles(x,1));
     }
   }
   exterior();
   int best=unionwide();
   int v=through[c]+best+baseline-goal;
   if(v>0){
      merit-=registerPairs();
      v=min(v,merit+2*(best+baseline-goal)-1);
      if(v<=0)return 0;
      if(budget>250)return v;
      estimateRoot();
      if(!fourth||netR+best+baseline<=goal)return 0;
      if(hard(baseline)){worst[0]=v;worst[1]=through[c];worst[5]=best;worst[6]=baseline;return v;}
      int t=four();repair(t,goal-baseline-through[c]);
      for(int x=0;x<n;x++)if(x!=c)degree4[x]=max(x-p,p-x)<max(c-p,p-c)||rcap[x]<0?-10000:degree[x];
      best=paired(t,goal-baseline-through[c]);v=through[c]+best+baseline-goal;
      if(netR+worst[7]+baseline<=goal)return 0;
      if(v>0)v=min(through[c]+worst[7]+baseline-goal,merit+2*(worst[7]+baseline-goal)-1);

   }
   worst[0]=v;worst[1]=through[c];worst[5]=best;worst[6]=baseline;
   return v;
 }
 const int *tax;
 bool distribute(int d,int A,int upper){
    imposed=d;
    bool clear=true;
    for(int r=-1;r<d&&clear;r++){
       int b=r<0?0:begin[d][r],e=r<0?1:end[d][r];
       for(int j=b;j<e;j++){
          int loss=r<0?capacity[d]:capacity[d]-e+j;
          if(loss>=upper)break;
          res[d]=r;idx[d]=j;chosen[d]=r<0?0:grids[j];
          if(d==3&&chosen[2]&&chosen[3]&&!(chosen[2]&chosen[3]))continue;
          spent+=loss;
          int ret=upper-loss;
          for(int i=0;i<8;i++){
             int v=eval(A-loss,ret-1);
             if(v>=ret)break;
             ret=v;
             if(ret<=0)break;
          }
          if(ret>0&&(d==3||!distribute(d+1,A-loss,ret))){
             clear=false;
             worst[2]=max(0,worst[2]%1000000)+((d==2)?1000000:1000)*(100+100*r+j-b);
          }
          spent-=loss;
          if(!clear)break;
       }
    }
    chosen[d]=0;imposed=d-1;
    return clear;
 }
 int rec(int* hold){
    if(++ct>limit)return 0;
    int avail=0,weight=0;
    for(int i=0;i<=p;i++)avail+=Right[i];
    int A=area(p,p);
    for(int i=0;i<=p;i++){
       int j=n-Right[i];
       if(j<n)A-=area(i,j)-area(i-1,j);
    }
    int ret=h*(n-3)-C(h)+2+max(6*(n-h+1)+1,4*(n-h+1)+n)+A-goal;
    if(ret<=0)return 1;
    for(int t=0;t<4;t++){
       int w=eval(A,ret-1);
       if(w<=0)return 1;
       if(w>=ret)break;
       ret=w;
    }
    int previous[64];bool any=false;int row=0;
    for(int i=0;i<=p;i++){
       previous[i]=Left[i];
       if(Left[i]<n-p&&!uncovered(i,n-1-Left[i])){
           for(int a=0;a<i;a++)Left[a]=previous[a];
           return 1;
       }
       while(Left[i]>Right[i]&&uncovered(i,n-Left[i])>=ret){Left[i]--;any=true;row++;}
    }
    if(any){
       int z=rec(hold);for(int i=0;i<=p;i++)Left[i]=previous[i];return z;
    }
    if(weight==0){
       int undecided=0;for(int i=0;i<=p;i++)undecided+=Left[i]-Right[i];
       if(undecided<=(n<24?15:22)&&distribute(2,A,ret))return 1;
    }
    int x=-1,y=-1;
    for(int i=0;i<=p;i++)for(int j=Right[i];j<Left[i];j++) {
       int a=0,b=0;
       for(int k=0;k<=i;k++)a+=max(0,min(Left[k],j+1)-Right[k]);
       for(int k=i;k<=p;k++)b+=max(0,Left[k]-max(j,Right[k]));
       int fee=mn(a+b,2*min(a,b)+5,n*n);
       if(fee>weight){weight=fee;x=i;y=j;}
    }
    if(x<0){for(int j=0;j<7;j++)hold[j]=worst[j];for(int j=0;j<=p;j++)hold[7+j]=Left[j];return -1;}
    int buff[64];
    for(int i=0;i<=p;i++)buff[i]=Left[i];
    for(int i=x;i<=p;i++)Left[i]=min(Left[i],y);
    int z=rec(hold);
    for(int i=0;i<=p;i++)Left[i]=buff[i];
    if(z!=1)return z;
    for(int i=0;i<=p;i++)buff[i]=Right[i];
    for(int i=0;i<=x;i++)Right[i]=max(Right[i],y+1);
    z=rec(hold);
    for(int i=0;i<=p;i++)Right[i]=buff[i];
    return z;
 }
};
extern "C" int stair(int n,int h,int c,int p,int g,int limit,const int *guard,int *hold,int phi,const int* tax,const int* clip){
 if(n>40||n<22||h!=4||p<0||p>=n||c<0||c>=n)return -2;
 mark::init(n);Board b{};b.n=n;b.h=h;b.c=c;b.p=p;b.ct=0;b.goal=g;b.guard=guard;b.limit=limit;b.tax=tax;b.clip=clip;b.panel();
 int vmax=h*(n-3)-C(h)+2+max(6*(n-h+1)+1,4*(n-h+1)+n);
 if(b.area(p,p)+vmax<=g){hold[79]=0;return 1;}
 b.init();
 for(int i=0;i<=p;i++){b.Left[i]=n-p;b.Right[i]=0;}
 int a=b.rec(hold);hold[79]=b.ct;
 return a;
}
