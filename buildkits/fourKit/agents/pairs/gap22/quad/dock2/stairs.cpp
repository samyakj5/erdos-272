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
static int epoch;static Receipt receipts[800000];
struct Board{
 int imposed,spent,idx[4],res[4],lastR[4],lastJ[4];
 W chosen[4],span[4],prefix[4][2];int finish[4];
 bool joint(int d,W a,W b){
    return !chosen[d]||(prefix[d][0]&a)||(prefix[d][1]&b);
 }
 bool viable(W a,W b,W d){return joint(2,a,b)&&joint(3,d,0);}
 bool meets(W s,int d){
    if(!chosen[d])return true;
    if(!(s&chosen[d]))return false;
    for(int i=idx[d];i<finish[d];i++)if(ap(s&grids[i]))return true;
    return false;
 }
 bool clears(W s){
    return meets(s,2)&&meets(s,3);
 }
 bool protectedBy(int i,int j,int k){
    W t=bit(i)|bit(j)|bit(k);
    return !(t&~span[2])||!(t&~span[3]);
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
   lastR[2]=lastR[3]=-1;lastJ[2]=lastJ[3]=0;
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
                if(j<p||j-i<4*d||(!(s&bit(c))&&j-i<(h-1)*d))continue;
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
       if(!joint(d,a,b))return n*n;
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
    count=0;offset=0;
    for(int d=1;2*d<n;d++)for(int a=0;a<d;a++){
       for(int i=a;i+d<n;i+=d)for(int j=a+d*((n-1-a)/d);j>i;j-=d){
          bool rooted=(c>=i&&c<=j&&(c-i)%d==0);
          int k=rooted?5:h;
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
    for(int i=0;i<=min(p,c);i++)for(int j=max(c,p);j<n-Right[i];j++)if(j-i>=4){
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
 W locked[40][40], labels[40][40];
 void fees(){
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
      int g=y-x;bool root=x==c||y==c;
      int k=root?5:h,m=root?n:n-1;
      W w=marks[x][y],occ=root?0:bit(c);
      if(2*x>=y)occ|=bit(2*x-y);
      if(2*y-x<n)occ|=bit(2*y-x);
      if(!(g%2))occ|=bit((x+y)/2);
      w&=~occ;
      if(pairfree(x,y))occ|=rng(left[y],right[x]);
      for(int d=2;d<=imposed;d++)if((span[d]&bit(x))&&(span[d]&bit(y)))occ|=span[d];
      occ&=~(bit(x)|bit(y));
      locked[x][y]=occ;labels[x][y]=w;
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
      int d=j-i+1;int e=d>=5&&((i<=c&&j>=c)||d>=h);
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
 int singles(int x,int j){
   int target=x==c?h:3;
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
 int prices[64][64][5],netbox[64][64],merit;
 int adj[64],netR;
 int refined(){
    for(int x=0;x<n;x++)if(x!=c){
       int s=0;for(int i=0;i<h;i++)s+=min(cost[c][x],gate(c,x,i));
       adj[x]=s;
    }
    int raw=0,net=0;
    int cap=through[c];
    for(int i=0;i<=p;i++)if(i!=c)for(int j=p;j<n;j++)if(j!=c&&((i==p)==(j==p))){
       int d=rejected[i+1][j];if(d>budget)continue;
       W ok=less(n)&~bit(c)&~rng(i,j);
       if(i!=j&&pairfree(i,j)){
          int step=j-i;
          W mask=0;
          for(int y=i-step;y>=left[j]&&y!=c;y-=step)mask|=bit(y);
          for(int y=j+step;y<=right[i]&&y!=c;y+=step)mask|=bit(y);
          ok&=~rng(left[j],right[i])|mask;
       }
       W possible=ok|bit(i)|bit(j);
       if((chosen[2]&&!(possible&chosen[2]))||(chosen[3]&&!(possible&chosen[3])))continue;
       int cnt=h-(i==j?1:2);
       if(card(ok)<cnt)continue;
       int v=adj[i]+(i==j?0:adj[j]),len=0;
       for(W q=ok;q;q&=q-1){
          int a=adj[low(q)],k=len;
          if(k==cnt&&a<=stack[k-1])continue;
          while(k>0&&a>stack[k-1]){stack[k]=stack[k-1];k--;}
          stack[k]=a;len=min(len+1,cnt);
       }
       for(int k=0;k<cnt;k++)v+=stack[k];
       int u=min(v/h,cap);
       raw=max(raw,u);net=max(net,u-d);
       if(net>=cap){netR=cap;return cap;}
    }
    netR=net;return raw;
 }
 int admit(int x,int y,int position){return min(cost[x][y],gate(x,y,position));}
 int unionLoss(W x,W y,int a,int b){
   W q=x|bit(c),t=y|bit(c);
   int i=max(high(q&less(p+1)),high(t&less(p+1)));
   int j=min(low(q&~less(p)),low(t&~less(p)));
   return a+b-(uncovered(p,p)-uncovered(i,p)-uncovered(p,j)+uncovered(i,j));
 }
 int follow(int ca,int cb,W x,W y){
   int mx=0,total=0;
   x|=bit(c);y|=bit(c);
   for(int d=4;4*d<n;d++){
      mx=0;
      for(int r=0;r<d;r++)if(end[d][r]-begin[d][r]>mx){
          int v=0;
          for(int i=begin[d][r];i<end[d][r];i++)v+=ap(x&grids[i])&&ap(y&grids[i]);
          mx=max(mx,v);
      }
      total+=capacity[d]-mx;
   }
   return total-max(receipts[ca].late,receipts[cb].late);
 }
 int common(int ca,int cb,W x,W y){
   auto &a=receipts[ca],&b=receipts[cb];
   if(a.age!=epoch)current(x|bit(c),ca);
   if(b.age!=epoch)current(y|bit(c),cb);
   int fee=max(a.late,b.late);
   for(int d=2;d<=3;d++){
      if(d<=imposed){
         if(!chosen[d])continue;
         int r=res[d],k=idx[d]-begin[d][r];
         W w=d==2?a.a[r][0]&b.a[r][0]:a.b[r]&b.b[r],u=d==2?a.a[r][1]&b.a[r][1]:0;
         if(!joint(d,w,u))return n*n;
         fee+=end[d][r]-idx[d]-card((k<64?w:u)&~less(k%64))-(k<64?card(u):0);
      }else{
         int best=0;
         for(int r=0;r<d;r++){
            int val=d==2?card(a.a[r][0]&b.a[r][0])+card(a.a[r][1]&b.a[r][1]):card(a.b[r]&b.b[r]);
            best=max(best,val);
         }
         fee+=capacity[d]-best;
      }
   }
   return fee;
 }
 int maxThree[64];
 int estimate(){
   int a=0,b=0,d=0;
   for(int x=0;x<n;x++)if(x!=c){
      int v=0,w=0,z=0;
      for(int y=0;y<n;y++)if(y!=x&&y!=c){
         auto *r=prices[x][y];
         for(int i=0;i<=4;i++)r[i]=admit(x,y,i);
         int p=netbox[x][y]=r[0]+2*r[1]+3*r[2]+2*r[3]+r[4];
         if(p>v)z=w,w=v,v=p;else if(p>w)z=w,w=p;else z=max(z,p);
      }
      int q=maxThree[x]=min(v+w+z,3*(degree[x]+2*height[x]));
      if(q>a)d=b,b=a,a=q;else if(q>b)d=b,b=q;else d=max(d,q);
   }
   return (a+b+d)/9;
 }
 struct Source { W row;int v[3];int miss,extra,cap,index; };
 int gridValue(Source &a,Source &b,int need){
   int val=0;
   for(int i=0;i<3;i++)for(int j=0;j<3;j++)val+=netbox[a.v[i]][b.v[j]];
   int best=val/9;
   if(best<need)return best;
   int perm[6][3]={{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
   for(int k=0;k<2;k++){
       auto& l=k?a:b;auto& r=k?b:a;
       int row[3][3];
       for(int i=0;i<3;i++){
          int x=l.v[i];
          for(int j=0;j<3;j++){
             int v=j?height[x]:degree[x];
             for(auto& p:perm)v=min(v,
                prices[x][r.v[p[0]]][j]+prices[x][r.v[p[1]]][j+1]+prices[x][r.v[p[2]]][j+2]);
             row[i][j]=v;
          }
       }
       for(auto& p:perm)best=min(best,row[p[0]][0]+row[p[1]][1]+row[p[2]][2]);
       if(best<need)return best;
   }
   return best;
 }
 int improve(int x,int y,W omit){
    if(x>y){int z=x;x=y;y=z;}
    int k=card(omit);
    int initial=admit(x,y,k);
    if(!k)return initial;
    W occ=locked[x][y]|omit,w=labels[x][y]&~omit;
    W hash=w*879674581ULL+occ*15485863ULL+unsigned(317*x+7919*y);
    struct SaveOne { W marks,obs;int x,y,n,k,bound; };
    static SaveOne memo[131072];
    auto& entry=memo[(hash^(hash>>18)^(hash>>36))&131071];
    if(entry.n!=n||entry.k!=h||entry.x!=x||entry.y!=y||entry.marks!=w||entry.obs!=occ){
         entry={w,occ,x,y,n,h,mark::mandatory(x,y,n,h,w,occ)};
    }
    int q=entry.bound;
    int m=n-1-k;
    int t=m-h+2+card(w)+twiceUp[x][y]+clip[n*h+y-x];
    return min(initial,min(n-2+q,t)/2);
 }
 int detailed(Source &a,Source &b,int target,int cap){
    int best=cap;
    int perm[6][3]={{0,1,2},{2,1,0},{1,2,0},{2,0,1},{0,2,1},{1,0,2}};
    for(int k=0;k<6;k++){
       int total=0;W omit=0;
       for(int j=0;j<3;j++){
          int x=a.v[perm[k][j]];
          int part=j?height[x]:degree[x];
          for(int i=0;i<2;i++){
             int fee=0;W skip=omit;
             for(int l=0;l<3;l++){
                int y=b.v[perm[(i+2*(k%3))%6][l]];
                fee+=improve(x,y,skip);
                skip|=bit(y);
             }
             part=min(part,fee);
          }
          total+=part;omit|=bit(x);
       }
       best=min(best,total);
       if(best<target)break;
    }
    return best;
 }
 int bulk[64];
 W occupied[40];
 int registration(){
   for(int u=0;u<n;u++)occupied[u]=0;
   for(int a=0;a<=min(c,p);a++)for(int b=mx(c,p,a+4);b<n-Right[a];b++)if(right[a]<b){
      int x=a+(a==c),y=b-(b==c);
      occupied[x]|=bit(y);occupied[y]|=bit(x);
   }
   for(int u=0;u<n;u++)if(u!=c){
      W w=occupied[u];
      int i=min(c,u),j=max(c,u);
      occupied[u]|=locked[i][j];
      if(!(w&~locked[i][j]))continue;
      int cap=(n-2+mark::mandatory(i,j,n,5,labels[i][j],occupied[u]))/2;
      int val=0;
      for(int v=0;v<h;v++)val+=min(cap,admit(c,u,v));
      adj[u]=min(adj[u],val);
   }
   for(int i=0,m=0;i<n;i++)if(i!=c){
       int j=m++;
       while(j&&adj[i]>adj[bulk[j-1]])bulk[j]=bulk[j-1],j--;
       bulk[j]=i;
   }
   int top=0;
   for(int i=0;i<h;i++)top+=adj[bulk[i]];
   return min(through[c],top/h);
 }
 int starPay(int u, W row){
    int x=min(c,u),y=max(c,u);
    W obs=occupied[u]|(row&~bit(u));
    int cap=(n-2+mark::mandatory(x,y,n,5,labels[x][y],obs))/2;
    int fee=0;
    for(int j=0;j<h;j++)fee+=min(cap,admit(c,u,j));
    return min(fee,adj[u]);
 }
 int conditional(Source &a,Source &b){
   int M=0,weights[64];
   for(int u:a.v)weights[u]=starPay(u,a.row);
   for(int u:b.v)weights[u]=starPay(u,b.row);
   for(int u:a.v)for(int v:b.v){
      int left=h-2,s=0;
      for(int j=0;left;j++){
         int x=bulk[j];
         if(x!=u&&x!=v){s+=adj[x];left--;}
      }
      M=max(M,s+weights[u]+weights[v]);
   }
   return min(through[c],M/h);
 }
 int pairGate(Source &a,Source &b,int floor,int g,int need,int limit){
    if(h>6||n>33)return floor;
    for(int k=0;k<=p;k++)if(Left[k]!=Right[k])return floor;
    int cost[64]={};for(int q=0;q<n;q++)if(q!=c)cost[q]=adj[q];
    for(int v:a.v)cost[v]=starPay(v,a.row);
    for(int v:b.v)cost[v]=starPay(v,b.row);
    int cutoff=limit+need+through[c]-g,best=limit+1;
    W Y=a.row|bit(c),Z=b.row|bit(c);
    int ca=a.index,cb=b.index;
    auto &ra=receipts[ca],&rb=receipts[cb];
    if(ra.age!=epoch||rb.age!=epoch)__builtin_trap();
    int i=high(Y&less(p+1)),j=low(Y&~less(p));
    int k=high(Z&less(p+1)),l=low(Z&~less(p));
    auto loss=[&](int x,int y){return uncovered(p,p)-uncovered(x,p)-uncovered(p,y)+uncovered(x,y);};
    int db=loss(i,j)+loss(k,l)-loss(max(i,k),min(j,l));
    auto test=[&](W H){
       if(H&bit(c)||low(H)>p||high(H)<p||!ap(H&Y)||!ap(H&Z)||!feasible(H)||!may(H))return;
       int s=0;for(W m=H;m;m&=m-1)s+=cost[low(m)];
       int lo=high(H&less(p+1)),hi=low(H&~less(p));
       int d=db+loss(lo,hi)-loss(max(i,lo),min(j,hi))-loss(max(k,lo),min(l,hi))+loss(mx(i,k,lo),mn(j,l,hi));
       int target=cutoff-min(through[c],s/h);
       if(d+target>=best)return;
       for(int step=2;4*step<n;step++){
          if(step<=3&&!chosen[step])continue;
          int peak=0,cap=step<=3?end[step][res[step]]-idx[step]:capacity[step];
          for(int r=0;r<step;r++){
             if(step<=3&&res[step]!=r)continue;
             int m=0;
             for(int a=step<=3?idx[step]:begin[step][r];a<end[step][r];a++){
                W t=grids[a];m+=ap(Y&t)&&ap(Z&t)&&ap(H&t);
             }
             peak=max(peak,m);
          }
          d+=cap-peak;
          if(d+target>=best)return;
       }
       best=min(best,d+target);
    };
    for(W S=less(h);S<bit(n);){
       test(S);if(best<=2||best<=floor)break;
       W x=S&-S,t=S+x;
       S=t|(((t^S)>>2)/x);
    }
    return max(floor,best);
 }
 int box(int len,int A){
   static Source list[24000];
   int count=0,rawMax=0,netMax=0,need=goal-A-through[c]+1;
   W avail=0;
   for(int j=0;j<len;j++){
      int a=wa[j],b=wb[j],d=wd[j];
      W S=bit(c)|bit(a)|bit(b)|bit(d);
      avail|=S;
      int m=rejected[high(S&less(p+1))+1][low(S&~less(p))];
      int e=budget<100?debt(S,(a*52+b)*52+d)-m:0;
      int raw=(min(maxThree[a],3*(degree[a]+2*height[a]))+
               min(maxThree[b],3*(degree[b]+2*height[b]))+
               min(maxThree[d],3*(degree[d]+2*height[d])))/9;
      rawMax=max(rawMax,raw);netMax=max(netMax,raw-e-m);
      if(raw<need+e+m)continue;
      list[count++]={S&~bit(c),{a,b,d},m,e,raw,(a*52+b)*52+d};
   }
   int correction=min(h,(n-1)/3)-min(h,max(0,(card(avail)-1)/3));
   need+=correction;A-=correction;
   int raw=min(through[c]+rawMax+A-goal,merit+2*(rawMax+A-goal)-1);
   if(raw<=0||through[c]+netMax+A<=goal||netR+rawMax+A<=goal||merit+rawMax+netMax+2*(A-goal)<=1)return 0;
   if(raw>=53)return raw;
   int reduced=registration(),delta=through[c]-reduced;
   if(reduced+netMax+A<=goal)return 0;
   int cut=need+delta;
   // Largest possible sum of the same three columns for a fixed triple.
   static unsigned short columns[24000][40];
   int nrow=0,raw1=0,net1=-10000;
   for(int i=0;i<count;i++){
      auto& a=list[i];
      int q=0,r=0,t=0;
      auto *x=netbox[a.v[0]],*y=netbox[a.v[1]],*z=netbox[a.v[2]];
      auto *col=columns[nrow];
      for(int j=0;j<n;j++)if(j!=c&&!(a.row&bit(j))){
         int f=col[j]=x[j]+y[j]+z[j];
         if(f>q)t=r,r=q,q=f;else if(f>r)t=r,r=f;else if(f>t)t=f;
      }
      a.cap=min(a.cap,(t+r+q)/9);
      if(a.cap<cut+a.miss+a.extra)continue;
      list[nrow++]=a;
      raw1=max(raw1,a.cap);net1=max(net1,a.cap-a.miss-a.extra);
   }
   if(nrow<2)return 0;
   raw=min(raw,min(through[c]+raw1+A-goal,merit+2*(raw1+A-goal)-1));
   if(raw<=0||through[c]+net1+A<=goal||netR+raw1+A<=goal||merit+raw1+net1+2*(A-goal)<=1)return 0;
   count=nrow;
   struct Candidate{int a,b,minCost;};
   Candidate ok[128];int edges=0,limit=min(h,(n-1)/3)-correction;
   for(int i=0;i<count;i++){
      auto& a=list[i];
      for(int j=0;j<i;j++){
         auto& b=list[j];
         if(a.row&b.row)continue;
         int d=max(a.miss,b.miss)+max(a.extra,b.extra);
         if(d>budget||min(a.cap,b.cap)<cut+d)continue;
         auto* col=columns[i];
         int g1=col[b.v[0]]+col[b.v[1]]+col[b.v[2]];
         if(g1<9*(cut+d))continue;
         int x=unionLoss(a.row,b.row,a.miss,b.miss);
         d=x+common(a.index,b.index,a.row,b.row);
         if(d>budget||min(a.cap,b.cap)<cut+d)continue;
         int g=gridValue(a,b,cut+d);
         if(g<cut+d)continue;
         int extra=through[c]-conditional(a,b);
         if(g<need+d+extra)continue;

         int req=limit+need+d+extra-g+follow(a.index,b.index,a.row,b.row);
         if(req>limit)continue;
         if(imposed==3&&req>=-8){
            int t=detailed(a,b,g+req-limit,g);
            req+=g-t;g=t;
            if(req>limit)continue;
         }
         if(imposed==3&&req<=2)req=pairGate(a,b,req,g,need,limit);
         if(req>limit)continue;
         worst[2]=a.v[0]*10000+a.v[1]*100+a.v[2];worst[3]=b.v[0]*10000+b.v[1]*100+b.v[2];worst[4]=req*1000+g;
         if(req<=2||edges>=128)return raw;
         ok[edges++]={i,j,req};
      }
   }
   for(int t=3;t<=limit;t++){
      if(edges<C(t))continue;
      int row[128],r=0;
      for(int i=0;i<edges;i++)if(ok[i].minCost<=t)row[r++]=i;
      if(r<C(t))continue;
      for(int i=0;i<r;i++){
         auto a=ok[row[i]];
         int common=0;W contacts=0;
         for(int j=0;j<r;j++){
             auto b=ok[row[j]];
             if(b.a!=a.a&&b.b!=a.a)continue;
             int v=b.a==a.a?b.b:b.a;
             if(v==a.b)continue;
             for(int k=0;k<r;k++){
                auto c=ok[row[k]];
                if(c.a!=max(v,a.b)||c.b!=min(v,a.b))continue;
                common++;contacts|=list[v].row;break;
             }
         }
         if(common>=t-2&&card(contacts)>=3*(t-2))return raw;
      }
   }
   return 0;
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
    int size=x==c?5:h;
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
 int totalU;
 void exterior(){
    totalU=n*n;
    int high=-1;
    for(int i=0;i<=p;i++)if(right[i]>high){
       int b=high=right[i];
       if(i+n-b-1>7)continue;
       W out=less(n)&~rng(i,b);
       W outside=out&~bit(c);
       if(card(outside)<=4){
          int U=0;
          for(W m=outside;m;m&=m-1){
             int x=low(m),fee=0,j=card(outside)-card(m);
             if(j>0)for(W w=outside&less(x);w;w&=w-1){
                int y=low(w);
                fee+=min(cost[x][y],gate(x,y,j-1));
             }
             U+=fee+solo(x,i,b,degree[x]);
          }
          totalU=min(totalU,U);
       }

       for(int x=0;x<n;x++){
          bool root=x==c;
          W ext=out&~bit(c)&~bit(x);
          int cap0=root?through[c]:degree[x];
          
          int cap=excharge(x,ext);
          if(out&bit(x)){
             if(cap>=cap0)continue;
             cap+=solo(x,i,b,cap0-cap);
          }
          if(root)through[c]=min(through[c],cap);
          else{degree[x]=min(degree[x],cap);height[x]=min(height[x],cap);}
       }
    }
 }
 int eval(int baseline, int room){
   for(int x=0;x<n;x++){left[x]=n;right[x]=-1;exception[x]=0;}
   for(int i=0;i<=p;i++)for(int j=n-1;j>=p;j--){
      int d=j-i+1;int e=d>=5&&((i<=c&&j>=c)||d>=h)&&n-1-j>=Right[i];
      Q[i][j]=e+uncovered(i-1,j)+uncovered(i,j+1)-uncovered(i-1,j+1);
   }
   int q=p-1;
   for(int i=0;i<=p;i++){
      while(q+1<n&&uncovered(i,q+1)>room)q++;
      int y=max(q,n-1-Left[i]);if(y<p)continue;
      right[i]=y;
      for(int j=p;j<=y;j++)left[j]=min(left[j],i);
   }
   for(int i=0;i<=p;i++)left[i]=left[p];
   for(int j=p;j<n;j++)right[j]=right[p];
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
        cost[x][y]=lim;allow[x][y]=n-(avo?h:4)+eta(avo?h:5,x,y,n,c);
     }
     for(int d=-n/2;d<=n/2;d++)if(d&&x+d>=0&&x+d<n&&x+2*d>=0&&x+2*d<n){
        W z=bit(x)|bit(x+d)|bit(x+2*d);
        
        if(x+4*d>=0&&x+4*d<n){
           int m=exception[x];W q=z|bit(x+4*d);
           
           if(exception[x]==m&&(avo?h:5)<=6&&x+6*d>=0&&x+6*d<n)add(q|bit(x+3*d)|bit(x+6*d),x);
        }
     }
     for(int d=2;d<=imposed;d++)if(span[d]&bit(x)){
        W a=span[d]&~bit(x)&(avo?~bit(c):~W(0));
        for(;a;a&=a-1)for(W b=a&(a-1);b;b&=b-1){
           int y=low(a),z=low(b);
           if(right[min(x,y)]>=max(x,z))continue;
           if(d==3&&!((bit(x)|bit(y)|bit(z))&~span[2]))continue;
           free--;
        }
     }
     inside[x]=(free+exception[x])/2;
     if(x==c){
       merit=free+exception[x];
       through[x]=min(inside[x],singles(x,0));
       through[x]=min(through[x],h*(n-4)-C(h)+(n<=36?1:2));
     }else{
       degree[x]=min(inside[x],singles(x,0));
       height[x]=min(inside[x],singles(x,1));
     }
   }
   exterior();
   int best=min(totalU,estimate());
   int v=through[c]+best+baseline-goal;
   if(v>0){
      merit-=registerPairs();
      v=min(v,merit+2*(best+baseline-goal)-1);
      if(v<=0)return 0;
      through[c]=refined();
      if(netR+best+baseline<=goal)return 0;
      int t=four();
      repair(t,-1);
      v=box(t,baseline);
      v=min(v,through[c]+totalU+baseline-goal);
   }
   worst[0]=v;worst[1]=through[c];worst[5]=best;worst[6]=baseline;
   return v;
 }
 const int *tax;
 bool interval(int d,int r,int i,int j,int A,int upper){
   int base=r<0?0:begin[d][r];
   int e=r<0?0:end[d][r];
   int loss=r<0?capacity[d]:capacity[d]-e+i;
   if(loss>=upper)return true;
   j=min(j,i+upper-loss);if(i>=j)return true;
   res[d]=r;idx[d]=i;finish[d]=j;chosen[d]=0;span[d]=0;prefix[d][0]=prefix[d][1]=0;
   if(r>=0){
      span[d]=grids[i];
      for(int u=i;u<j;u++){
         int v=u-base;prefix[d][v/64]|=bit(v%64);
         chosen[d]|=grids[u];span[d]&=grids[u];
      }
   }
   if(d==3&&chosen[2]&&chosen[3]&&!(chosen[2]&chosen[3]))return true;
   spent+=loss;
   int ret=upper-loss;
   for(int q=0;q<5;q++){
      int v=eval(A-loss,ret-1);
      if(v>=ret)break;
      ret=v;if(ret<=0)break;
   }
   bool good=ret<=0||(d==2&&distribute(3,A-loss,ret));
   spent-=loss;
   if(good)return true;
   if(j==i+1){
      lastR[d]=r;lastJ[d]=i;
      worst[2]=max(0,worst[2]%1000000)+((d==2)?1000000:1000)*(100+100*r+i-base);
      return false;
   }
   int m=(i+j)/2;
   return interval(d,r,i,m,A,ret+loss)&&interval(d,r,m,j,A,ret+loss);
 }
 bool distribute(int d,int A,int upper){
   imposed=d;
   int first=lastR[d],index=lastJ[d];
   bool good=interval(d,first,index,index+1,A,upper);
   for(int r=-1;r<d&&good;r++){
      int a=r<0?0:begin[d][r],b=r<0?1:end[d][r];
      if(r==first)good=interval(d,r,a,index,A,upper)&&interval(d,r,index+1,b,A,upper);
      else good=interval(d,r,a,b,A,upper);
   }
   chosen[d]=span[d]=0;imposed=d-1;
   return good;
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
    int ret=h*(n-4)-C(h)+2+(9*(n-h+1))+A-goal;
    if(ret<=0)return 1;
    for(int t=0;t<3;t++){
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
       if(undecided<=22&&distribute(2,A,ret))return 1;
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
 if(n>40||n<22||h<5||h>10||p<0||p>=n||c<0||c>=n)return -2;
 mark::init(n);Board b{};b.n=n;b.h=h;b.c=c;b.p=p;b.ct=0;b.goal=g;b.guard=guard;b.limit=limit;b.tax=tax;b.clip=clip;b.panel();
 int vmax=h*(n-4)-C(h)+2+(9*(n-h+1));
 if(b.area(p,p)+vmax<=g){hold[79]=0;return 1;}
 b.init();
 for(int i=0;i<=p;i++){b.Left[i]=n-p;b.Right[i]=0;}
 int a=b.rec(hold);hold[79]=b.ct;
 return a;
}
