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
 struct Allowed { W mask[12]; int age; };
 struct Stage {W mask[12];int toll;};
 Stage fixture;
 W bits[12][12];
 Stage project(W s){
    Stage t{};t.toll=0;
    for(int d=4;3*d<n;d++){
       int peak=0;
       int start=begin[d][0];
       for(int r=0;r<d;r++){
          W v=0;
          for(int i=begin[d][r];i<end[d][r];i++){
              if(i-start>=64)__builtin_trap();
              if(clears(grids[i]))v|=bit(i-start);
          }
          t.mask[d]|=v;peak=max(peak,card(v));bits[d][r]=v;
       }
       t.toll+=capacity[d]-peak;
    }
    return t;
 }
 Allowed &option(W row,int ix){
    static Allowed info[900000];
    auto &t=info[ix];
    if(t.age!=epoch){
       t.age=epoch;
       for(int d=4;3*d<n;d++){
         W v=0;
         for(int i=begin[d][0];i<end[d][d-1];i++){
            if(i-begin[d][0]>=64)__builtin_trap();
            if(ap(row&grids[i]))v|=bit(i-begin[d][0]);
         }
         t.mask[d]=v;
       }
    }
    return t;
 }
 int settle(W a,int d){
    int peak=0;
    for(int r=0;r<d;r++)peak=max(peak,card(a&bits[d][r]));
    return capacity[d]-peak;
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
    int debit=max(e.late,fixture.toll);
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
 struct Info {int p,q,next;};
 int head[40][40];
 static Info *ledger(){static Info arr[1100000];return arr;}
 W coreMask[12000],possible4[12000];
 void init(){
    setupgrid();
    for(int i=0;i<n;i++){
       choose3[i]=i*(i-1)*(i-2)/6;
       choose4[i]=choose3[i]*(i-3)/4;
    }
    count=0;offset=0;
    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)head[i][j]=-1;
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
                 ledger()[offset]={offset,count,head[x][y]};head[x][y]=offset;
                 partners[offset++]={m,x,y};
             }
             W P=0;
             for(int z=i;z<=j;z+=d)P|=bit(z);
             coreMask[count]=P;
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

    for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)marks[i][j]=marks5[i][j]=twice5[i][j]=twiceUp[i][j]=0;
    for(int q=0;q<count;q++){
       auto& t=core[q];int i=t.i,j=t.j,d=t.d;
       possible4[q]=0;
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
       possible4[q]=w;
       for(int v=lower[q];v<upper[q];v++){
          auto u=partners[v];
          marks[u.a][u.b]|=w&~u.span;
          twiceUp[u.a][u.b]+=card(w&u.span);
          if(j-i>=3*d){
             marks5[u.a][u.b]|=w&~u.span;
             twice5[u.a][u.b]+=card(w&u.span);
          }
       }
    }
 }
 W marks5[40][40]; int twice5[40][40];
 W locked[40][40], labels[40][40];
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
 int prices[64][64][4],netbox[64][64],merit;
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
 int admit(int x,int y,int position){return min(y==c?cost[c][x]:cost[x][y],gate(x,y,position));}
 int val(int x,int y,int j){return min(cost[x][y],gate(x,y,j));}
 int choose3[64],choose4[64];
 W rootObs[40],rootLabels[40];
 int paidBound[40][40],paidAdj[40],paidBox[40][40],paidDegree[40],paidR;
 int paid(int x,int y,int j){return min(admit(x,y,j),paidBound[x][y]);}
 void registration(){
    W assignment[40][40]={};
    // Register only ordinary omissions. Nonordinary losses are still chargeable.
    for(int a=0;a<=p;a++)for(int b=max(p,a+3);b<n-Right[a];b++){
       if(right[a]>=b)continue;
       int x=a,y=b,z;
       if(a<=c&&c<=b){
          z=c;if(x==z)x++;if(y==z)y--;
       }else{
          z=min(max(p,a+1),b-1);
          if(z-x==y-z)z++;
       }
       assignment[x][y]|=bit(z);assignment[y][x]|=bit(z);
       assignment[x][z]|=bit(y);assignment[z][x]|=bit(y);
       assignment[y][z]|=bit(x);assignment[z][y]|=bit(x);
    }
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
        W w=assignment[x][y]&~locked[x][y];
        if(x==c||y==c){
           int t=x==c?y:x;
           rootObs[t]=locked[x][y]|w;
           rootLabels[t]=labels[x][y]&~rootObs[t];
        }
        int v=w?(n-2+mark::mandatory(x,y,n,4,labels[x][y],locked[x][y]|w))/2:n;
        paidBound[x][y]=paidBound[y][x]=v;
    }
    int top[4]={};
    for(int x=0;x<n;x++)if(x!=c){
       int r=0;
       for(int j=0;j<4;j++)r+=paid(c,x,j);
       paidAdj[x]=r;
       for(int j=0;j<4;j++)if(r>top[j]){int t=r;r=top[j];top[j]=t;}
       int n0=0,n1=0,n2=0;
       for(int y=0;y<n;y++)if(y!=x&&y!=c){
          int q=paid(x,y,0)+paid(x,y,1)+paid(x,y,2);
          paidBox[x][y]=paid(x,y,1)+2*paid(x,y,2)+paid(x,y,3);
          if(q>n0)n2=n1,n1=n0,n0=q;else if(q>n1)n2=n1,n1=q;else n2=max(n2,q);
       }
       paidDegree[x]=min(degree[x],(n0+n1+n2)/3);
    }
    paidR=min(through[c],(top[0]+top[1]+top[2]+top[3])/4);
 }
 int rcap[64],fourth,rcapPair[64][64],netPair[64][64],net[64];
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
 int contact[40][40];
 static int* link(){static int next[1000000];return next;}
 void ledgerH(){
    Item *pool=candidate();
    static int next[100000],bucket[1800];int shift=n*n,limit=shift+4*n;
    if(limit>=1800)__builtin_trap();
    for(int i=0;i<=limit;i++)bucket[i]=-1;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)contact[i][j]=-1;
    for(int j=0;j<fourth;j++){
       int key=shift+pool[j].reduced-pool[j].debt;
       if(key<0||key>limit)__builtin_trap();
       next[j]=bucket[key];bucket[key]=j;
    }
    int *tail=link();
    for(int i=0;i<=limit;i++)for(int t=bucket[i];t>=0;t=next[t]){
        int q=10*t;
        for(W a=pool[t].H;a;a&=a-1)for(W b=a;b;b&=b-1){
           int x=low(a),y=low(b);tail[q]=contact[x][y];contact[x][y]=q++;
        }
    }
 }
 struct Item {W H;int debt,cap,index,reduced;};
 static Item *candidate(){
    static Item opt[100000];return opt;
 }
 W omitSupport(int x,int y,W ok,W omit,int k=4){
    if(!omit)return ok;
    W w=0;
    auto *ptr=ledger();
    for(int q=head[x][y];q>=0&&w!=ok;q=ptr[q].next){
       int i=ptr[q].q;
       if(coreMask[i]&omit)continue;
       if(k==5&&card(coreMask[i])<4)continue;
       w|=ok&possible4[i]&~partners[q].span;
    }
    return w;
 }
 int debitRoot(int x,int y,W avoid){
    int u=min(x,y),v=max(x,y),r=paid(x,y,card(avoid));
    W obs=rootObs[y]|avoid,labels=rootLabels[y]&~avoid;
    if(!(avoid&~rootObs[y]))return r;
    labels=omitSupport(u,v,labels,avoid);
    W hash=labels*1073741827ULL+obs*15485863ULL+unsigned(317*u+7919*v);
    struct SaveOne { W marks,obs;int x,y,n,bound; };
    static SaveOne memo[131072];
    auto& entry=memo[(hash^(hash>>17)^(hash>>34))&131071];
    if(entry.n!=n||entry.x!=u||entry.y!=v||entry.marks!=labels||entry.obs!=obs)
         entry={labels,obs,u,v,n,mark::mandatory(u,v,n,4,labels,obs)};
    return min(r,(n-2+entry.bound)/2);
 }
 int duo(int a,int b){
    static struct Price {int age,cost;} cache[40][40];
    auto &v=cache[a][b];
    if(v.age!=stamp()){
       v.age=stamp();
       v.cost=min(paid(c,a,0)+debitRoot(c,b,bit(a)),paid(c,b,0)+debitRoot(c,a,bit(b)));
    }
    return v.cost;
 }
 int trio(int a,int b,int d){
    static struct Price {int age,cost;} cache[40][40][40];
    auto &v=cache[a][b][d];
    if(v.age!=stamp()){
       v.age=stamp();
       v.cost=mn(duo(a,b)+debitRoot(c,d,bit(a)|bit(b)),
             duo(a,d)+debitRoot(c,b,bit(a)|bit(d)),
             duo(b,d)+debitRoot(c,a,bit(b)|bit(d)));
    }
    return v.cost;
 }
 int quad(int a,int b,int d,int e){
    W A=bit(a),B=bit(b),D=bit(d),E=bit(e);
    return min(min(trio(a,b,d)+debitRoot(c,e,A|B|D),trio(a,b,e)+debitRoot(c,d,A|B|E)),
               min(trio(a,d,e)+debitRoot(c,b,A|D|E),trio(b,d,e)+debitRoot(c,a,B|D|E)));
 }
 void estimateRoot(int floor){
    Item *opt=candidate();
    int adj[64];
    int best=0,maxPaid=0;netR=0;fourth=0;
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
       int t=min(cap,(paidAdj[a]+paidAdj[b]+paidAdj[i]+paidAdj[e])/4);
       if(t-fee<floor)return;
       t=min(t,quad(a,b,i,e));
       if(t-fee<floor)return;
       maxPaid=max(maxPaid,t);
       opt[fourth++]={H,fee,cap,j,t};
       best=max(best,cap);
       netR=max(netR,t-fee);
       int arr[4]={a,b,i,e};
       for(int t=0;t<4;t++){
          int x=arr[t],r=opt[fourth-1].reduced;rcap[x]=max(rcap[x],r);net[x]=max(net[x],r-fee);
          for(int m=t+1;m<4;m++){
             int y=arr[m];
             rcapPair[x][y]=max(rcapPair[x][y],r);
             netPair[x][y]=max(netPair[x][y],r-fee);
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
    through[c]=best;paidR=min(paidR,maxPaid);
 }
 int unionLoss(W x,W y,int a,int b){
   W q=x|bit(c),t=y|bit(c);
   int i=max(high(q&less(p+1)),high(t&less(p+1)));
   int j=min(low(q&~less(p)),low(t&~less(p)));
   return a+b-(uncovered(p,p)-uncovered(i,p)-uncovered(p,j)+uncovered(i,j));
 }
 int follow(int ca,int cb,W x,W y){
   int total=0;
   auto &u=option(x|bit(c),ca),&v=option(y|bit(c),cb);
   for(int d=4;3*d<n;d++)total+=settle(u.mask[d]&v.mask[d],d);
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
 int estimate(){
    int v=0,g=0;
    for(int x=0;x<n;x++)if(x!=c){
      v=max(v,degree[x]);
      int a=0,b=0;
      for(int y=0;y<n;y++)if(y!=x&&y!=c){
        int *r=prices[x][y];
        for(int i=0;i<=3;i++)r[i]=admit(x,y,i);
        int q=netbox[x][y]=r[1]+2*r[2]+r[3];
        if(q>a)b=a,a=q;else b=max(b,q);
      }
      g=max(g,(a+b)/2);
    }
    return v+g;
 }
 struct Shoot {int u,v,miss,extra,ix;};
 W row4(int j){return bit(c)|bit(wa[j])|bit(wb[j])|bit(wd[j]);}
 int index4(int j){return (wa[j]*52+wb[j])*52+wd[j];}
 int improve(int x,int y,W omit){
    if(x>y){int z=x;x=y;y=z;}
    int k=card(omit);
    int initial=admit(x,y,k);
    if(!k)return initial;
    W occ=locked[x][y]|omit,w=omitSupport(x,y,labels[x][y]&~omit,omit);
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

 int fifthBill(int x,int y,W omit){
   if(x>y){int t=x;x=y;y=t;}
   int j=card(omit);
   int raw=min(admit(x,y,j),n-5-j+eta(5,x,y,n,c));
   W w=omitSupport(x,y,marks5[x][y]&~omit,omit,5),obs=locked[x][y]|omit;
   W hash=w*879674581ULL+obs*15485863ULL+unsigned(317*x+7919*y);
   struct SaveOne { W marks,obs;int x,y,n,bound; };
   static SaveOne memo[131072];
   auto& entry=memo[(hash^(hash>>18)^(hash>>36))&131071];
   if(entry.n!=n||entry.x!=x||entry.y!=y||entry.marks!=w||entry.obs!=obs)
       entry={w,obs,x,y,n,mark::mandatory(x,y,n,5,w,obs)};
   int val=n-1-j-5+2+card(w)+twice5[x][y]+clip[n*5+y-x];
   return min(raw,min(n-2+entry.bound,val)/2);
 }
 int inner(int x,int y,W omit){
    return improve(x,y,omit&~bit(c));
 }
 int front(int x,int ys,int yt,int zs,int zt,int cap){
    int y[2]={ys,yt},z[2]={zs,zt};
    W X=bit(c)|bit(x);
    for(int a=0;a<2;a++)for(int b=0;b<2;b++){
       int price=0;
       for(int i=0;i<2;i++)for(int j=0;j<2;j++){
          W omit=X|(i?bit(y[a]):0)|(j?bit(z[b]):0);
          price+=inner(y[i^a],z[j^b],omit);
       }
       cap=min(cap,price);
    }
    return cap;
 }
 struct Trial { W row,m0,m1,m2; int l,r,index; };
 Trial issue(W row,int ix){
    if(receipts[ix].age!=epoch)current(row,ix);
    auto& b=receipts[ix];
    W u=0,v=0,w=0;
    if(chosen[2]){
       int r=res[2],k=idx[2]-begin[2][r];
       u=k>=64?0:b.a[r][0]&~less(k);
       v=k<64?b.a[r][1]:b.a[r][1]&~less(k-64);
    }
    if(chosen[3]){
       int r=res[3],k=idx[3]-begin[3][r];w=b.b[r]&~less(k);
    }
    return {row,u,v,w,high(row&less(p+1)),low(row&~less(p)),ix};
 }
 int stripe(int i,int j){
    return uncovered(p,p)-uncovered(i,p)-uncovered(p,j)+uncovered(i,j);
 }
 int multi(Trial a,Trial b,Trial t,int hix=-1){
    int fee=0;
    auto &A=receipts[a.index],&B=receipts[b.index],&T=receipts[t.index],&H=receipts[hix>=0?hix:t.index];
    if(imposed<2){
       int high=0;
       for(int i=0;i<2;i++){
          int n=0;
          for(int j=0;j<=1;j++)n+=card(A.a[i][j]&B.a[i][j]&T.a[i][j]&H.a[i][j]);
          high=max(high,n);
       }
       fee+=capacity[2]-high;
    }
    if(imposed<3){
       int high=0;
       for(int i=0;i<3;i++)high=max(high,card(A.b[i]&B.b[i]&T.b[i]&H.b[i]));
       fee+=capacity[3]-high;
    }
    return fee;
 }
 int joint3(Trial a,Trial b,Trial d){
    int allow=(chosen[2]?end[2][res[2]]-idx[2]:0)+(chosen[3]?end[3][res[3]]-idx[3]:0);
    int fee=allow-card(a.m0&b.m0&d.m0)-card(a.m1&b.m1&d.m1)-card(a.m2&b.m2&d.m2);
    fee+=stripe(a.l,a.r)+stripe(b.l,b.r)+stripe(d.l,d.r);
    fee-=stripe(max(a.l,b.l),min(a.r,b.r))+stripe(max(a.l,d.l),min(a.r,d.r))+stripe(max(d.l,b.l),min(d.r,b.r));
    fee+=stripe(mx(a.l,b.l,d.l),mn(a.r,b.r,d.r));
    return fee;
 }
 int lastH;
 int after3(Trial a,Trial b,Trial t, W m=0){
    int loss=0;
    auto &x=option(a.row,a.index),&y=option(b.row,b.index),&z=option(t.row,t.index);
    auto &w=m?option(m,lastH):z;
    for(int d=4;3*d<n;d++)loss+=settle(x.mask[d]&y.mask[d]&z.mask[d]&w.mask[d],d);
    return loss;
 }
 int extra4(Trial a,Trial b,Trial t,Trial m){
    int fee=card(a.m0&b.m0&t.m0&~m.m0)+card(a.m1&b.m1&t.m1&~m.m1)+card(a.m2&b.m2&t.m2&~m.m2);
    for(int k=0;k<8;k++){
       int i=m.l,j=m.r;
       if(k&1)i=max(i,a.l),j=min(j,a.r);
       if(k&2)i=max(i,b.l),j=min(j,b.r);
       if(k&4)i=max(i,t.l),j=min(j,t.r);
       fee+=(card(k)%2?-1:1)*stripe(i,j);
    }
    return fee;
 }
 bool prefer(int x,int y){
    int a=max(x-p,p-x),b=max(y-p,p-y);
    return a!=b?a<b:x<y;
 }
 bool earlier(W A,W B,W D,W E,int x){
    W S=A&B;if(card(S)!=2)return false;
    for(W q=S;q;q&=q-1){
       int t=low(q),u=low(S&~bit(t));
       if((D&S)!=bit(t)&&(E&S)!=bit(t))continue;
       if(max(t-p,p-t)<max(c-p,p-c)||(t==c&&prefer(u,x)))return true;
    }
    return false;
 }
 struct Budget{
   W a,b,t,h,s0,s1,s2;
   int slack;
   bool allow(W w){
      return (a==w||ap(a&w))&&(b==w||ap(b&w))&&(t==w||ap(t&w))&&(h==w||ap(h&w));
   }
 };
 int account(int x,int y,W omit,Budget &z,int k=4){
    if(x>y){int t=x;x=y;y=t;}
    bool root=x==c||y==c;int j=card(omit)-!root;
    int initial=admit(x,y,j);
    W xy=bit(x)|bit(y);
    W obs=locked[x][y]|omit;
    W witnesses[4]={z.a,z.b,z.t,z.h};int out=0;
    for(int i=0;i<4;i++){
       W v=witnesses[i];
       if((v&xy)!=xy)continue;
       obs|=v&~xy;
       if(!(v&omit)&&!ap(v)&&k==4)out++;
    }
    W seen=0,all=labels[x][y]&~obs;
    auto *ptr=ledger();
    for(int q=head[x][y];q>=0&&seen!=all;q=ptr[q].next){
       int i=ptr[q].q;W u=all&~seen&possible4[i]&~partners[q].span;
       if(!u||(coreMask[i]&omit)||(k==5&&card(coreMask[i])<4))continue;
       for(;u;u&=u-1){
          int a=low(u);W v=bit(a);
          if(!z.allow(coreMask[i]|v))continue;
          auto &e=receipts[170000+i*52+a];
          if(e.age!=epoch)__builtin_trap();
          int fee=0;
          if(chosen[2])fee=card(z.s0&~e.a[res[2]][0])+card(z.s1&~e.a[res[2]][1]);
          if(chosen[3])fee+=card(z.s2&~e.b[res[3]]);
          if(fee<=z.slack)seen|=v;
       }
    }
    int fixed=mark::mandatory(x,y,n,k,seen,obs);
    return min(initial,out+(n-2+fixed)/2);
 }
 int line(int x,W hits,W omit,Budget &z,int k=4){
    int bill=0;
    for(W u=hits;u;u&=u-1){int y=low(u);bill+=account(x,y,omit,z,k);omit|=bit(y);}
    return bill;
 }
 bool cover(Trial a,Trial b,Trial t,Trial h,int root,int deg,int grid,int need2,int cost,bool fifth){
    int u=min(totalU,deg+grid);
    int slack=min(min(budget,root+u-need2),merit+2*(u-need2))-cost;
    if(slack<0)return false;
    if(imposed<3)return true;
    Budget z{a.row,b.row,t.row,h.row,a.m0&b.m0&t.m0&h.m0,a.m1&b.m1&t.m1&h.m1,a.m2&b.m2&t.m2&h.m2,slack};
    root=min(root,line(c,z.h,0,z));
    z.slack=min(slack,root+u-need2-cost);
    if(z.slack<0)return false;
    int x=low(z.a&z.b&~bit(c));
    deg=min(deg,line(x,z.t&~bit(c),bit(c),z,fifth?5:4));
    z.slack=min(z.slack,min(root+deg+grid-need2,merit+2*(deg+grid-need2))-cost);
    if(z.slack<0)return false;
    W X=bit(x)|bit(c),Y=z.a&~X,Z=z.b&~X;
    int s[2]={low(Y),high(Y)},r[2]={low(Z),high(Z)};
    for(int i=0;i<2;i++)for(int j=0;j<2;j++){
      int bill=0;
      for(int d=0;d<2;d++)for(int e=0;e<2;e++)
          bill+=account(s[i^d],r[j^e],X|(d?bit(s[i]):0)|(e?bit(r[j]):0),z);
      if(min(root+deg+bill-need2,merit+2*(deg+bill-need2))<cost)return false;
    }
    return true;
 }
 int older[64];
 struct Side {int v1,v2,age;};
 struct Combo {W q;int id,cost,ix;Trial info;};
 int &stamp(){static int m;return m;}
 Side& price(int x,int k){
    static Side memo[40][24000];
    auto &a=memo[x][k];
    if(a.age!=stamp()){
       a.age=stamp();a.v1=Tprice(x,k,false);a.v2=Tprice(x,k,true);
    }
    return a;
 }
 int chosenPrice(int x,int y,int j,bool fifth){
    int a=admit(x,y,j);
    if(fifth)a=min(a,n-5-j+eta(5,x,y,n,c));
    return a;
 }
 int Tprice(int x,int t,bool fifth){
    int q[3]={wa[t],wb[t],wd[t]},best=degree[x];
    auto bill=[&](int y,W J){return fifth?fifthBill(x,y,J):improve(x,y,J);};
    int s[3]={bill(q[0],0),bill(q[1],0),bill(q[2],0)};
    int third[3];for(int i=0;i<3;i++)third[i]=bill(q[i],bit(q[(i+1)%3])|bit(q[(i+2)%3]));
    for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i!=j)
       best=min(best,s[i]+bill(q[j],bit(q[i]))+third[3-i-j]);
    return best;
 }
 int rootPoss(int x,int y1,int y2,int z1,int z2,int due,bool fifth){
    if(!fifth)return max(x-p,p-x)<max(c-p,p-c)?-10000:min(rcap[x]-due,net[x]);
    int best=-10000;
    if(older[x]<0)older[x]=barring(x);
    due=max(due,older[x]);
    for(int i=0;i<=1;i++)for(int j=0;j<=1;j++){
       int y=i?y1:y2,z=j?z1:z2;
       int a=min(y,z),b=max(y,z);
       best=max(best,min(rcapPair[a][b]-due,netPair[a][b]));
    }
    return best;
 }

 int avoidSmall[40];
 void small(int len){
    for(int x=0;x<n;x++)if(x!=c){
       avoidSmall[x]=0;
       if(max(x-p,p-x)>=max(c-p,p-c))continue;
       int loss=barring(x);avoidSmall[x]=loss;
       if(loss>budget){degree[x]=0;continue;}
       int sum[40],best=0;
       for(int y=0;y<n;y++)if(x!=y&&y!=c){
          int r=fifthBill(x,y,0);
          sum[y]=r+min(r,chosenPrice(x,y,1,true))+min(r,chosenPrice(x,y,2,true));
       }
       for(int j=0;j<len&&best<degree[x];j++){
          int a=wa[j],b=wb[j],d=wd[j];
          if(x!=a&&x!=b&&x!=d)best=max(best,(sum[a]+sum[b]+sum[d])/3);
       }
       degree[x]=min(degree[x],best);
    }
 }
 int box(int len,int A){
   small(len);
   static Shoot T[64][1450];
   int t[64]={};stamp()++;
   static Combo list[24000];
   for(int i=0;i<len;i++){
      int v[3]={wa[i],wb[i],wd[i]};
      W w=bit(c)|bit(v[0])|bit(v[1])|bit(v[2]);
      int m=rejected[high(w&less(p+1))+1][low(w&~less(p))],a=0;
      if(budget<100)a=debt(w,(v[0]*52+v[1])*52+v[2])-m;
      list[i].q=w;list[i].cost=m+a;list[i].id=index4(i);
      list[i].ix=0;
      for(int j=0;j<3;j++){int x=v[j];T[x][t[x]++]={v[j==0?1:0],v[j==2?1:2],m,a,i};}
   }
   int best=0,adjBest=0;
   int top[64][64],tiny[64][64];
   for(int y=0;y<n;y++)if(y!=c)for(int z=y+1;z<n;z++)if(z!=c){
       int a=0,b=0,d=0;
       for(int x=0;x<n;x++)if(x!=c&&x!=y&&x!=z){
          int p=netbox[x][y]+netbox[x][z];
          if(p>a)d=b,b=a,a=p;else if(p>b)d=b,b=p;else d=max(d,p);
       }
       top[y][z]=a+b;tiny[y][z]=d;
   }
   auto high=[&](int x,Shoot v){
       int u=v.u,w=v.v;
       return degree[x]+(top[u][w]+min(0,tiny[u][w]-netbox[x][u]-netbox[x][w]))/4;
   };
   for(int x=0;x<n;x++)if(x!=c)for(int i=0;i<t[x];i++){
      auto y=T[x][i];int q=high(x,y);
      best=max(best,q);adjBest=max(adjBest,q-y.miss-y.extra);
   }
   int raw=through[c]+best+A-goal;
   raw=min(raw,merit+2*(best+A-goal)-1);
   if(netR+best+A<=goal||merit+best+adjBest+2*(A-goal)<=1)return 0;
   if(raw<=0||through[c]+adjBest+A<=goal)return 0;
   int need=goal-A-through[c]+1;
   if(raw>=75&&imposed<3)return raw;
   registration();
   if(paidR+adjBest+A<=goal)return 0;
   need=goal-A-paidR+1;
   bool detailed=imposed==3||(imposed==2&&raw<=28)||raw<=6;
   bool indexed=false;
   int effort=0,undecided=0;
   for(int i=0;i<=p;i++)undecided+=Left[i]-Right[i];
   int timeout=!undecided&&imposed==3?1000000000:undecided>=7?18000:55000;
   int active=-1;
   static int nextT[24000],payT[24000];
   int order=-1;
   auto prep=[&](int x){
      static int bucket[2000];int limit=n*n+3*n+1;int high=0;
      for(int i=0;i<limit;i++)bucket[i]=-1;
      int sums[40];
      for(int i=0;i<n;i++)if(i!=c&&i!=x)
          sums[i]=admit(x,i,0)+admit(x,i,1)+admit(x,i,2);
      for(int k=0;k<len;k++){
          if(list[k].q&bit(x))continue;
          int v=min(degree[x],(sums[wa[k]]+sums[wb[k]]+sums[wd[k]])/3);
          payT[k]=v-list[k].cost;
          int key=payT[k]+n*n;
          if(key<0||key>=limit)__builtin_trap();
          nextT[k]=bucket[key];bucket[key]=k;high=max(high,key);
      }
      order=-1;
      for(int i=0;i<=high;i++)if(bucket[i]>=0){
         int q=bucket[i];while(nextT[q]>=0)q=nextT[q];
         nextT[q]=order;order=bucket[i];
      }
      active=x;
   };
   if(detailed){
      estimateRoot(goal-A+1-best);
      if(!fourth||netR+best+A<=goal)return 0;
      need=goal-A-paidR+1;
      for(int i=0;i<n;i++)older[i]=-1;
   }
   int lo=0,hi=0;
   for(int x=0;x<n;x++)if(x!=c){
      int j=0;
      for(int i=0;i<t[x];i++){
         auto y=T[x][i];
         if(avoidSmall[x]<=budget&&high(x,y)>=need+max(avoidSmall[x],y.miss+y.extra))T[x][j++]=y;
      }
      t[x]=j;
   }
   for(int x=0;x<n;x++)if(x!=c)for(int i=0;i<t[x];i++){
     auto y=T[x][i];
     if(high(x,y)<need+y.miss+y.extra)continue;
     for(int j=0;j<i;j++){
       auto z=T[x][j];
       if(y.u==z.u||y.u==z.v||y.v==z.u||y.v==z.v)continue;
       int due=max(avoidSmall[x],max(y.miss,z.miss)+max(y.extra,z.extra));
       int g=(netbox[y.u][z.u]+netbox[y.u][z.v]+netbox[y.v][z.u]+netbox[y.v][z.v])/4;
       if(degree[x]+g<need+due||due>budget||due>merit+2*(degree[x]+g+A-goal-1))continue;
       int s[2]={y.u,y.v},r[2]={z.u,z.v};
       for(int a=0;a<2;a++)for(int b=0;b<2;b++){
         int v=0;
         for(int i=0;i<2;i++)for(int j=0;j<2;j++)v+=prices[s[i^a]][r[j^b]][1+i+j];
         g=min(g,v);
       }
       if(degree[x]+g<need+due||due>budget||due>merit+2*(degree[x]+g+A-goal-1))continue;
       int paidGrid=min(g,(paidBox[y.u][z.u]+paidBox[y.u][z.v]+paidBox[y.v][z.u]+paidBox[y.v][z.v])/4);
       int paidRoom=paidR+paidGrid+paidDegree[x]+A-goal-1;
       if(paidRoom<max(y.miss,z.miss)+max(y.extra,z.extra))continue;
       int ia=list[y.ix].id,ib=list[z.ix].id;
       W Y=row4(y.ix),Z=row4(z.ix);
       int m=unionLoss(Y,Z,y.miss,z.miss);
       due=m+common(ia,ib,Y,Z);
       if(due>budget||due>paidRoom||merit+2*(degree[x]+g+A-goal-1)<due)continue;
       if(degree[x]+g<need+due||due>budget||due>merit+2*(degree[x]+g+A-goal-1))continue;
       due+=follow(ia,ib,Y,Z);
       if(due>budget||due>paidRoom||g+degree[x]+netR+A<=goal)continue;
       if(degree[x]+g<need+due||due>budget||due>merit+2*(degree[x]+g+A-goal-1))continue;
       if(detailed){
          g=front(x,y.u,y.v,z.u,z.v,g);
          if(degree[x]+g<need+due||due>budget||due>merit+2*(degree[x]+g+A-goal-1))continue;
          paidGrid=min(g,paidGrid);
          if(paidR+paidGrid+paidDegree[x]+A-goal-1<due)continue;
          int A1=rootPoss(x,y.u,y.v,z.u,z.v,due,false);
          int A2=rootPoss(x,y.u,y.v,z.u,z.v,due,true);
          int R1=max(x-p,p-x)<max(c-p,p-c)?-10000:rcap[x];
          int R2=max(max(rcapPair[min(y.u,z.u)][max(y.u,z.u)],rcapPair[min(y.u,z.v)][max(y.u,z.v)]),
                     max(rcapPair[min(y.v,z.u)][max(y.v,z.u)],rcapPair[min(y.v,z.v)][max(y.v,z.v)]));
          int need2=goal-A+1;
          if(max(A1,A2)+degree[x]+g<need2)continue;
          if(!indexed){indexed=true;ledgerH();}
          bool hit=false;if((effort+=10)>timeout)return raw;
          auto a=issue(Y,ia),b=issue(Z,ib);
          if(active!=x)prep(x);
          for(int k=order;k>=0;k=nextT[k]){
             if(payT[k]+g+max(R1,R2)<need2)break;if(++effort>timeout)return raw;
             auto &item=list[k];int cap=item.cost;
             if(degree[x]+g<need+cap)continue;
             W P=item.q;
             if((P&bit(x))||!ap(Y&P)||!ap(Z&P))continue;
             if((card(P&Y)==2&&prefer(low((P&Y)&~bit(c)),x))||
                (card(P&Z)==2&&prefer(low((P&Z)&~bit(c)),x)))continue;
             int sum=0;
             for(int index=0;index<=2;index++){
                int u=index==0?wa[k]:index==1?wb[k]:wd[k];
                for(int j=0;j<=2;j++)sum+=paid(x,u,j);
             }
             int lower=min(paidDegree[x],sum/3);
             if(paidR+paidGrid+lower<need2+due)continue;
             auto &bills=price(x,k);
             int z1=bills.v1,z2=bills.v2;
             if(g+z1+max(A1,A2)<need2)continue;
             int Q1=-10000,V1=-10000;
             if(z1+g+A1>=need2){
                 for(W v=P&~bit(c);v;v&=v-1){
                     int u=low(v),i=min(x,u),j=max(x,u);
                     Q1=max(Q1,netPair[i][j]);V1=max(V1,rcapPair[i][j]);
                 }
             }
             Q1=min(Q1,A1);
             V1=min(V1,R1);
             if(z1+g+min(Q1,V1-cap)<need2&&z2+g+min(A2,R2-cap)<need2)continue;
             if(!item.ix){item.ix=1;item.info=issue(P,item.id);}
             auto d=item.info;
             if(!viable(a.m0&b.m0&d.m0,a.m1&b.m1&d.m1,a.m2&b.m2&d.m2))continue;
             int share=joint3(a,b,d),delta=share+multi(a,b,d);
             if(z1+g+min(Q1,V1-delta)<need2&&z2+g+min(A2,R2-delta)<need2)continue;
             int charge=delta+after3(a,b,d);
             if(degree[x]+g<need+charge||paidR+min(degree[x],z1)+g<need2+charge)continue;

             bool go=z1+g+min(Q1,V1-charge)>=need2;
             bool go2=z2+g+min(A2,R2-charge)>=need2;
             if(!go&&!go2)continue;
             auto *pool=candidate();
             int *links=link();
             W done=0;
             for(int pass=-2;pass<5&&!hit;pass++){
               int where=max(pass,0);
               if(where?!go2:!go)continue;
               int e=where?(where<=2?y.u:y.v):x,f=where?(where%2==1?z.u:z.v):x;
               if(!where){int i=pass==-2?wa[k]:pass==-1?wb[k]:wd[k];f=i;}
               int deg=where?z2:z1;
               for(int id=contact[min(e,f)][max(e,f)];id>=0;id=links[id]){
                if(++effort>timeout)return raw;auto q=pool[id/10];W H=q.H;
                int slack=q.cap+deg+g-need2;
                if(q.reduced+deg+g<need2+q.debt)break;
                if(where?(H&bit(x)):(H&done))continue;
                if(slack<charge||(where&&slack<older[x]))continue;
                if(q.reduced+deg+g<need2+max(q.debt,charge))continue;
                if(q.reduced+paidGrid+min(lower,deg)<need2+due)continue;
                if(!ap(Y&H)||!ap(Z&H)||!ap(P&H))continue;
                auto f=issue(H,800000+q.index);
                if(!viable(a.m0&b.m0&d.m0&f.m0,a.m1&b.m1&d.m1&f.m1,a.m2&b.m2&d.m2&f.m2))continue;
                int cost=share+multi(a,b,d,f.index)+extra4(a,b,d,f);
                if(slack<cost||q.reduced+deg+g<need2+cost)continue;
                lastH=f.index; cost+=after3(a,b,d,H);
                if(slack<cost||q.reduced+deg+g<need2+cost)continue;
                if(earlier(H,Y,Z,P,x)||earlier(H,Z,Y,P,x)||earlier(H,P,Y,Z,x)||
                   earlier(P,Y,Z,H,x)||earlier(P,Z,Y,H,x))continue;
                if((effort+=100)>timeout)return raw;if(!cover(a,b,d,f,q.cap,deg,g,need2,cost,where!=0))continue;
                hit=true;break;
               }
               if(!where)done|=bit(f);
             }
             if(hit)break;
          }
          if(!hit)continue;
       }
       worst[2]=x;worst[3]=100*y.u+y.v;worst[4]=100*z.u+z.v;
       return raw;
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
             U+=fee+solo(x,i,b,inside[x]);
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
      int d=j-i+1;int e=d>=4&&((i<=c&&j>=c)||d>=h)&&n-1-j>=Right[i];
      Q[i][j]=e+uncovered(i-1,j)+uncovered(i,j+1)-uncovered(i-1,j+1);
   }
   fixture=project(0);
   if(fixture.toll>room)return 0;
   int q=p-1;
   for(int i=0;i<=p;i++){
      while(q+1<n&&uncovered(i,q+1)>room-fixture.toll)q++;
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
       through[x]=min(through[x],h*(n-3)-C(h)+(n<=36?1:2));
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
    int ret=h*(n-3)-C(h)+2+(7*(n-h+1))+A-goal;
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
       if(undecided<=21&&distribute(2,A,ret))return 1;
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
 if(n>32||n<22||h!=4||p<0||p>=n||c<0||c>=n)return -2;
 mark::init(n);Board b{};b.n=n;b.h=h;b.c=c;b.p=p;b.ct=0;b.goal=g;b.guard=guard;b.limit=limit;b.tax=tax;b.clip=clip;b.panel();
 int vmax=h*(n-3)-C(h)+2+(7*(n-h+1));
 if(b.area(p,p)+vmax<=g){hold[79]=0;return 1;}
 b.init();
 for(int i=0;i<=p;i++){b.Left[i]=n-p;b.Right[i]=0;}
 int a=b.rec(hold);hold[79]=b.ct;
 return a;
}
