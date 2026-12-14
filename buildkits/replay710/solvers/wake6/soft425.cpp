#include "color422.hpp"
namespace color422 {
#include "incremental.hpp"
}
#include "turn422.hpp"
// K=6 covers short and split cases. K=7 covers the complementary minimum-six case.
static int n,p,a,t,hlo,hhi,K,z,e,q;
static Price headprice[64][64],offprice[64][64];
static constexpr int INF=1000000;
static int sizes[10][64][64],selected;
static int code[64],g4[64][64],first[10][64],bill[10][64],reason[10][64];
static int correction4(int x,int y){
    if(x>y)return correction4(y,x);
    int a=mn(x,n-1-y),b=mx(x,n-1-y);
    switch(y-x){
      case 6:return ((a>=3&&b>=6)||b>=12)+(a>=3&&b>=12)+(a>=12);
      case 10:return a>=20;
      case 12:return ((a>=6&&b>=12)||b>=24)+(a>=6&&b>=24);
      case 18:return (a>=9&&b>=18)||b>=36;
    }
    return 0;
}
static void make(Price m[64][64],int minsize,int *tax){
    int L=p-a+1,R=p+t-1;
    if(a)matrix(m,n,p,L,R,z,e,minsize,tax+64*(minsize-5));
    else for(int x=0;x<n;x++)for(int y=x+1;y<n;y++) {
        int price=n-minsize+2+tax[64*(minsize-5)+y-x];
        m[x][y]=m[y][x]={price,price,1000};
    }
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
       auto &r=m[x][y];
       r.base=r.clip=mn(r.base,n-4+g4[x][y]);
       r.top=mx(0,r.top);
       if(minsize>K){
           r.base=r.clip=mn(r.base,headprice[x][y].base);
           r.top=mn(r.top,headprice[x][y].top);
       }
       m[y][x]=r;
    }
}
static void ordered(int x,Price* costs,int* seq){
    int u=0;
    for(int y=0;y<n;y++)if(x!=y){
       int i=u++, d=costs[y].base-costs[y].top;
       while(i>0&&costs[seq[i-1]].base-costs[seq[i-1]].top<d)seq[i]=seq[i-1],i--;
       seq[i]=y;
    }
}
static constexpr int cover[]={0,0,0,2,3,6,8,14,21,29};
static int shared4[10][64];
static int unordered(int x,Price* r,int excluded,int width,int prior,int skipped=-1){
   // Upper bound on stars with exactly width partners, with all hits
   // not covered by prior. One of these bounds is a sum divided by 3.
   int f[10][2]={},hits[3][2]={};
   for(int y=0;y<n;y++)if(x!=y&&y!=skipped){
      int H=r[y].fee(excluded);
      int L=mn(H,n-excluded-width-3+sizes[excluded?selected:K][x][y]);
      int w[2]={H+2*L,L};
      for(int u=0;u<2;u++){
         if(w[u]>f[width-1][u]){
            int j=width-1;
            while(j&&w[u]>f[j-1][u])f[j][u]=f[j-1][u],j--;
            f[j][u]=w[u];
         }
         for(int j=0;j<3;j++)if(code[y]&(1<<j))hits[j][u]=mx(hits[j][u],w[u]);
      }
   }
   for(int u=0;u<2;u++){
      for(int j=0;j<3;j++)if(!(prior&(1<<j)))f[width-1][u]=mn(f[width-1][u],hits[j][u]);
      for(int i=1;i<width;i++)f[0][u]+=f[i][u];
   }
   return mn(f[0][0]/3,f[0][1]+cover[width]);
}
static void firststars(){
    for(int x=0;x<n;x++){
       int idx[64],dp[10][8],aux[10]={},g=0;
       auto r=headprice[x];ordered(x,r,idx);
       for(auto &v:dp)for(int&u:v)u=-INF;
       dp[0][0]=0;
       for(int i=0;i<n-1;i++){
          int y=idx[i];
          g=mx(g,g4[x][y]);
          for(int j=mn(i,hhi-2);j>=0;j--)aux[j+1]=mx(aux[j+1],aux[j]+r[y].fee(1+j));
          for(int j=mn(i,hhi-1);j>=0;j--){
             int f=r[y].fee(j);
             for(int m=0;m<8;m++)dp[j+1][m|code[y]]=mx(dp[j+1][m|code[y]],dp[j][m]+f);
          }
       }
       int best=0;
       for(int h=1;h<=hhi;h++){
          best=mx(best,mn(dp[h][7],unordered(x,r,0,h,0)));
          if(h>=hlo)
             shared4[h][x]=n-4+g+aux[h-1]+n;
          first[h][x]=best;
       }
    }
}
static int stars[7][7];
static void otherstars(){
    for(auto&v:stars)for(int&u:v)u=0;
    for(int x=0;x<n;x++){
       int idx[64],dp[7][7]={};
       auto r=offprice[x];ordered(x,r,idx);
       for(int i=0;i<n-1;i++){
          int y=idx[i];
          for(int b=0;b<=5;b++)for(int j=mn(5,i);j>=0;j--)
             dp[b][j+1]=mx(dp[b][j+1],dp[b][j]+r[y].fee(b+j));
       }
       for(int b=0;b<6;b++)for(int w=1;w<=6;w++){
          dp[b][w]=mx(dp[b][w],dp[b][w-1]);
          stars[b][w]=mx(stars[b][w],dp[b][w]);
       }
    }
}

struct Top {
    int v[12]={},hit[3]={};
    void add(int w,int f,int x){
        if(f>v[w-1]){
            int i=w-1;
            while(i>0&&f>v[i-1])v[i]=v[i-1],i--;
            v[i]=f;
        }
        for(int i=0;i<3;i++)if(code[x]&(1<<i))hit[i]=mx(hit[i],f);
    }
    int sum(int w,int old)const{
        int total=0,last=v[w-1];
        for(int j=0;j<w-1;j++)total+=v[j];
        for(int i=0;i<3;i++)if(!(old&(1<<i)))last=mn(last,hit[i]);
        return total+last;
    }
};
struct Block{
   int val[8];
   void build(int u,int v,int b){
     int p1=0,p2=0;
     if(u<=0||v<=0||u+b>6||v+b>6)__builtin_trap();
     for(int i=0;i<u;i++)p1+=stars[b+i][v];
     for(int i=0;i<v;i++)p2+=stars[b+i][u];
     for(int &l:val)l=mn(p1,p2);
     // Each row sums partners independently. Upper bound on the total by
     // the sums in either direction or half the sum on the disjoint union.
     int scores[64][64][3];
     for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
        auto &r=offprice[x][y];
        int ordered=0;
        for(int j=0;j<u;j++)for(int i=0;i<v;i++)ordered+=r.fee(b+i+j);
        int H=r.fee(b),L=mn(H,n-b-u-v-2+sizes[selected][x][y]);
        int tmp[3]={ordered,H+2*L,u==1||v==1?L:H+3*L};
        for(int j=0;j<3;j++)scores[x][y][j]=scores[y][x][j]=tmp[j];
     }
     for(int j=0;j<3;j++){
        int den=j==0?u*v:j==1?3:u*v==mx(u,v)?1:4;
        int add=j==2?(den==1?cover[mx(u,v)]:u*cover[v]+v*cover[u]):0;
        Top forward[8],backward[8],both[8];
        for(int x=0;x<n;x++){
             Top row,col;
             for(int y=0;y<n;y++)if(x!=y){
                int f=scores[x][y][j];row.add(v,f,y);col.add(u,f,y);
             }
             for(int m=0;m<8;m++){
                int a=row.sum(v,m),b=col.sum(u,m);
                forward[m].add(u,a,x);
                backward[m].add(v,b,x);
                both[m].add(u+v,mx(a,b),x);
             }
        }
        for(int m=0;m<8;m++){
           int sum=mn(forward[m].sum(u,m),mn(backward[m].sum(v,m),both[m].sum(u+v,7)/2));
           val[m]=mn(val[m],(sum+add)/den);
        }
     }
   }
};
static Block cache[7][7][7];
static int stamp[7][7][7],clock_;
static int tail(int u,int v,int b,int mask=7){
    auto &z=cache[u][v][b];
    int &s=stamp[u][v][b];
    if(s!=clock_)z.build(u,v,b),s=clock_;
    return z.val[mask];
}


// Separation of the first two positions in the split calculation,
// and fixing a member of length four when every short member extends it.
struct RowTop {
   int v[8]={},at[8]={},hit[3]={};
   void add(int w,int cost,int y){
      if(cost>v[w-1]){
         int i=w-1;
         while(i&&cost>v[i-1])v[i]=v[i-1],at[i]=at[i-1],i--;
         v[i]=cost;at[i]=y;
      }
      for(int i=0;i<3;i++)if(code[y]&(1<<i))hit[i]=mx(hit[i],cost);
   }
   int sum(int w,int old,int x,int y)const{
      int value=0,used=0,last=0;
      for(int i=0;i<w+2;i++)if(at[i]!=x&&at[i]!=y){
         if(++used==w){last=v[i];break;}
         value+=v[i];
      }
      for(int i=0;i<3;i++)if(!(old&(1<<i)))last=mn(last,hit[i]);
      return value+last;
   }
};
struct Weight {
   int w[3];
   Weight(int u,int v,int b,int x,int y){
       auto r=offprice[x][y];
       int H=r.fee(b),L=mn(H,n-b-u-v-2+sizes[selected][x][y]);
       w[0]=0;for(int i=0;i<u;i++)for(int j=0;j<v;j++)w[0]+=r.fee(b+i+j);
       w[1]=H+2*L;w[2]=H+3*L;
   }
};
static int side[64];
static void split4(int h){
    // Y=P the common 4-AP. Instead of 3 arbitrary rows,
    // enumerate P and try every choice of first point x.
    int scores[64][64][3];
    for(int x=0;x<n;x++){
       side[x]=0;
       for(int y=x+1;y<n;y++){
          Weight f(3,5,1,x,y);
          for(int i=0;i<3;i++)scores[x][y][i]=scores[y][x][i]=f.w[i];
       }
    }
    int L=p-a+1,R=p+t-1;
    for(int d=1;3*d<n;d++)for(int s=0;s+3*d<n;s++){
        W P=ray[d][4]<<s;
        if(!color422::eligible(P,p,L,R,z,q,true))continue;
        int mask=0;
        for(W f=P;f;f&=f-1)mask|=code[low(f)];
        if(mask!=7)continue;
        for(W f=P;f;f&=f-1){
           int x=low(f),upper=tail(3,5,1,code[x]);
           Top rows[3];
           for(int y=0;y<n;y++)if(!(P&bit(y))){
              int w[3]={};
              for(W g=P^bit(x);g;g&=g-1){
                 int *cost=scores[low(g)][y];
                 for(int i=0;i<3;i++)w[i]+=cost[i];
              }
              for(int i=0;i<3;i++)rows[i].add(5,w[i],y);
           }
           upper=mn(upper,rows[0].sum(5,code[x])/15);
           upper=mn(upper,rows[1].sum(5,code[x])/3);
           upper=mn(upper,(rows[2].sum(5,code[x])+3*cover[5]+5*cover[3])/4);
           side[x]=mx(side[x],upper);
        }
    }
}
static void symmetric(int d,int b,bool paired){
    // Tail lists of equal size d, the positions x[,y] absent
    // from both. When paired, the middle term has one root y
    // and five partners that miss x and y and hit all requirements
    // left unsatisfied by x.
    RowTop v[3][64];
    for(int x=0;x<n;x++){
       side[x]=0;
       for(int y=x+1;y<n;y++){
          Weight score(d,d,b,x,y);
          for(int k=0;k<3;k++){
             v[k][x].add(d+2,score.w[k],y);
             v[k][y].add(d+2,score.w[k],x);
          }
       }
    }
    for(int x=0;x<n;x++)for(int y=paired?x+1:-1;y<(paired?n:0);y++){
       int prior=code[x]|(paired?code[y]:0);
       int mid=paired?mn(tail(1,5,1),unordered(y,offprice[y],1,5,code[x],x)):0;
       int rev=paired?mn(tail(1,5,1),unordered(x,offprice[x],1,5,code[y],y)):0;
       int val=tail(d,d,b,prior);
       for(int k=0;k<3&&(side[x]<mid+val||(paired&&side[y]<rev+val));k++){
          int w=0,tab[10]={},hits[3][2]={};
          for(int u=0;u<n;u++)if(u!=x&&u!=y){
             int price=v[k][u].sum(d,prior,x,y);
             for(int i=0;i<3;i++)if((code[u]&~prior)&(1<<i)){
                int *g=hits[i];
                if(price>g[0])g[1]=g[0],g[0]=price;
                else if(price>g[1])g[1]=price;
             }
             if(price>tab[2*d-1]){
                int j=2*d-1;
                while(j>0&&price>tab[j-1])tab[j]=tab[j-1],j--;
                tab[j]=price;
             }
          }
          for(int j=0;j<2*d;j++)w+=tab[j];
          int deduct=0;
          for(int i=0;i<3;i++)if(!(prior&(1<<i))){
              int *g=hits[i];
              deduct=mx(deduct,mx(0,tab[2*d-2]-g[0])+mx(0,tab[2*d-1]-g[1]));
          }
          w-=deduct;
          val=mn(val,k==0?w/(2*d*d):k==1?w/6:(w/2+2*d*cover[d])/4);
       }
       side[x]=mx(side[x],val+mid);
       if(paired)side[y]=mx(side[y],val+rev);
    }
}


static int deduct[10][64],initial[10][64],bigbill[10][64],shortbill[10][64],special[10][64],ordinarybill[10][64],split62[10][64];
static int sidecopy[10][64],fiveclass[5];
static Price costcopy[10][64][64];

namespace label6 {
static int all,at[64];
static void prepare(){
    W labels=0,byroot[64]={};
    for(int g=1;4*g<n;g++)for(int s=0;s+4*g<n;s++){
        W P=ray[g][5]<<s;
        W extensions=0;
        for(W f=less(n)^P;f;f&=f-1){
            int i=low(f);W V=P|bit(i);
            if(!ap(V)&&color422::eligible(V,p,p-a+1,p+t-1,z,q,true))extensions|=bit(i);
        }
        labels|=extensions;
        for(W f=P;f;f&=f-1)byroot[low(f)]|=extensions;
    }
    all=pop(labels);
    for(int x=0;x<n;x++)at[x]=pop(byroot[x]);
}
static int residual(int t){
    return all+(n-1)/6+mx(2+5*t,13);
}
static int five(int h,int x){
    return h==6?mn(n,residual(5)):mn(n-9,at[x]+2*h);
}
}
#include "degree.hpp"
#include "splitcost.hpp"
static void markcost(int h){
  bool reuse=K==7&&h==7&&hlo==6;
  if(!reuse)++clock_;
  for(int x=0;x<n;x++)for(int y=0;y<n;y++)costcopy[h][x][y]=offprice[x][y];
  if(!reuse)otherstars();
  // h>6 forces every witness of size at most six to contain c.
  // For h=6, x stands for any first position, whose avoiding list
  // may be shorter than six.
  int w=h==6?6:5;
  int independent=0;
  int bridge[64]={};
  if(K==6){
      split4(h);
      for(int i=0;i<n;i++)bridge[i]=side[i];
      if(!((h==7&&n<=35)||(h==8&&n<=44)||h==9))symmetric(4,2,true);
  }else {
    if(!reuse){symmetric(5,1,false);rowgroup::improve(h,side);}
    for(int x=0;x<n;x++)sidecopy[h][x]=side[x];
    if(reuse){
        for(int x=0;x<n;x++){
            degree::last[h][x]=sidecopy[h][x];
            for(int d=2;d<=7;d++)degree::cap[h][x][d]=degree::cap[h-1][x][d];
        }
    }else degree::prepare(h);
  }
  if(K==7&&h==6){
      for(int r=2;r<=4;r++){
        int m=a?mn(n-r+1,label6::residual(6-r)):n-r+1;
        fiveclass[r]=tail(5-r,6-r,r)+tail(1,1,5)+2*m;
        int linear=tail(6-r,6-r,r)+2*(1+5*(7-r));
        independent=mx(independent,tail(r,6,0)+mx(fiveclass[r],linear));
      }
  }
  for(int x=0;x<n;x++){
      int v=independent,i0=0;bigbill[h][x]=shortbill[h][x]=0;
      deduct[h][x]=0;special[h][x]=independent;
      ordinarybill[h][x]=split62[h][x]=0;
      auto use=[&](int j,int y){
          y+=first[h][x];
          if(j==43)y+=mn(0,shared4[h][x]-(first[h][x]+2*(n-3)));
          if(j==20||j==30||j==42||j==43||j==52||j==54||j==71)
              bigbill[h][x]=mx(bigbill[h][x],y);
          if(j<60)shortbill[h][x]=mx(shortbill[h][x],y);
          if(j==43)special[h][x]=mx(special[h][x],y);
          if(j!=62)ordinarybill[h][x]=mx(ordinarybill[h][x],y);
          else split62[h][x]=mx(split62[h][x],y);
          if(y>v)v=y,i0=j;
      };
      auto duel=[&](int j,int u,int m,int lo,int hi,int reserve){
          for(int i=lo;i<=hi;i++){
             int sum=tail(u-i,m-i,i,i==1?code[x]:7)+2*reserve;
             if(j==43&&i==1)sum=mn(sum,bridge[x]+2*reserve);
             for(int k=1;k<i;k++)sum+=stars[k][w];
             use(j,sum);
          }
      };
      if(K==6){
         // A shortest set versus a six-member avoiding d.
         duel(20,2,6,1,1,n+7);duel(30,3,6,1,2,n+6);
         duel(41,4,6,1,2,1);
         duel(42,4,4,2,3,n+3);duel(42,4,5,2,3,n+3);
         duel(43,4,6,1,2,n-3);
         if(!((h==7&&n<=35)||(h==8&&n<=44)||h==9)){
         duel(51,5,6,1,3,1);
         duel(52,5,5,2,3,n-2);
         duel(53,5,5,4,4,6);
         for(int b=1;b<4;b++){
             int sum=tail(4-b,6-b,b)+tail(1,1,4);
             for(int k=1;k<b;k++)sum+=stars[k][w];
             use(54,sum+2*(n-4));
         }
         for(int r=2;r<=4;r++)for(int b=1;b<r;b++){
            int sum=tail(r-b,6-b,b)+tail(6-r,6-r,r);
            // With b=1 the splitting witness T uses x, so its
            // (6-b) remaining points supply any hits missed by x.
            // We use no extra obligations on I minus B.
            for(int k=1;k<b;k++)sum+=stars[k][w];
            if(r==2)sum=mn(sum,side[x]);
            use(60+r,sum);
         }
         }
      } else {
         // Repeated five-set met by an outside member.
         // Missing the entire five-set forces two extension labels.
         int m=a?label6::five(h,x):(h==6?n:n-9);
         use(71,tail(4,5,1)+tail(1,1,5)+2*m);
         // All pairwise intersections are singletons. The residual
         // case with one outside member also has the stated reserve.
         use(72,degree::cost(h,x));
      }
      initial[h][x]=bill[h][x]=v;reason[h][x]=i0;
  }
}
static int occupancy[10][64],global[10][64],peak[10][64];
static void count(){
  auto &all=color422::cls;
  for(int h=hlo;h<=hhi;h++){
    int most=0;
    for(int x=0;x<n;x++)occupancy[h][x]=0;
    if(h<=K){for(int x=0;x<n;x++)occupancy[h][x]=all.size;continue;}
    for(int j=0;j<all.size;j++){
       W v=0;
       for(int u=all.head[j];u>=0;u=all.back[u]){
          W y=all.vertex[u];
          if(pop(y)>=h){v=less(n);break;}
          v|=y;
       }
       if(v==less(n))most++;
       else for(;v;v&=v-1)occupancy[h][low(v)]++;
    }
    for(int x=0;x<n;x++)occupancy[h][x]+=most;
  }
}
static int aggregate(int scores[10][64],int*o){
    int best=0;
    for(int h=hlo;h<=hhi;h++){
       int v=0;
       for(int x=0;x<n;x++){
          int u=scores[h][x]+bill[h][x];
          if(u>best){
             best=u;o[0]=u;o[1]=h;o[2]=bill[h][x];o[3]=scores[h][x];o[4]=x;o[5]=reason[h][x];
          }
          v=mx(v,u);
       }
       o[8+h-6]=v;
    }
    return best;
}
extern "C" int sound(int n_,int L0,int H,int p_,int k_,int a_,int t_,int z_,int e_,int q_,int* tax,int *o){
    n=n_;p=p_;hlo=L0;hhi=(k_==7&&H==9?8:H);K=k_;
    a=a_;t=t_;z=z_;e=e_;q=q_;
    if(n<31||n>59||K<6||K>7||hlo<6||hhi>9||hlo>hhi)__builtin_trap();
    int L=p-a+1,R=p+t-1;
    bool base=!a;
    int mode=o[15],target=o[14];
    if(base)for(auto &v:color422::reused::old)v.classes=0;
    color422::setup(p,L,R,z,e,K);
    if(!mode){
        init(n);
        W C=less(n);
        for(int i=1;i<=a;i++){
            int j=e/i+1;
            if(j<=t&&(a-i+1)*(t-j+1)<=z)j=q/i+1;
            if(j<=t&&i+j-1<pop(C))C=less(p+j)^less(p-i+1);
        }
        for(int x=0;x<n;x++){
            code[x]=int(!!(C&bit(x)))+2*(x<=p)+4*(x>=p);
            for(int y=0;y<n;y++)if(x!=y)g4[x][y]=correction4(x,y);
        }
        for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)for(int j=6;j<=9;j++)
            sizes[j][y][x]=sizes[j][x][y]=mn(g4[x][y],tax[64*(j-5)+y-x]-(j-6));
        make(headprice,K,tax);firststars();
        if(K==7&&a)label6::prepare();
        for(int h=hlo;h<=hhi;h++){
            if(h>K&&z+e-q<=8)make(offprice,h,tax);
            else if(h>K){
                for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
                    int gap=mx(x,y)-mn(x,y);
                    Price u=headprice[x][y];
                    u.base=u.clip=mn(u.base,n-h+2+tax[64*(h-5)+gap]);
                    offprice[x][y]=u;
                }
            }
            else for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y)offprice[x][y]=headprice[x][y];
            selected=mx(h,K);markcost(h);
        }
        if(!base&&aggregate(global,o)<=target){
            for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++)peak[h][x]=global[h][x];
            return o[0]/2;
        }
        color422::cap(n,L,R,p,z,q,K);
    }
    bool parity=true;
    bool third=mode>=2;
    for(auto&r:peak)for(int &u:r)u=0;
    for(int i=parity?1:0;i<=(parity?3:0);i++)for(int j=third?1:0;j<=(third?4:0);j++){
        if(!base&&mode<=1){
            color422::reused::paint_saved(i,mode==1);
#ifdef CHECK_CLASSES
            color422::reused::audit(i);
#endif
        } else color422::paint(i,j);
        count();
        for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++)peak[h][x]=mx(peak[h][x],occupancy[h][x]);
    }
    for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++){
       if(!base||mode>0)peak[h][x]=mn(global[h][x],peak[h][x]);
       if(h>K&&bill[h][x]+peak[h][x]>target){
           // Every measured interval shorter than h contains x.
           int absent=0,charged=0;
           for(int i=0;i<a&&i<h;i++)for(int j=0;j<t&&i+j+1<h;j++){
               if(i+j+1<K||x<p-i||x>p+j){
                   absent++;
                   if(!i||!j||(a-i)*(t-j)>z)charged++;
               }
           }
           if(absent>q||charged>e)peak[h][x]=-INF;
           else if(mode>=3){
               int best=0;
               for(int i=1;i<=3&&best<peak[h][x];i++)for(int j=1;j<=4;j++){
                   color422::paint(i,j,x,h);
                   best=mx(best,color422::cls.size);
               }
               peak[h][x]=mn(peak[h][x],best);
           }
       }
       if(base)global[h][x]=peak[h][x];
    }
    for(int i=0;i<14;i++)o[i]=0;
    o[6]=color422::total;
    for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++){
       o[12]=mx(o[12],mx(special[h][x],bigbill[h][x]-deduct[h][x])+peak[h][x]);
       o[13]=mx(o[13],mx(special[h][x],shortbill[h][x]-deduct[h][x])+peak[h][x]);
    }
    return aggregate(peak,o)/2;
}
#include "trace.hpp"

// Optional refinement, always within the preceding rectangle and colour
// calculation. The candidate lists can be abandoned without using them.
namespace delta {
static constexpr int Max=120000;
static W bags[10][Max];
static int length[10];
static int tour(int m,Price *row,int x,W mask,int b){
    // One hit list of prescribed positions. The two projected
    // bounds and any single order are all valid.
    int v[10],u=0,sum=0,s1=0,s2=0;
    for(;mask;mask&=mask-1){
        int y=low(mask);
        int H=row[y].fee(b);
        int L=mn(H,n-b-m-3+sizes[b?selected:K][x][y]);
        s1+=H+2*L;s2+=L;
        int d=row[y].base-row[y].top;
        int j=u++;
        while(j&&row[v[j-1]].base-row[v[j-1]].top<d)v[j]=v[j-1],j--;
        v[j]=y;
    }
    if(u!=m)__builtin_trap();
    for(int i=0;i<m;i++)sum+=row[v[i]].fee(b+i);
    return mn(sum,mn(s1/3,s2+cover[m]));
}
static bool gather(){
    using namespace traces;
    int l=p-a+1,r=p+t-1;
    W outside=less(l)|(less(n)^less(r+1));
    int ext=pop(outside);
    if(ext>12||!a)return false;
    int A=arms(l,p,left),T=arms(p,r,right);
    for(int j=6;j<=hhi;j++)length[j]=0;
    for(int i=0;i<A;i++){
       W u=left[i];if(pop(u)>hhi)continue;
       for(int j=0;j<T;j++){
          W w=right[j];
          if((w^u)&bit(p))continue;
          W V=u|w;
          int d=pop(V);
          if(d+ext<6||d>hhi||!color422::eligible(V,p,l,r,z,q,false))continue;
          for(W b=outside;;b=(b-1)&outside){
              W Y=V|b;int m=pop(Y);
              if(m>=6&&m<=hhi&&(Y&less(p+1))&&(Y&~less(p))){
                 if(length[m]==Max)return false;
                 bags[m][length[m]++]=Y;
              }
              if(!b)break;
          }
       }
    }
    return true;
}

static bool witnesses(){
    int key[]={n,p,K,hhi,a,t,z,e,q};
    static int prev[9];
    static bool have;
    bool same=true;
    for(int i=0;i<9;i++)if(key[i]!=prev[i]){
        same=false;prev[i]=key[i];
    }
    if(!same)have=gather();
    return have;
}
static int actual[64],middle[64][64],finalterm[64][64];
static int T[64][64][3];
static void split(int h,W active){
    if(!active)return;
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)if(x!=y){
       middle[x][y]=0;finalterm[x][y]=0;
       auto r=offprice[x][y];
       int H=r.fee(2),L=mn(H,n-12+sizes[selected][x][y]);
       int *f=T[x][y];
       f[0]=0;for(int j=0;j<4;j++)for(int k=0;k<4;k++)f[0]+=r.fee(2+j+k);
       f[1]=H+2*L;f[2]=H+3*L;
    }
    for(int i=0;i<length[6];i++){
       W Y=bags[6][i];
       if(!(Y&active))continue;
       W other=less(n)^Y;
       int sums[64][3];
       for(W f=other;f;f&=f-1){
          int u=low(f);
          for(int k=0;k<3;k++)sums[u][k]=0;
          for(W g=Y;g;g&=g-1){
             int *t=T[u][low(g)];
             for(int k=0;k<3;k++)sums[u][k]+=t[k];
          }
       }
       for(W g=Y&active;g;g&=g-1){
           int x=low(g);W rem=Y^bit(x);
           for(W t=other;t;t&=t-1){
              int y=low(t);
              middle[x][y]=mx(middle[x][y],tour(5,offprice[y],y,rem,1));
           }
           for(W t=rem;t;t&=t-1){
              int y=low(t);
              if(y<x&&(active&bit(y)))continue;
              Top v[3];
              for(W f=other;f;f&=f-1){
                  int u=low(f);
                  for(int k=0;k<3;k++)v[k].add(4,sums[u][k]-T[u][x][k]-T[u][y][k],u);
              }
              int mask=code[x]|code[y];
              int cost=mn(v[0].sum(4,mask)/16,mn(v[1].sum(4,mask)/3,(v[2].sum(4,mask)+8*cover[4])/4));
              finalterm[x][y]=finalterm[y][x]=mx(finalterm[x][y],cost);
           }
       }
    }
}
static void reduce(int h,int target,int force){
    selected=mx(h,K);
    W active=0;
    for(int x=0;x<n;x++)if(bill[h][x]+peak[h][x]>target)active|=bit(x);
    if(!active)return;
    for(W f=active;f;f&=f-1){
       int x=low(f),w=0;
       for(int j=0;j<length[h]&&w<first[h][x];j++){
          W P=bags[h][j];
          if(!(P&bit(x)))w=mx(w,tour(h,headprice[x],x,P,0));
       }
       actual[x]=mn(w,first[h][x]);
       int saved=first[h][x]-actual[x];
       if(h==6&&K==6)saved=mn(saved,first[6][x]-first[5][x]);
       deduct[h][x]=mx(deduct[h][x],saved);
       // Nonnegative prices, first[] is nondecreasing.
       bill[h][x]=mn(bill[h][x],mx(special[h][x],initial[h][x]-saved));
       if(bill[h][x]+peak[h][x]<=target||split62[h][x]==0)active^=bit(x);
    }
    if(!active||K!=6||!force)return;
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)offprice[x][y]=costcopy[h][x][y];
    split(h,active);
    for(W f=active;f;f&=f-1){
       int x=low(f),w=0;
       for(int y=0;y<n;y++)if(x!=y)w=mx(w,middle[x][y]+finalterm[x][y]);
       int saved=first[h][x]-actual[x];
       if(h==6)saved=mn(saved,first[6][x]-first[5][x]);
       int bound=mx(special[h][x],mx(ordinarybill[h][x]-saved,actual[x]+w));
       bill[h][x]=mn(bill[h][x],bound);
    }
}
}
extern "C" int exactbound(int target,int *o){
    int m=delta::witnesses();
    if(m)for(int h=hlo;h<=hhi;h++)delta::reduce(h,target,o[15]);
    for(int i=0;i<14;i++)o[i]=0;
    o[6]=m?delta::length[6]:-1;o[7]=m?delta::length[hhi]:-1;
    for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++){
       o[12]=mx(o[12],mx(special[h][x],bigbill[h][x]-deduct[h][x])+peak[h][x]);
       o[13]=mx(o[13],mx(special[h][x],shortbill[h][x]-deduct[h][x])+peak[h][x]);
    }
    return aggregate(peak,o)/2;
}



#include "triaudit59.hpp"
extern "C" int pricechi(){
    int v=0;
    for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++)v=mx(v,peak[h][x]);
    return v;
}
extern "C" int shapes(int N,int P,int cutoff,int *out){
    if(N<34||N>59||P<0||P>=N||cutoff<6||cutoff>7)__builtin_trap();
    using namespace triaudit;
    static W primitive[200000];
    int r=audit6(primitive,out);
    if(out[29]!=16)__builtin_trap();
    auto &palette=color422::cls;
    palette.size=palette.price=palette.count=0;
    int top=0;
    for(int i=0;i<r;i++)top=mx(top,(cat[i]?10:16)-miss[i]);
    out[30]=r;out[31]=top;
    for(int level=top;level>0;level--)for(int i=0;i<r;i++){
       W Y=primitive[i];
       if((cat[i]?10:16)-miss[i]!=level||pop(Y)<cutoff)continue;
       out[32]++;
       int last=high(Y);
       for(int d=1;d*last<N;d++){
          W V=0;
          for(W F=Y;F;F&=F-1)V|=::bit(low(F)*d);
          for(int j=mx(0,P-d*last);j<=P&&j+d*last<N;j++){
              palette.add(V<<j,level);
          }
       }
    }
    out[33]=palette.count;out[34]=palette.size;out[35]=palette.price;
    return palette.price;
}

// All six-members have a common point c when h>6. The private
// triples containing c are disjoint between different six-members.
extern "C" int rooted(int N,int P,int* out){
    if(N<34||N>59||P<0||P>=N)__builtin_trap();
    const int D=12,Max=24;
    int pay[64][Max+1]={};
    for(int i=0;i<triaudit::count;i++){
       W Y=triaudit::missing[i];
       if(pop(Y)!=6)continue;
       int w=(triaudit::cat[i]?10:16)-triaudit::miss[i];
       int m=high(Y);
       for(W f=Y;f;f&=f-1){
          int r=low(f),misses=0;
          for(W g=Y^bit(r);g;g&=g-1){
             int x=low(g);
             for(W t=g&(g-1);t;t&=t-1){
                int y=low(t);
                int b=mn(r,x),d=mx(y,r),c=x+y+r-b-d;
                if(triaudit::hull[b][c][d]&~Y)misses++;
             }
          }
          for(int d=1;d*m<N;d++){
              int lo=mx(0,P-d*m),hi=mn(P,N-1-d*m);
              for(int j=lo;j<=hi;j++){
                 int c=j+d*r;
                 for(int a=0;a<=Max&&a*misses<D*w;a++)pay[c][a]+=D*w-a*misses;
              }
          }
       }
    }
    int largest=0;
    for(int c=0;c<N;c++){
        int budget=(N-1)*(N-2)/2-c/2-(N-1-c)/2-mn(c,N-1-c);
        int best=100000000;
        for(int a=0;a<=Max;a++)best=mn(best,(pay[c][a]+a*budget)/D);
        largest=mx(largest,best);out[c]=best;
    }
    return largest;
}


// Evaluate the triple payment per first position before taking maxima.
// The first reserve is zero, the second covers indices 41,51,53, and
// the last covers every short index.
extern "C" int jointarea(int P,const int* D){
    int best=0;
    for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++){
        int C=peak[h][x];
        if(C<0)continue;
        int U=(C+bill[h][x])/2;
        int V=(6*C+P+D[h==6&&K==6?n:x])/16;
        if(K==7) {
           const int D6=(n-1)/5;
           // The nontrivial overlap term and the repeated five-set term.
           int large=mx(special[h][x],bigbill[h][x]-deduct[h][x]);
           int S=10*(h==6?n:n-9)+12*D6;
           if(a&&h>6)S=mn(S,10*label6::at[x]+32*h);
           if(a&&h==6)S=mn(S,mx(16*26,10*label6::residual(5)+12*D6+6*((n-1)/7)));
           int val=(6*C+P+D[x]+S)/16;
           // Singleton intersections, or one six-member outside a component.
           int other=degree::joint(h,x,C,6*C+P+D[x]);
           V=mx(other,mn((large+C)/2,val));
        }
        else {
           int A=mx(special[h][x],shortbill[h][x]-deduct[h][x]);
           int B=mx(special[h][x],bigbill[h][x]-deduct[h][x]);
           V=mx(V,mx(mn(V+6,(C+A)/2),mn(V+n+7,(C+B)/2)));
        }
        best=mx(best,mn(U,V));
    }
    return best;
}
namespace recycle {
static W records[450000];
static int repaint(int target) {
    auto &cls=color422::cls;
    int best=cls.size;
    for(int pass=0;pass<3&&best>target;pass++){
       int len=0;
       for(int j=cls.size-1;j>=0;j--)
          for(int i=cls.head[j];i>=0;i=cls.back[i])records[len++]=cls.vertex[i];
       if(len!=cls.count)__builtin_trap();
       cls.count=cls.size=cls.price=0;
       for(int i=0;i<len;i++)cls.add(records[i],1);
       best=mn(best,cls.size);
    }
    return best;
}
static int choose(int target,int h,int x){
    int best=0;
    for(int i=1;i<=3;i++)for(int j=1;j<=4;j++){
       color422::paint(i,j,x,h);
       int w=repaint(target);
       if(w>target && i!=1){
           int four=0;
           for(int a=0;a<3;a++){
               color422::paint(i,j,x,h,(a?a*2+i-3:0));
               four=mx(four,repaint(target));
               if(four>target)break;
           }
           if(four<=target)w=mn(w,four);
       }
       best=mx(best,w);
       if(best>target)return INF;
    }
    return best;
}
}
extern "C" int polish(int target,int *o){
    for(int h=hlo;h<=hhi;h++){
        if(h<=K){
            int last=0;
            for(int x=0;x<n;x++)if(bill[h][x]+peak[h][x]>target)last=mx(last,bill[h][x]);
            if(last){
                int v=recycle::choose(target-last,h,-1);
                for(int x=0;x<n;x++)peak[h][x]=mn(peak[h][x],v);
            }
        }
        else for(int x=0;x<n;x++)if(bill[h][x]+peak[h][x]>target){
           int v=recycle::choose(target-bill[h][x],h,x);
           peak[h][x]=mn(peak[h][x],v);
        }
    }
    for(int i=0;i<14;i++)o[i]=0;
    for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++){
       o[12]=mx(o[12],mx(special[h][x],bigbill[h][x]-deduct[h][x])+peak[h][x]);
       o[13]=mx(o[13],mx(special[h][x],shortbill[h][x]-deduct[h][x])+peak[h][x]);
    }
    return aggregate(peak,o)/2;
}

// Conditional triple deficits. Do not use the conditional palette to
// replace an unconditional result until a full pass has completed.
namespace localdef {
struct Record {W row; int weight; unsigned char through[6];};
static Record list[220000];
static int volume,oldboard,oldpivot;
static void prepare(){
    if(oldboard==n&&oldpivot==p)return;
    oldboard=n;oldpivot=p;
    volume=0;
    for(int l=5;l>0;l--)for(int i=0;i<triaudit::count;i++){
        W Y=triaudit::missing[i];
        int w=(triaudit::cat[i]?10:16)-triaudit::miss[i];
        if(w>5 || w<1 || pop(Y)>7)__builtin_trap();
        if(w!=l)continue;
        Record base={};
        base.weight=w;
        if(pop(Y)==6){
           int u=0;
           for(W f=Y;f;f&=f-1){
              int x=low(f),misses=0;
              for(W g=Y^bit(x);g;g&=g-1){
                 int y=low(g);
                 for(W h=g&(g-1);h;h&=h-1){
                    int z=low(h);
                    int a=mn(x,y),c=mx(x,z),b=x+y+z-a-c;
                    if(triaudit::hull[a][b][c]&~Y)misses++;
                 }
              }
              base.through[u++]=misses;
           }
        }
        int end=high(Y);
        for(int d=1;d*end<n;d++){
           W m=0;
           for(W f=Y;f;f&=f-1)m|=bit(low(f)*d);
           int lo=mx(0,p-d*end),hi=mn(p,n-1-d*end);
           for(int j=lo;j<=hi;j++){
              if(volume==220000)__builtin_trap();
              base.row=m<<j;
              list[volume++]=base;
           }
        }
    }
}
}
extern "C" void localize(int *D,int* out,int seven){
    if(K!=6||!a||!t)__builtin_trap();
    using namespace localdef;
    prepare();
    const int l=p-a+1,r=p+t-1;
    int available[64]={};
    for(int c=0;c<n;c++)
       available[c]=(n-1)*(n-2)/2-c/2-(n-1-c)/2-mn(c,n-1-c);
    for(int i=l;i<r;i++)for(int j=i+2;j<=r;j++){
       if(i<p&&p<j&&(i-l+1)*(r-j+1)<=z)continue;
       for(int h=i+1;h<j;h++)if(2*h!=i+j){
          available[i]--;available[h]--;available[j]--;
       }
    }
    int mult[64][6][11]={};
    auto &palette=color422::cls;
    palette.size=palette.price=palette.count=0;
    for(int i=0;i<volume;i++){
        auto &b=list[i];
        if(!color422::eligible(b.row,p,l,r,z,q,false))continue;
        if(hlo==6)palette.add(b.row,b.weight);
        if(pop(b.row)==6){
            int j=0;
            for(W f=b.row;f;f&=f-1)mult[low(f)][b.weight][b.through[j++]]++;
        }
    }
    out[n]=hlo==6?mn(D[n],palette.price):D[n];
    for(int c=0;c<n;c++){
       if(available[c]<0)__builtin_trap();
       int best=D[c];
       for(int i=0;i<=60;i++){
          int v=i*available[c];
          for(int w=1;w<=5;w++)for(int s=0;s<=10&&12*w>i*s;s++)
             v+=mult[c][w][s]*(12*w-i*s);
          best=mn(best,seven+v/12);
       }
       out[c]=best;
    }
}

// Additional conditional calculations at threshold seven.
namespace fleet {
static int S[64][64][3],rowmask[64];
static void costs(int u,int v,int b){
    if(u<2||v<2||u+v>10)__builtin_trap();
    for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
        Weight w(u,v,b,x,y);
        for(int i=0;i<3;i++)S[x][y][i]=S[y][x][i]=w.w[i];
    }
}
// One specified row list U of length u, v distinct partners.
static int fixed(W U,W excluded,int u,int v,int prior){
    if(pop(U)!=u)__builtin_trap();
    Top cols[3];
    for(W e=less(n)&~(U|excluded);e;e&=e-1){
        int y=low(e),w[3]={};
        for(W f=U;f;f&=f-1){
            int z=low(f);
            for(int i=0;i<3;i++)w[i]+=S[z][y][i];
        }
        for(int i=0;i<3;i++)cols[i].add(v,w[i],y);
    }
    return mn(cols[0].sum(v,prior)/(u*v),
             mn(cols[1].sum(v,prior)/3,
                (cols[2].sum(v,prior)+u*cover[v]+v*cover[u])/4));
}
// Equal tails of size u, disjoint from exclusions.

struct Six {
    int cnt=0,at[6],fee[6];
    void add(int y,int v){
        if(cnt==6&&fee[5]>=v)return;
        int i=cnt;
        if(i==6)i=5;else cnt++;
        while(i&&fee[i-1]<v){
             fee[i]=fee[i-1];at[i]=at[i-1];i--;
        }
        fee[i]=v;at[i]=y;
    }
    int get(W excluded,int u,int *last)const{
        int total=0;
        for(int i=0;i<cnt;i++){
            if(excluded&bit(at[i]))continue;
            *last=fee[i];total+=fee[i];if(!--u)return total;
        }
        *last=0;return total;
    }
};
struct Ranked {
    Six all,hit[3];
    int value(W excluded,int u,int prior)const{
        int last=0,unused=0;
        int full=all.get(excluded,u,&last),minhit=last;
        for(int j=0;j<3;j++)if(!(prior&(1<<j)))
            minhit=mn(minhit,hit[j].get(excluded,1,&unused));
        return full-last+minhit;
    }
};
static Ranked rank[64][3];
static void prepare(){
    for(int x=0;x<n;x++)for(int i=0;i<3;i++){
        auto &v=rank[x][i];v.all.cnt=0;
        for(int j=0;j<3;j++)v.hit[j].cnt=0;
        for(int y=0;y<n;y++)if(x!=y){
            int f=S[x][y][i];v.all.add(y,f);
            for(int j=0;j<3;j++)if(code[y]&(1<<j))v.hit[j].add(y,f);
        }
    }
}
// Return zero instead of a value which cannot improve the running maximum.
static int twin(W excluded,int u,int prior,int needed){
    W allow=less(n)&~excluded;
    int best=INF;
    for(int pass=0;pass<3;pass++){
        int i=(pass+2)%3;
        Top agg;
        for(W e=allow;e;e&=e-1){
            int x=low(e);
            agg.add(2*u,rank[x][i].value(excluded,u,prior),x);
        }
        int f=agg.sum(2*u,7);
        best=mn(best,i==0?f/(2*u*u):i==1?f/6:(f/2+2*u*cover[u])/4);
        if(best<=needed)return 0;
    }
    return best;
}
static int core(){
    // Simultaneously account for both sides of a fixed overlap P.
    int best=0;
    for(int r=2;r<=4;r++){
        int marks[64][64],value[64][64];
        costs(r,6,0);
        int d=6-r;
        for(int g=1;(r-1)*g<n;g++)for(int x=0;x+(r-1)*g<n;x++){
            W P=ray[g][r]<<x;
            int hit=0;for(W f=P;f;f&=f-1)hit|=code[low(f)];
            marks[g][x]=hit;
            value[g][x]=fixed(P,0,r,6,0);
        }
        costs(d,d,r);prepare();
        for(int g=1;(r-1)*g<n;g++)for(int x=0;x+(r-1)*g<n;x++){
            W P=ray[g][r]<<x;
            int reserve=2*(1+5*(7-r));
            int cut=mx(best-value[g][x],fiveclass[r])-reserve;
            int val=value[g][x]+mx(fiveclass[r],twin(P,d,marks[g][x],cut)+reserve);
            best=mx(best,val);
        }
    }
    return best;
}
}
#include "witness.hpp"
namespace fleet {
static void full(int h,W active,bool have,int target){
    selected=mx(h,K);
    for(int x=0;x<n;x++)for(int y=0;y<n;y++)offprice[x][y]=costcopy[h][x][y];
    int original=h==6?core():0;
    costs(4,5,1);
    int repeated[64]={},single[64]={};
    for(int g=1;4*g<n;g++)for(int s=0;s+4*g<n;s++){
        W P=ray[g][5]<<s;
        if(!(P&active))continue;
        W extra=0;
        for(W f=less(n)^P;f;f&=f-1){
            int i=low(f);
            if(color422::eligible(P|bit(i),p,p-a+1,p+t-1,z,q,true))extra|=bit(i);
        }
        if(pop(extra)<2)continue;
        int last=0;
        for(W f=extra;f;f&=f-1)for(W g=f&(f-1);g;g&=g-1)
            last=mx(last,offprice[low(f)][low(g)].fee(5));
        for(W f=P&active;f;f&=f-1){
            int x=low(f);
            repeated[x]=mx(repeated[x],fixed(P^bit(x),bit(x),4,5,code[x])+last);
        }
    }
    if(have){
        costs(5,5,1);
        witness::lists(h,active,target-24,single);
    }
    for(W f=active;f;f&=f-1){
        int x=low(f);
        if(!have)single[x]=sidecopy[h][x];
        special[h][x]=mn(special[h][x],original);
        bigbill[h][x]=mn(bigbill[h][x],
                 first[h][x]+repeated[x]+2*label6::five(h,x));
        degree::last[h][x]=mn(degree::last[h][x],single[x]);
        int cap=mx(bigbill[h][x],first[h][x]+degree::cost(h,x));
        bill[h][x]=mn(bill[h][x],mx(special[h][x],cap-deduct[h][x]));
    }
}
}
extern "C" int narrow(int target,int *o){
    bool allow=o[15];
    bool have=allow&&delta::witnesses();
    if(K!=7||!a||!t)__builtin_trap();
    for(int h=hlo;h<=hhi;h++) {
        W active=0;
        for(int x=0;x<n;x++)if(bill[h][x]+peak[h][x]>target)active|=bit(x);
        if(active)fleet::full(h,active,have,target);
    }
    for(int i=0;i<14;i++)o[i]=0;
    o[6]=have?delta::length[6]:-1;o[7]=have?delta::length[hhi]:-1;
    for(int h=hlo;h<=hhi;h++)for(int x=0;x<n;x++){
       o[12]=mx(o[12],mx(special[h][x],bigbill[h][x]-deduct[h][x])+peak[h][x]);
       o[13]=mx(o[13],special[h][x]+peak[h][x]);
    }
    return aggregate(peak,o)/2;
}
