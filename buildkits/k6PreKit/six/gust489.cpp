// Additional six-witness accounting for exact or lower-bound geometries.
namespace memo {
struct Key{int n,p,a,t,z,e,q;};
static Key last;
static void stamp(int n,int p,int a,int t,int z,int e,int q){last={n,p,a,t,z,e,q};}
static bool matches(int n,int p,int a,int t,int z,int e,int q){
 return last.n==n&&last.p==p&&last.a==a&&last.t==t&&last.z==z&&last.e==e&&last.q==q;
}
}
#include "lever489_copy.inc"
namespace gust{
static constexpr int Inf=1000000,Limit=160000;
static W rows[Limit];
static int n,cnt;
static Price (*m)[64];
// A sum of three edge fees, with division and cover cost deferred.
struct Triple{
 int u,v,w;
 inline void add(Triple b){u+=b.u;v+=b.v;w+=b.w;}
 inline void sub(Triple b){u-=b.u;v-=b.v;w-=b.w;}
};
static Triple charges[7][7][7][64][64];
static void fill(int a,int b,int e){
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
   int U=0;
   for(int i=0;i<a;i++)for(int j=0;j<b;j++)U+=m[x][y].fee(e+i+j);
   int h=m[x][y].fee(e),g=mn(h,n-e-a-b-2+local487::fee[x][y]);
   charges[a][b][e][x][y]=charges[a][b][e][y][x]={U,h+2*g,a==1?g:h+3*g};
 }
}
static inline int bound(Triple t,int a,int b){
 int r=mn(t.u/(a*b),t.v/3);
 if(n<=49){
    auto &c=local487::cover;
    r=mn(r,a==1?t.w+c[b]:(t.w+a*c[b]+b*c[a])/4);
 }
 return r;
}
static int root[64][4],step2[64][64];
static void roots(){
 for(int x=0;x<n;x++){
    root[x][0]=0;
    for(int i=1;i<4;i++)root[x][i]=local487::sr[i][5];
    for(int y=0;y<n;y++)step2[x][y]=0;
 }
 for(int e=0;e<4;e++)fill(1,6,e);
 fill(1,5,1);
 for(int x=0;x<n;x++){
   auto &D=charges[1];
   for(int u=0;u<cnt;u++)if(!(rows[u]&bit(x))){
      int ys[6],k=0;
      Triple s[5]={};
      for(W z=rows[u];z;z&=z-1){
         int y=low(z);ys[k++]=y;
         for(int j=0;j<4;j++)s[j].add(D[6][j][x][y]);
         s[4].add(D[5][1][x][y]);
      }
      for(int j=0;j<4;j++)root[x][j]=mx(root[x][j],bound(s[j],1,6));
      for(int j=0;j<6;j++){
         int y=ys[j];
         Triple t=s[4];t.sub(D[5][1][x][y]);
         step2[x][y]=mx(step2[x][y],bound(t,1,5));
      }
   }
   for(int j=0;j<4;j++)root[x][j]=mn(root[x][j],local487::sr[j][6]);
   for(int y=0;y<n;y++)if(x!=y)step2[x][y]=mn(step2[x][y],local487::second[y][x]);
 }
}
struct Rank3{
 local487::Ranked u,v,w;
 inline void push(int b,int y,Triple t){
   u.take(b,y,t.u);v.take(b,y,t.v);w.take(b,y,t.w);
 }
 inline Triple sum(int b,int prior){
   return {u.sum(b,prior),v.sum(b,prior),w.sum(b,prior)};
 }
};
static int code(W z){
 int v=0;
 for(;z;z&=z-1)v|=local487::code[low(z)];
 return v;
}
static int sides(W X,W omit,int a,int b,int e,W prior){
 auto &D=charges[a][b][e];
 Rank3 q;
 for(W z=less(n)&~omit;z;z&=z-1){
    int y=low(z);Triple f={};
    for(W x=X;x;x&=x-1)f.add(D[low(x)][y]);
    q.push(b,y,f);
 }
 return bound(q.sum(b,code(prior)),a,b);
}
static int start[5][64][64];
static int paid(W I,int b){
 if(b==2){
    int x=low(I),y=high(I);
    return mx(root[x][0]+step2[y][x],root[y][0]+step2[x][y]);
 }
 int best=0;
 for(W C=(I-1)&I;C;C=(C-1)&I){
    if(!ap(C))continue;
    int c=pop(C),r=0;
    for(W t=C;t;t&=t-1)for(int i=0;i<c;i++)r+=root[low(t)][i];
    r/=c;
    int price=sides(I^C,I,b-c,6-c,c,C);
    int other=0;
    for(int k=c;k<b;k++)other+=local487::sr[k][6-c];
    best=mx(best,r+mn(other,price));
 }
 return best;
}
static void easy(){
 for(int x=0;x<n;x++){
   root[x][0]=mn(local487::single[x],local487::sr[0][6]);
   for(int j=1;j<4;j++){
     int s=local487::sr[j][5];
     root[x][j]=mn(mx(s,local487::star(x,j,6)),local487::sr[j][6]);
   }
   for(int y=0;y<n;y++)if(x!=y)step2[x][y]=local487::second[y][x];
 }
}
// Score each eligible first endpoint separately, discarding all
// interactions except the requirement that the opposite side hits
// the central interval and both closed sides not already hit by I.
static Triple broad[7][7][7][8][64];
static void sideprep(int a,int b,int e){
 fill(a,b,e);
 for(int i=0;i<n;i++){
   Rank3 q;
   for(int y=0;y<n;y++)if(i!=y)q.push(b,y,charges[a][b][e][i][y]);
   for(int h=0;h<8;h++)broad[a][b][e][h][i]=q.sum(b,h);
 }
}
static int tail(W Y,W I,int a,int b,int e,int lower){
 if(a<=0||b<=0)__builtin_trap();
 auto &D=broad[a][b][e][code(I)];
 Triple v={};
 for(W z=Y^I;z;z&=z-1)v.add(D[low(z)]);
 int cap=bound(v,a,b);
 if(cap<=lower)return cap;
 return mn(cap,sides(Y^I,Y,a,b,e,I));
}
// Compute the cheapest valid order of I. For the alternate short count,
// the first root must contain every short row.
static int sub4[5][64][64],with5[5][64][64],plain[5][64][64],sub5[5][64][64],plain5[5][64][64];
static void prices(W I,int b,int x,int d){
 int minRest=Inf,least=Inf,le5=Inf,second=-1,worst=-1;
 for(W z=I;z;z&=z-1){
   int t=low(z),rest=0;
   if(b>=2){
      for(W w=I^bit(t);w;w&=w-1)for(int k=1;k<b;k++)rest+=root[low(w)][k];
      rest/=b-1;
   }
   minRest=mn(minRest,rest);least=mn(least,root[t][0]+rest);
   int first5=mn(local487::single[t],mx(root[t][0],local487::sr[0][5]));
   le5=mn(le5,first5+rest);
   if(rest>=worst)second=worst,worst=rest;
   else if(rest>second)second=rest;
 }
 plain[b][x][d]=least;plain5[b][x][d]=le5;
 // At least two universal positions are among the common positions of two short rows.
 int C5=6*(n-3)-15+(n<=36?2:n<=48?3:4);
 sub4[b][x][d]=mn(le5+2*(n+3),6*(n-2)-15+5+n+19+second);
 with5[b][x][d]=mn(least+2*(n-3),C5+n+(n<=49?0:3)+minRest);
 sub5[b][x][d]=mn(le5+2*(n-2),C5+n+(n<=49?8:11)+second);
}
static W shortrows[Limit];
static void prep(int deep){
 if(deep)roots();else easy();
 for(int b=1;b<=4;b++){
    if(b>=2){
       for(int c=1;c<b;c++)fill(b-c,6-c,c);
       sideprep(6-b,6-b,b);
       sideprep(5-b,5-b,b);
    }
    if(b<=3){
       sideprep(4-b,6-b,b);
       if(b>=2){
          sideprep(4-b,4-b,b);sideprep(4-b,5-b,b);
       }
    }
    sideprep(5-b,6-b,b);
    for(int x=0;x<n;x++)for(int d=1;x+d*(b-1)<n;d++){
        W I=ray[d][b]<<x;
        prices(I,b,x,d);
        if(b>=2)start[b][x][d]=paid(I,b);
        if(b==1)break;
    }
 }
}
static void six(int*out,bool strong){
 for(int u=0;u<cnt;u++){
    W Y=rows[u];
    for(W xx=Y;xx;xx&=xx-1){
       int x=low(xx);
       for(W yy=xx&(xx-1);yy;yy&=yy-1){
          int y=low(yy),d=y-x;
          W I=bit(x)|bit(y);
          for(int b=2;b<=4;b++){
              if(b>2||!strong){
                 int c=start[b][x][d];
                 int v=tail(Y,I,6-b,6-b,b,out[b+2]-c);
                 out[b+2]=mx(out[b+2],c+v);
              }
              int j=x+b*d;
              if(j>=n||!(Y&bit(j)))break;
              I|=bit(j);
          }
       }
    }
 }
}
static void five(int ns,int*out){
 for(int u=0;u<ns;u++){
    W Y=shortrows[u];
    // Each x in Y is missed by a six-witness. Picking x in the
    // highest-scoring putative intersection leaves at most the runner up.
    int best[2]={out[0],out[0]};
    for(W xx=Y;xx;xx&=xx-1){
       int x=low(xx);
       int single=plain[1][x][1]+2;
       choose(best,2,single+tail(Y,bit(x),4,5,1,best[1]-single));
       for(W yy=xx&(xx-1);yy;yy&=yy-1){
          int y=low(yy),d=y-x;
          W I=bit(x)|bit(y);
          for(int b=2;b<=4;b++){
              int p=plain[b][x][d]+2;
              choose(best,2,p+tail(Y,I,5-b,6-b,b,best[1]-p));
              if(b<4){
                 int w=sub5[b][x][d];
                 out[1]=mx(out[1],w+tail(Y,I,5-b,5-b,b,out[1]-w));
              }else{
                 int q=plain5[b][x][d]+12,c=start[b][x][d]+2*(n-4);
                 int v=tail(Y,I,1,1,4,mn(out[2]-q,out[3]-c));
                 out[2]=mx(out[2],q+v);
                 out[3]=mx(out[3],c+v);
              }
              int j=x+b*d;
              if(j>=n||!(Y&bit(j)))break;
              I|=bit(j);
          }
       }
    }
    out[0]=best[1];
 }
}
static W smallrows[Limit];
static void four(int n4,int*out){
 for(int u=0;u<n4;u++){
    W Y=smallrows[u];
    bool regular=ap(Y);
    int a[2]={out[7],out[7]},b[2]={out[9],out[9]};
    for(W xx=Y;xx;xx&=xx-1){
       int x=low(xx);
       int p=plain[1][x][1]+2,r=with5[1][x][1];
       int v=tail(Y,bit(x),3,5,1,mn(a[1]-p,b[1]-r));
       choose(a,2,p+v);
       if(regular)choose(b,2,r+v);
       for(W yy=xx&(xx-1);yy;yy&=yy-1){
          int y=low(yy),d=y-x;
          W I=bit(x)|bit(y);
          for(int j=2;j<=3;j++){
              int P=plain[j][x][d]+2,R=with5[j][x][d];
              int g=tail(Y,I,4-j,6-j,j,mn(a[1]-P,b[1]-R));
              choose(a,2,P+g);
              if(regular)choose(b,2,R+g);
              int w=sub4[j][x][d];
              for(int h=4;h<=5;h++)out[8]=mx(out[8],w+tail(Y,I,4-j,h-j,j,out[8]-w));
              int k=x+j*d;
              if(k>=n||!(Y&bit(k)))break;
              I|=bit(k);
          }
       }
    }
    out[7]=a[1];out[9]=b[1];
 }
}
struct Edge2 { W A; int next,upper; };
static Edge2 slots[Limit*15];static int head2[64][64];
static int exact62(int lower){
 int cur=0,value=lower;
 for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)head2[x][y]=-1;
 auto &D=charges[4][4][2];
 for(int u=0;u<cnt;u++){
   W Y=rows[u];
   for(W xx=Y;xx;xx&=xx-1){
     int x=low(xx);
     for(W yy=xx&(xx-1);yy;yy&=yy-1){
       int y=low(yy);W I=bit(x)|bit(y),A=Y^I;
       int c=start[2][x][y-x];
       auto &cheap=broad[4][4][2][code(I)];
       Triple v={};for(W w=A;w;w&=w-1)v.add(cheap[low(w)]);
       if(c+bound(v,4,4)<=value)continue;
       Rank3 r;Triple scores[64];
       for(W w=less(n)&~Y;w;w&=w-1){
          int j=low(w);Triple f={};
          for(W t=A;t;t&=t-1)f.add(D[low(t)][j]);
          scores[j]=f;r.push(4,j,f);
       }
       int top=c+bound(r.sum(4,code(I)),4,4);
       if(top<=value)continue;
       int &next=head2[x][y];
       for(int k=next;k>=0;k=slots[k].next){
          Edge2 slot=slots[k];
          if(slot.upper<=value||(slot.A&A))continue;
          Triple t={};for(W w=slot.A;w;w&=w-1)t.add(scores[low(w)]);
          value=mx(value,c+bound(t,4,4));
          if(value>=top)break;
       }
       if(top>value){
         slots[cur]={A,next,top};
         next=cur++;
       }
     }
   }
 }
 return value;
}
struct Arm{
 W mask[2][7][1500];int len[2][7];
 void add(W t,int p){
    int i=(t&bit(p))!=0,j=pop(t);
    if(len[i][j]>=1500)__builtin_trap();
    mask[i][j][len[i][j]++]=t;
 }
 void make(int l,int r,int p){
    for(int k=0;k<2;k++)for(int h=0;h<=6;h++)len[k][h]=0;
    add(0,p);
    for(int x=l;x<=r;x++){
       add(bit(x),p);
       for(int d=1;x+d<=r;d++){
          W U=bit(x);
          for(int j=1;j<=5&&x+j*d<=r;j++)add(U|=bit(x+j*d),p);
       }
    }
 }
};
static Arm left,right;
static int count[7];static W *list[7];
static int piv;
static inline bool done(int w){for(int i=mx(w,4);i<=6;i++)if(count[i]<=Limit)return false;return true;}
static void outer(W y,W rest,int w){
 if(w>=4&&count[w]<=Limit&&y&&low(y)<=piv&&piv<=high(y)){
    if(count[w]<Limit)list[w][count[w]]=y;
    count[w]++;
 }
 if(w==6||done(w+1))return;
 for(;rest;rest&=rest-1){
   outer(y|bit(low(rest)),rest&(rest-1),w+1);
   if(done(w+1))break;
 }
}
static void enumerate(int p,int L,int R,int z,int q){
 list[4]=smallrows;list[5]=shortrows;list[6]=rows;
 count[4]=count[5]=count[6]=0;piv=p;
 left.make(L,p,p);right.make(p,R,p);
 W U=less(n)^(less(R+1)^less(L));
 for(int k=0;k<=1;k++)for(int i=k;i<=6;i++)for(int j=k;j<=6+k-i;j++){
    int w=i+j-k;
    if(w+pop(U)<4||done(w))continue;
    for(int u=0;u<left.len[k][i];u++)for(int v=0;v<right.len[k][j];v++){
       W V=left.mask[k][i][u]|right.mask[k][j][v];
       if(!(V|U)||!color422::eligible(V|U,p,L,R,z,q,1))continue;
       outer(V,U,w);
       if(done(w))goto next;
    }
    next:;
 }
}
static int run(int N,int p,int a,int t,int z,int e,int q,int deep,int*out){
 if(N<35||N>53||p<0||p>=N||a<=0||a>p+1||t<=0||t>N-p||z<0||e<0||q<0)__builtin_trap();
 n=N;
 const int L=p+1-a,R=p+t-1;
 init(n);color422::setup(p,L,R,z,e,6);
 enumerate(p,L,R,z,q);
 int n4=count[4],ns=count[5];cnt=count[6];
 if(!memo::matches(n,p,a,t,z,e,q)){
   int tax[64]={};tax[6]=3;tax[10]=1;tax[12]=5;tax[18]=tax[30]=1;
   static Price data[64][64];
   matrix(data,n,p,L,R,z,e,6,tax);
   local487::start(data,n,p,a,t,z,e,q,tax);
   memo::stamp(n,p,a,t,z,e,q);
 }
 m=local487::matrix;
 prep(deep&&cnt<=Limit);
 if(ns<=Limit)five(ns,out);else for(int i=0;i<4;i++)out[i]=Inf;
 if(n4<=Limit)four(n4,out);else for(int i=7;i<10;i++)out[i]=Inf;
 if(cnt<=Limit){
   six(out,deep>=2);
   if(deep>=2)out[4]=exact62(out[4]);
 }else for(int i=4;i<7;i++)out[i]=Inf;
 out[10]=n4;out[11]=ns;out[12]=cnt;
 return 1;
}
}
extern "C" int gust6(int n,int p,int a,int t,int z,int e,int q,int deep,int*out){
 return gust::run(n,p,a,t,z,e,q,deep,out);
}
