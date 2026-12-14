// k=h=4. Average compulsory interval costs and enumerate possible 4-witnesses.
namespace {
using M=unsigned long long;
inline M bit(int x){return 1ULL<<x;}
inline int mn(int a,int b){return a<b?a:b;}
inline int mx(int a,int b){return a>b?a:b;}
inline int pop(M a){return __builtin_popcountll(a);}
inline int low(M a){return __builtin_ctzll(a);}
inline int high(M a){return 63-__builtin_clzll(a);}
int omega(int x){int r=0;for(int d=2;d<=x;d++)if(!(x%d)){r++;do x/=d;while(!(x%d));}return r;}
struct AP{M m;int step;};
struct Witness{M m;int loss;};
struct Edge{int j,k,l,ind;};
const int NW=430000;
struct Filter{
 int n,A,T,z,e,L,P,R,o,B,target,reg,Q,goal;
 int fee[64][64],length[64][64];
 int cap[64][64],u[64][64];bool open[64][64];
 int raw[64],star[64],partial[64][64],whole[64][64];
 int alt[64][64],top[64][64]; 
 int maxcost;int allowance[64];M groups[64];AP ap[10000];int t;
 int share[64][64];Witness w[NW];int m;
 Edge list[2016];
 int ord(int x,int y){return x<0||y>=n?0:cap[x][y];}
 int moment(int w,int g){
   int b=0;
   for(int h=1;h<g;h++)if(!(g%h))b+=omega(g/h);
   return (b?b-1:0)*mn(2,n-w);
 }

 int common[60][60],gcd[60][60],tau[60],om[60],multi[60];
 int gcdcalc(int x,int y){while(y){int u=x%y;x=y;y=u;}return x;}
 void init(){
   for(int x=1;x<n;x++){
      for(int y=0;y<n;y++)gcd[x][y]=gcdcalc(x,y);
      tau[x]=multi[x]=0;om[x]=omega(x);
      for(int y=1;y<=x;y++)if(!(x%y)){tau[x]++;multi[x]+=(om[y]>1);}
   }
 }
 int feeall(int x,int y){
    int g=y-x,v=multi[g];
    for(int d=2;d<=g;d++)if(!(g%d))v+=om[d]*((x>=d)+(n-y>d));
    return v;
 }
 int bridge(int x,int y,int a,int b,int i,int j){
   // Central interval [i,j], ordinary guaranteed to cover [a,b].
   if(i<=x&&x<=j||i<=y&&y<=j||i<a||j>b)return n;
   int g=y-x,k=0;
   M used=0;
   for(int v=i;v<=j;v++){
       int d=gcd[g][x<v?v-x:x-v];
       if(!((v-d>=a&&x<v)||(v+d<=b&&y>v)))return n;
       if(used&bit(d))continue;
       used|=bit(d);
       k+=tau[d]-1;
   }
   return n-(b-a+1)+(j-i+1)+k+feeall(x,y);
 }
 void apply(int i,int j,int a,int b){
    if(i<a||j>b)return;
    for(int x=0;x<n;x++)if(x<i||x>j)for(int y=x+1;y<n;y++)if(y<i||y>j){
        int v=cap[x][y];
        if(v<=n-(b-a+1)+(j-i+1))continue;
        if(y<i)v=mn(v,mx(j-i+1,n-2-(i-y)/(y-x)));
        if(x>j)v=mn(v,mx(j-i+1,n-2-(x-j)/(y-x)));
        v=mn(v,bridge(x,y,a,b,i,j));
        cap[x][y]=cap[y][x]=v;
    }
 }
 void setup(){
    init();
    int va=0,vb=n,vw=0;
    for(int x=0;x<A;x++){
       int y=z/(x+1);
       if(y<T&&n-o-x-y>vw){va=L+x;vb=R-y;vw=n-o-x-y;}
    }
    if(!vw)return;
    int li=0,lj=0,m=n;
    for(int i=1;i<=A;i++){
       int j=e/i+1;
       if(j>T||(A-i+1)*(T-j+1)<=z)j=(z+e)/i+1;
       if(j<=T&&i+j-1<m&&P-i+1>=va&&P+j-1<=vb){li=i;lj=j;m=i+j-1;}
    }
    if(m==n)return;
    apply(P-li+1,P+lj-1,va,vb);
 }
 void grid(){
   for(int x=0;x<n;x++)for(int y=x+1;y<n;y++){
     int w=0;
     if(x>=L&&y<=R){
       int a=mn(P,x)-L+1,b=R-mx(P,y)+1;
       if(y<=P)w=n-o-mn(T-1,z/a);
       else if(x>=P)w=n-o-mn(A-1,z/b);
       else if(a*b>z){
         w=n;
         for(int i=0;i<a&&i*b<=z;i++){
           int j=mn(b-1,(z-i*b)/(a-i));
           w=mn(w,n-o-i-j);
         }
       }
     }
     int g=y-x;
     length[x][y]=length[y][x]=w;
     int k=mn(n-2,n-w+moment(w,g));
     cap[x][y]=cap[y][x]=k;
   }
 }
 int art(M a){
    if(pop(a)<=2)return true;
    int x=low(a);a^=bit(x);
    int d=low(a)-x;
    while(a){
     int y=low(a);if(y-x!=d)return false;
     x=y;a^=bit(y);
    }
    return true;
 }

 struct Residue {
   M cover[60][4];
   int nwin,words;
 };
 struct Step {
   Residue residue[20];
   int allowance;
 } step[20];
 int S(int x,M a,int k=0){
    int pr[4]={};int t=0;
    while(a){
       int y=low(a);a^=bit(y);
       int v=cap[x][y],i=t++;
       while(i&&pr[i-1]>v){pr[i]=pr[i-1];i--;}
       pr[i]=v;
    }
    int total=0;
    for(int i=0;i<t;i++)total+=mn(pr[i],n-2-k-i);
    return total;
 }
 int pair(int i,int j,M a,int k){
    int r=S(i,a,k)+S(j,a,k+1);
    r=mn(r,S(j,a,k)+S(i,a,k+1));
    int f=low(a),s=high(a);
    return mn(r,mn(S(f,bit(i)|bit(j),k)+S(s,bit(i)|bit(j),k+1),S(s,bit(i)|bit(j),k)+S(f,bit(i)|bit(j),k+1)));
 }
 void regular(){
    reg=0;
    for(int d=2;3*d<n;d++){
      int best=0;
      for(int j=0;j<d;j++){
        auto &r=step[d].residue[j];
        for(int x=0;x<n;x++)for(int w=0;w<4;w++)r.cover[x][w]=0;
        int c=0;
        for(int x=j;x<=P;x+=d)for(int y=x+3*d;y<n;y+=d)if(y>=P){
            for(int u=x;u<=y;u+=d)r.cover[u][c/64]|=bit(c%64);
            c++;
        }
        r.words=(c+63)/64;r.nwin=c;
        best=mx(best,c);
      }
      step[d].allowance=best;reg+=best;
    }
    B=n*(n-1)/2+(n+3)/4;
 }
 static inline M ok(const Residue&r,M g,int k){
   M hit=0;
   while(g){int x=low(g);g&=g-1;hit|=r.cover[x][k];}
   return hit;
 }
 template<int q> int loss(M a,M b=0,M c=0,int bound=100000){
    int v=0;
    for(int d=2;3*d<n;d++){
       int best=0;
       for(M tmp=a;tmp;tmp&=tmp-1){
          int j=low(tmp)%d;
          auto &r=step[d].residue[j];
          if(r.nwin<=best)continue;
          int hits=0;
          for(int k=0;k<r.words;k++){
             M p=ok(r,a,k);
             if(q>=2)p&=ok(r,b,k);
             if(q>=3)p&=ok(r,c,k);
             hits+=pop(p);
          }
          best=mx(best,hits);
       }
       v+=step[d].allowance-best;
       if(v>=bound)return v;
    }
    return v;
 }
 int left(M u){
   M t=u&((bit(P)<<1)-1);return t?mn(A,P-high(t)):A;
 }
 int right(M u){
   M t=u&~(bit(P)-1);return t?mn(T,low(t)-P):T;
 }
 int vac(int i,int j){
   int empty=i*j;
   if(empty>z+e)return 0;
   if(empty<=e)return 1;
   if(length[P-i+1][P+j-1])return 0;
   int missing=mx(0,i*j-e);
   // If D missing even inside i by j, cost at least added tails by Ferrers.
   if((A-i+1)*(T-j+1)>z)return 0;
   int req=n*n;
   for(int h=1;h<=i;h++){
      int d=(missing+h-1)/h;
      if(d<=j)req=mn(req,(A-i)*(T-j)+(A-i)*d+(T-j)*h+missing);
   }
   if(z<req)return 0;
   return 1;
 }
 int chart(int a,int b,int c,int d){
   return vac(mn(A,P-(c<=P?c:b<=P?b:a)),mn(T,(a>=P?a:b>=P?b:c>=P?c:d)-P));
 }
 void generate(){
   m=0;
   for(int a=0;a<=P;a++)for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
     if(length[a][c]&&a+c!=2*b)continue;
     for(int d=mx(P,c+1);d<n;d++){
       if(length[b][d]&&b+d!=2*c)continue;
       if(!chart(a,b,c,d))continue;
       M u=bit(a)|bit(b)|bit(c)|bit(d);
       int v=loss<1>(u,0,0,maxcost-goal);
       if(maxcost<=goal+v)continue;
       w[m++]={u,v};
     }
   }
 }
 struct Price{short first,next;};
 Price tbl[60][NW];
 int hlist[60][60]; int indlist[60][60][1600];
 int opt[60],part[60][60],part0[60][60];
 int base[60][60],bestp[60][60],pre[60][60],post[60][60];
 void assess(){
    for(int a=0;a<n;a++){
        int v=0,best=0;
        for(int b=0;b<n;b++)part[a][b]=part0[a][b]=hlist[a][b]=0;
        for(int i=0;i<m;i++){
           M r=w[i].m;
           if(r&bit(a)){
              for(M u=r&~(bit(a)-1);u;u&=u-1){
                int b=low(u);
                if(b>a)indlist[a][b][hlist[a][b]++]=i;
              }
              continue;
           }
           int y=S(a,r),l=w[i].loss;
           int q=S(a,r,1);
           tbl[a][i]={(short)y,(short)q};
           best=mx(best,y);v=mx(v,y-l);
           for(;r;r&=r-1){
             int b=low(r);int t=S(a,w[i].m^bit(b),1);
             part[a][b]=mx(part[a][b],t-l);
             part0[a][b]=mx(part0[a][b],t);
           }
        }
        star[a]=best;opt[a]=v;
    }
 }
 void through(int a,int b,M p,int threshold,int &ab,int &ab0){
      ab=0;ab0=0;
      for(int x=0;x<n;x++)for(int y=x+1;y<n;y++)base[x][y]=base[y][x]=bestp[x][y]=bestp[y][x]=0;
      for(int i=0;i<m;i++){
         M v=w[i].m;
         if(v&p)continue;
         auto A=tbl[a][i],B=tbl[b][i];
         int z=mn(A.first+B.next,A.next+B.first);
         ab0=mx(ab0,z);int q=z-w[i].loss;
         ab=mx(ab,q);
         if(q<=threshold)continue;
         for(M r=v;r;){
            int x=low(r);r^=bit(x);
            for(M s=r;s;s&=s-1){
               int y=low(s);
               if(q>base[x][y])base[x][y]=base[y][x]=q;
               if(z>bestp[x][y])bestp[x][y]=bestp[y][x]=z;
            }
         }
      }
 }

 int calls=0;
 int exact(int a,int b,M p,M D,M E,int h,int threshold){
     for(M rd=D;rd;rd&=rd-1)for(M re=E;re;re&=re-1){
        int x=low(rd),y=low(re);
        if(x>y){int t=x;x=y;y=t;}
        if(base[x][y]<=threshold||bestp[x][y]<=threshold+h)continue;
        int *li=indlist[x][y];
        for(int k=0;k<hlist[x][y];k++){
           int i=li[k];
           M g=w[i].m;
           if(g&p)continue;
           auto A=tbl[a][i],B=tbl[b][i];
           int z=mn(A.first+B.next,A.next+B.first);
           if(z<=threshold+mx(h,w[i].loss))continue;
           int j=loss<3>(p|D,p|E,g,z-threshold);
           if(++calls>3500000)return 100000;
           if(z>threshold+j)return z-j;
        }
     }
     return 0;
 }
 int exactpartial(int a,int b,M D,M E,int h,int threshold){
   int seg=mx(star[b]+part[a][b],opt[b]+part0[a][b]);
   if(mn(star[b]+part[a][b],opt[b]+part0[a][b])<=threshold)return 0;
   if(star[b]+part0[a][b]<=threshold+h)return 0;
   M p=bit(a)|bit(b);
   for(int i=0;i<m;i++){
      M g=w[i].m;
      if((g&p)!=bit(b))continue;
      M r=g^bit(b);
      if(pop(r&D)==2&&!art(bit(b)|D))continue;
      if(pop(r&E)==2&&!art(bit(b)|E))continue;
      int v=S(a,r,1);
      if(star[b]+v<=threshold+mx(h,w[i].loss)||opt[b]+v<=threshold)continue;
      int j=loss<3>(p|D,p|E,g,star[b]+v-threshold);
      if(++calls>3500000)return 100000;
      if(star[b]+v>threshold+j)return star[b]+v-j;
   }
   return 0;
 }

 int scarce(int a,int b,M p,int budget){
    // Two common roots, actual pair or >1 actual triple.
    if(goal<7*n-22){
       int price=cap[a][b]+part0[a][b]+part0[b][a]+4;
       if(price>goal&&a<=P&&b>=P&&vac(mn(A,P-a),mn(T,b-P))&&price>goal+loss<1>(p))return -1;
    }
    int v=mx(mn(star[b]+part[a][b],opt[b]+part0[a][b]),mn(star[a]+part[b][a],opt[a]+part0[b][a]));
    int v0=mx(star[b]+part0[a][b],star[a]+part0[b][a]);
    int v1=0,v2=0;
    if(star[a]+star[b]+n-4+3<=goal)return 1;
    through(a,b,p,goal-(n-4)-3,v1,v2);
    int score=mx(v,v1);
    if(score+n-4+3<=goal)return 1;
    int t[60],h=0;
    for(int x=0;x<n;x++)if(x!=a&&x!=b&&mn(x,a)<=P&&mx(x,b)>=P){
       M q=p|bit(x);
       if(!vac(left(q),right(q)))continue;
       for(int j=0;j<h;j++){
          int y=t[j];
          int off=mn(n-4,cap[x][y])+3;
          int val=mx(v,base[x][y]);
          if(val+off<=goal)continue;
          int l=loss<2>(q,p|bit(y));
          if(mx(v0,bestp[x][y])+off<=goal+l)continue;
          return -2;
       }
       t[h++]=x;
    }
    return 1;
 }
 // Case of a unique triple meeting a four-witness in two positions.
 int twotriple(int a,int b,M p,int h){
    int threshold=goal-1-2*n+9;
    int v=mx(mn(star[b]+part[a][b],opt[b]+part0[a][b]),mn(star[a]+part[b][a],opt[a]+part0[b][a]));
    int v0=mx(star[b]+part0[a][b],star[a]+part0[b][a]);
    int v1=0,v2=0;
    if(star[a]+star[b]<=threshold)return 1;
    through(a,b,p,threshold,v1,v2);
    if(mx(v,v1)<=threshold)return 1;
    for(int j=0;j<h;j++){
       M t=w[indlist[a][b][j]].m,g=t^p;
       int y=low(g),z=high(g);
       for(int x=0;x<n;x++)if(!(t&bit(x))&&mn(x,a)<=P&&mx(x,b)>=P){
          int off=S(x,g,2)+1;
          int val=mx(v,mx(base[x][y],base[x][z]));
          if(val+off<=goal)continue;
          M q=p|bit(x);
          if(!vac(left(q),right(q)))continue;
          int l=loss<2>(q,t);
          if(mx(v0,mx(bestp[x][y],bestp[x][z]))+off<=goal+l)continue;
          return -3;
       }
    }
    return 1;
 }
 int onetriple(){
    if(goal>=10*n-40)return 1;
    for(int i=0;i<m;i++){
       M g=w[i].m;int l=w[i].loss;
       if(goal+l>=10*n-40)continue;
       for(M r=g;r;r&=r-1){
          int a=low(r);M E=g^bit(a);
          int u=mn(star[a]-l,opt[a])+1;
          if(u+6*n-27<=goal)continue;
          int k=0,labels[60],values[60],next[60];
          for(int y=0;y<n;y++)if(!(g&bit(y))){
             int val=S(y,E,1);
             if(u+val+3*n-15<=goal)continue;
             int rest=S(y,E,2);
             for(int t=0;t<k;t++){
                 int x=labels[t];
                 if(mn(x,a)>P||mx(y,a)<P)continue;
                 int off=mn(values[t]+rest,next[t]+val);
                 if(u+off<=goal)continue;
                 M p=bit(a)|bit(x)|bit(y);
                 if(!vac(left(p),right(p)))continue;
                 if(star[a]+1+off<=goal+loss<2>(p,g))continue;
                 return -4;
             }
             labels[k]=y;values[k]=val;next[k++]=rest;
          }
       }
    }
    return 1;
 }
 int shortrows(int *out){
    if(goal>=10*n-40)return 1;
    for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
       M p=bit(a)|bit(b);
       int v=1;
       if(goal<9*n-33)v=scarce(a,b,p,goal);
       if(v>0&&hlist[a][b])v=twotriple(a,b,p,hlist[a][b]);
       if(v<0){out[4]=a;out[5]=b;return v;}
    }
    return onetriple();
 }
 int run(int wanted,int *out,int mode){
   grid();setup();regular();
   goal=B-reg-A*T+wanted;
   maxcost=12*n-52;
   if(maxcost<=goal)return 1;
   generate();
   out[0]=m;out[1]=reg;out[2]=goal;
   if(!m)return 1;
   assess();
   
   if(mode!=1){
      int v=shortrows(out);
      if(v<0||mode==2)return v;
   }
   int nd=0,nt=0;calls=0;
   int lim=goal-4*n+20;
   for(int a=0;a<n;a++)for(int b=a+1;b<n;b++){
      int h=hlist[a][b];if(h<2)continue;
      int coarse=mn(opt[a]+star[b],opt[b]+star[a]);
      if(coarse<=lim)continue;
      M p=bit(a)|bit(b);
      int AB=0,AB0=0;
      int ph=mx(mn(star[b]+part[a][b],opt[b]+part0[a][b]),mn(star[a]+part[b][a],opt[a]+part0[b][a]));
      int ph0=mx(star[b]+part0[a][b],star[a]+part0[b][a]);
      through(a,b,p,lim,AB,AB0);
      int v=mx(ph,AB);
      if(v<=lim)continue;
      nd++;
      for(int i=0;i<h;i++){
         int t=indlist[a][b][i];M r=w[t].m^p;
         list[i]={::low(r),high(r),w[t].loss,t};
      }
      for(int i=0;i<h;i++)for(int j=0;j<i;j++){
         Edge D=list[i],E=list[j];
         M f=bit(E.j)|bit(E.k),g=bit(D.j)|bit(D.k);
         if(f&g)continue;
         int F=pair(D.j,D.k,f,2);
         int H=goal-F;
         if(v<=H)continue;
         int v0=mn(AB,mx(mx(base[D.j][E.j],base[D.j][E.k]),mx(base[D.k][E.j],base[D.k][E.k])));
         int l=mx(D.l,E.l);
         int sv=mx(mx(bestp[D.j][E.j],bestp[D.j][E.k]),mx(bestp[D.k][E.j],bestp[D.k][E.k]));
         if(sv<=H+l)v0=0;
         if(v0<=H&&ph<=H||mx(AB0,ph0)<=H+l)continue;
         nt++;
         l=loss<2>(p|f,p|g,0,mx(AB0,ph0)-H);
         v0=mn(v0,sv-l);
         int v1=mn(ph,ph0-l);
         if(v0>H){
           
           v0=exact(a,b,p,f,g,l,H);
         }
         if(v1>H)v1=mx(exactpartial(a,b,f,g,l,H),exactpartial(b,a,f,g,l,H));
         if(mx(v0,v1)>H){
           out[3]=nd;out[4]=a;out[5]=b;out[6]=D.j;out[7]=D.k;out[8]=E.j;out[9]=E.k;
           out[10]=v0;out[11]=v1;out[12]=F;out[13]=l;out[14]=nt;out[15]=calls;
           return 0;
         }
      }
   }
   out[3]=nd;out[14]=nt;out[15]=calls;
   return 1;
 }
};
Filter q;
}
extern "C" int wing305(int n,int A,int T,int z,int e,int l,int wanted,int mode,int *out){
 q.n=n;q.A=A;q.T=T;q.z=z;q.e=e;q.L=l;q.P=l+A-1;q.R=q.P+T-1;q.o=n+1-A-T;
 return q.run(wanted,out,mode);
}
