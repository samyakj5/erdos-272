// Integer acceleration of the central estimates. All logged assertions remain active.
#include "sharp.cpp"
static inline I divf(I a,I b){assert(b>0);return a<0?-((-a+b-1)/b):a/b;}
static inline I eligible2(I n,I A,I W){
 if(W>=n)return 0;
 I O=n-(A?root(4*A+11):0);
 if(W<=O)return n;
 I lo=O,hi=n;
 while(lo<hi){
    I e=(lo+hi+1)/2;
    I s=divf(2*W+e-n-1,2);
    I F=1000000000000000LL,zs[]={0,O,2*W-e,s,s+1};
    for(auto o:zs)if(0<=o&&o<=O){
        I x=e-o,t=W-o;
        F=min(F,2*(n+1)*o-o*o+4*t*x-min(x*x,4*t*t));
    }
    if(F<=4*(((n+1)*(n+1))/4-3-A)+1)lo=e;else hi=e-1;
 }
 return lo;
}
static inline I act(I j,I o,I z,I M){
 I t=j-o;
 if(t<=0)return M;
 if(t*t<=z)return min(M,o+t+z/t);
 return min(M,o+2*t-ceilroot(4*(t*t-z)));
}
static inline I sep(I n,I A,I d){
 if(4*d>n+1||A<=2*d*(n+1-2*d))return n;
 I q=A-d*(n+1)+d*d;assert(q>0);
 return min(n,n+1-2*d-root(4*q-1));
}
struct Edge {int price,a,b;};
static inline bool great(Edge u,Edge v){
 return u.price>v.price||(u.price==v.price&&(u.a>v.a||(u.a==v.a&&u.b>v.b)));
}
extern "C" int seats(int M,int N,int L,int H,int A,int o,int z,int w,int mid,int side,int hmin,int k,int nedge,const int *data){
 assert(M<=300&&M>=120&&N<=M&&L>=4&&L<24&&w<=M&&A>=0);
 I E[220]={},cap[220]={},S[110]={},total=0;
 for(I d=1;d<=(M-1)/(L-1);d++){
    I b=(M-1)/d+1,v=b/(L-1),j=(b-1)/(L-1),a=min(2,v);
    I W=d==1?L-1:min((L-3)*d+1,max((L-4)*d+2,N+1-(L-1)*d));
    I W2=d*(2*L-6)+2;
    I s=S[d]=M-w+sep(w,A,d);
    I x=E[2*d]=min(act(W,o,z,M),eligible2(M,A,W));
    I y=E[2*d+1]=min(act(W2,o,z,M),eligible2(M,A,W2));
    x=min(s,x);y=(a==2?min(s,y):0);
    if(side>=d&&(side-1)*(side-d+1)>z){
        I U=min((L-2)*d+1,max((L-3)*d+2,N+1-(L-1)*d));
        I U2=(2*L-5)*d+2;
        I m=d%2==0?(M-1)/(d/2)-1:0;
        I m2=d%2==0?3:0;
        x=min(x,m+min(act(U,o,z,M),eligible2(M,A,U)));
        y=min(x,y,m2+min(act(U2,o,z,M),eligible2(M,A,U2)));
    }
    if(b<2*L-1)y=min(y,d%2==0?3:0);
    cap[2*d]=x;cap[2*d+1]=y;
    total+=x+y;
    if(mid<side){
        I hidden=divf(o+z/(side-mid)-2,d);
        j=min(j,max(2+(2*mid/d)/(L-1),(hidden+2)/(L-2)));
        v=min(v,max(2+(2*mid/d+1)/(L-2),(hidden+2)/(L-2)));
    }
    I C=j<3?0:10+max(j-2,j>=4?8:0);
    if(d==1||b<hmin-1){if(b>=hmin-1)total+=C;continue;}
    I hub=C+max(0,v-a),few=2*a+max(0,v-a),p=k?k:H,leaves=min(p,d-1);
    I many=leaves>=2?min(v+(leaves-1)*j,2*p):0;
    total+=max(hub+max(few,many),3*v);
 }
 assert(nedge<16000);
 Edge buf[16000];int n=0;
 for(int e=0;e<nedge;e++){
    int a=data[3*e],b=data[3*e+1],c=data[3*e+2];
    assert(a>0&&b>0&&a<220&&b<220);
    I val=cap[a]+cap[b]-min(S[b/2],max(E[a],E[b]))-c;
    if(val>0)buf[n++]={(int)val,a,b};
 }
 bool used[220]={};
 while(n>0){
    int best=0;
    for(int i=1;i<n;i++)if(great(buf[i],buf[best]))best=i;
    Edge v=buf[best];total-=v.price;used[v.a]=used[v.b]=true;
    int j=0;
    for(int i=0;i<n;i++)if(!used[buf[i].a]&&!used[buf[i].b])buf[j++]=buf[i];
    n=j;
 }
 assert(total>=0&&total<=10000000);return int(total);
}
extern "C" int vertices(int M,int D,int z,int w,const int* prices){
 D=(int)min(D,w-2);
 if(z<=0||D<=0)return 0;
 assert(M<=300&&w<=M&&z<=22000);
 int freq[1024]={},peak=0;
 for(int i=1; i<=D&&i*i<=z; i++){
    int x=z-i*D,u=int(min(2*D,w-1,z/i+i));
    int hi=int(min(D,z/i,w-1-i));
    for(int j=i;j<=hi;j++){
        int a=int(min(u,D+i+divf(x,j)));
        int g=w+1-i-j;
        assert(0<=w-a&&w-a<g&&g<M);
        int v=prices[g*M+w-a];
        assert(v>=0&&v<1024);
        freq[v]+=(i==j?1:2);
        if(v>peak)peak=v;
    }
 }
 int res=0;
 for(int v=peak;v>0&&z>0;v--){
   int b=int(min(z,freq[v]));res+=b*v;z-=b;
 }
 return res;
}
extern "C" int pergrid(int N,int M,int k,int s,int D,int A,int T,int mp,int o,int z,int e,int level,int lo,int la,int ha,int *v){
    assert(120<=N&&N<=M&&M<=300&&s>=1&&s<=5&&k>=3*s+2&&k<=M);
    for(I d=1;d<=(M-1)/(k-s-1);d++){
        I n=oriented(N,M,k,s,d,D,A,T,mp,o,z,e,level,lo,la,ha);
        assert(n>=0&&n<2000000000);v[d]=(int)n;
    }
    return (M-1)/(k-s-1);
}
