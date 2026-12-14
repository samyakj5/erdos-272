// Projection at measured size five. Requires n<=49 and two distinct anchors.
namespace willow5 {
static int N,p,zeta;
static int code[64],gamma[64][64];
static Price (*c)[64];
static constexpr int cover[6]={0,0,0,2,3,6};
static int support(int x,int y){
    int g=y-x;
    if(g!=6&&g!=12)return 0;
    int k=g/6, a=mn(x,N-1-y),b=mx(x,N-1-y);
    return (a>=6*k || (a>=3*k && b>=12*k)) + (a>=6*k&&b>=12*k);
}
struct Top {
    int v[8]={},hit[3]={};
    void add(int k,int f,int x){
        choose(v,k,f);
        for(int i=0;i<3;i++)if((1<<i)&code[x])hit[i]=mx(f,hit[i]);
    }
    int sum(int k,int prior) const {
        int a=0,b=v[k-1];
        for(int i=0;i<k-1;i++)a+=v[i];
        for(int i=0;i<3;i++)if(!(prior&(1<<i)))b=mn(b,hit[i]);
        return a+b;
    }
};
static int star[6][6],individual[64][6];
static void set(Price m[64][64],int n,int P,int a,int t,int Z,int E,int Q){
    N=n; p=P; c=m;
    zeta=n<37?2:n<49?3:4;
    W center=less(n);
    for(int i=1;i<=a;i++){
        int j=E/i+1;
        if(j<=t&&(a-i+1)*(t-j+1)<=Z)j=Q/i+1;
        if(j<=t&&i+j-1<pop(center))center=less(P+j)^less(P-i+1);
    }
    for(int x=0;x<n;x++){
        code[x]=int(!!(center&bit(x)))+2*(x<=P)+4*(x>=P);
        for(int y=x+1;y<n;y++){
            int b=gamma[x][y]=gamma[y][x]=support(x,y);
            m[x][y].base=m[y][x].base=mn(m[x][y].base,n-3+b);
        }
    }
    for(auto &line:star)for(int&u:line)u=0;
    for(int x=0;x<n;x++)for(int e=0;e<5;e++){
        int b=0;
        for(int w=1;w<=5;w++){
            Top ordered,low,mixed;
            for(int y=0;y<n;y++)if(x!=y){
                int h=c[x][y].fee(e),v=mn(h,n-e-w-2+gamma[x][y]),f=0;
                for(int j=0;j<w;j++)f+=c[x][y].fee(e+j);
                ordered.add(w,f,y);low.add(w,v,y);mixed.add(w,h+2*v,y);
            }
            int prior=e?7:0;
            int u=mn(ordered.sum(w,prior)/w,mn(low.sum(w,prior)+cover[w],mixed.sum(w,prior)/3));
            b=mx(b,u);
            star[e][w]=mx(star[e][w],b);
        }
        individual[x][e]=b;
    }
    for(int e=0;e<5;e++)for(int w=1;w<=5;w++){
        star[e][w]=mn(star[e][w],w*(n-e-3)-w*(w-1)/2+zeta);
    }
    for(int e=0;e<5;e++)for(int x=0;x<n;x++)individual[x][e]=mn(individual[x][e],star[e][5]);
}
// Scores for a first-hit order average, and for two projected alternatives.
struct Three {
    int a,b,c;
    inline void add(Three t) {a+=t.a;b+=t.b;c+=t.c;}
    inline int bound(int u,int v)const{
        return mn(a/(u*v),mn(b/3,u==1?c+cover[v]:(c+u*cover[v]+v*cover[u])/4));
    }
};
static inline Three entry(int x,int y,int u,int v,int e){
    int a=0,h=c[x][y].fee(e),l=mn(h,N-e-u-v-1+gamma[x][y]);
    for(int i=0;i<u;i++)for(int j=0;j<v;j++)a+=c[x][y].fee(e+i+j);
    return {a,h+2*l,u==1?l:h+3*l};
}
struct Picker {
    Top a,b,c;
    inline void add(int v,Three z,int y){a.add(v,z.a,y);b.add(v,z.b,y);c.add(v,z.c,y);}
    inline Three sum(int v,int prior)const{
        return {a.sum(v,prior),b.sum(v,prior),c.sum(v,prior)};
    }
};
static inline int unknown(int u,int v,int e){
    int h=0,w=0;
    for(int i=0;i<u;i++)h+=star[e+i][v];
    for(int j=0;j<v;j++)w+=star[e+j][u];
    Picker best;
    for(int x=0;x<N;x++){
        Picker row;
        for(int y=0;y<N;y++)if(y!=x)row.add(v,entry(x,y,u,v,e),y);
        best.add(u,row.sum(v,7),x);
    }
    return mn(mn(h,w),best.sum(u,7).bound(u,v));
}
static Three wide[4][8][64];
static Three entries[2][5][64][64];
static int part(){
    // All witnesses have size five. Enumerate the intersection I and the
    // proper subset seen by T. Keep the row sum on positions outside I.
    int best=0;
    for(int r=2;r<=3;r++){
        int d=5-r;
        for(int x=0;x<N;x++){
            Picker row;
            for(int y=0;y<N;y++)if(x!=y)row.add(d,entry(x,y,d,d,r),y);
            for(int prior=0;prior<8;prior++)wide[r][prior][x]=row.sum(d,prior);
        }
        for(int s=1;s<r;s++)for(int x=0;x<N;x++)for(int y=0;y<N;y++)if(x!=y){
            entries[r-s-1][5-s][x][y]=entry(x,y,r-s,5-s,s);
        }
        int filter=unknown(d,d,r);
        for(int x=0;x<N;x++)for(int g=1;x+g*(r-1)<N;g++){
            int id[3]={x,x+g,x+2*g};
            int all=code[x]|code[x+g]|(r==3?code[x+2*g]:0);
            W free=less(N)^(ray[g][r]<<x);
            Picker both;
            for(W t=free;t;t&=t-1){
                int i=low(t);
                both.add(2*d,wide[r][all][i],i);
            }
            auto p=both.sum(2*d,7);p.a/=2;p.b/=2;p.c/=2;
            int tail=mn(filter,p.bound(d,d));
            int C[3]={};for(int i=0;i<r;i++)C[i]=id[i];
            // r=2: (1,1). r=3: (1,2),(2,1).
            for(int i=0;i<r;i++)for(int s=1;s<r;s++){
                int start=0,prior=0,u=r-s,v=5-s;
                for(int j=0;j<s;j++){
                    int y=C[(i+j)%r];
                    prior|=code[y];
                    start+=individual[y][j];
                }
                Picker sum;
                for(W t=free;t;t&=t-1){
                    int y=low(t);Three h={};
                    for(int j=s;j<r;j++)h.add(entries[u-1][v][C[(i+j)%r]][y]);
                    sum.add(v,h,y);
                }
                int middle=sum.sum(v,prior).bound(u,v);
                int generic=0;
                for(int j=s;j<r;j++)generic+=star[j][v];
                best=mx(best,start+mn(middle,generic)+tail);
            }
        }
    }
    return best;
}
static void finish(int *out) {
    int init=star[0][5],a=star[1][5],b=star[2][5];
    out[1]=mn(out[1],init+unknown(1,4,1));
    out[2]=mn(out[2],init+mx(unknown(2,4,1),a+unknown(1,3,2)));
    out[3]=mn(out[3],init+mx(unknown(3,4,1),a+mx(unknown(2,3,2),b+unknown(1,2,3))));
    int many=mx(a+unknown(2,2,2),mx(unknown(2,4,1),a+unknown(1,3,2))+unknown(1,1,3));
    // One charge per crooked short row through the first position.
    // All short rows have size four and contain this position.
    int coupled=5*(N-3)-10+zeta+N+4-2*(N-2);
    out[4]=mn(out[4],many+mn(init,coupled));
    out[11]=mn(out[11],part());
}
}

