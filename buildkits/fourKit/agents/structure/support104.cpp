// Exact maximization of short-support charges over the representative choices.
namespace {
struct Pair {int a,b;};
struct Entry {Pair p; int u,w,c,m;};
struct Row {int n,v,l,h,z; Entry opt[40];};
inline int minv(int a,int b){return a<b?a:b;}
inline bool meets(Pair x,Pair y){
    return x.a==y.a || x.b==y.a || x.a==y.b || (x.b>=0 && x.b==y.b);
}
inline int hit(Pair x,const Row &r){
    return int(r.l<=x.a&&x.a<r.h)+int(r.l<=x.b&&x.b<r.h);
}
struct Problem {
    int m;
    Row rows[7]; Pair keys[7];
    int recurse(int i){
        if(i<m){
            keys[i]={-1,-1};
            int val=recurse(i+1);
            for(int h=0;h<rows[i].z;h++){
                const Entry &e=rows[i].opt[h];
                if(e.m<5)continue;
                bool ok=true;
                for(int j=0;j<i;j++)if(keys[j].a>=0 && !meets(keys[j],e.p)){ok=false;break;}
                if(!ok)continue;
                keys[i]=e.p;
                int x=recurse(i+1);
                if(x>val)val=x;
            }
            return val;
        }
        int val=0;
        for(int j=0;j<m;j++){
            const Row &r=rows[j];
            int fees[10]={};
            for(int h=0;h<r.z;h++){
                const Entry &e=r.opt[h];
                int c=e.c*(keys[j].a<0?minv(4,e.m):e.m);
                for(int k=0;k<m && c>0;k++){
                    if(j==k||keys[k].a<0||meets(keys[k],e.p))continue;
                    int hits=int(j<k)+hit(keys[k],r);
                    int extra=(j>k && e.c==2 && hit(e.p,rows[k]))?3:0;
                    c=minv(c,e.c*hits+extra);
                }
                fees[e.u]+=c;
                if(e.w>=0)fees[e.w]+=c;
            }
            for(int h=0;h<r.n;h++)val+=minv(fees[h],r.v);
        }
        return val;
    }
};
}
extern "C" int supports104(const int *data,int size){
    if(size<1)return -1;
    int k=0;
    Problem x;
    x.m=data[k++];
    if(x.m<0||x.m>7)return -1;
    for(int i=0;i<x.m;i++){
        if(k+5>size)return -1;
        Row &r=x.rows[i];
        r.n=data[k++];r.v=data[k++];r.l=data[k++];r.h=data[k++];r.z=data[k++];
        if(r.n<0||r.n>10||r.v<0||r.v>69||r.l<0||r.h>69||r.h<=r.l||r.z<0||r.z>40)return -1;
        if(k+r.z*6>size)return -1;
        for(int j=0;j<r.z;j++){
            Entry &e=r.opt[j];
            e.p.a=data[k++];e.p.b=data[k++];e.u=data[k++];e.w=data[k++];e.c=data[k++];e.m=data[k++];
            if(e.p.a<0||e.p.a>=69||e.p.b< -1||e.p.b>=69||e.u<0||e.u>=r.n||e.w< -1||e.w>=r.n)return -1;
            if(e.c<1||e.c>2||e.m<0||e.m>69)return -1;
        }
    }
    if(k!=size)return -1;
    return x.recurse(0);
}
