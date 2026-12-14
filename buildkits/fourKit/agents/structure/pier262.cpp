// Intersections with an actually present progression restrict each exterior label pair.
// The same projected-row price serves for arbitrary k=h, L>=4.
namespace {
int mn(int a,int b){return a<b?a:b;}
int mx(int a,int b){return a>b?a:b;}
int az(int a){return a>=0?a:-a;}
int cap(int v,int L){
    int total=0;
    for(int h=L;h<=v;h++)total+=mn(h,v+1-h);
    return total;
}
struct Policy {
    int n,L,k,A,T,Q,m,mode[10],E,r,s;
    int w,p,o,ell,er;
    bool hits(int a,int b,int d){
        int left=Q,right=Q; bool inside=false;
        for(int x=a;x<=b;x+=d){
            if(x<0||x>=w)continue;
            inside=true;
            left=x<=p?mn(left,p-x):left;
            right=x>=p?mn(right,x-p):right;
        }
        return inside&&mx(0,left-r)*mx(0,right-s)<=E;
    }
    bool valid(int a,int b,int d){
        if(a>p||b<p)return false;
        if(!hits(a,b,d))return false;
        if((r&&a>p-r&&b<p+Q)||(s&&a>p-Q&&b<p+s))return false;
        for(int x=2;x<m+2;x++){
            const int t=mode[x];
            if(t==-2){if(d==x&&a>=0&&b<w)return false;continue;}
            if(t<0||t>=x){if(d==x&&p-Q<a&&b<p+Q)return false;}
            if(t<0)continue;
            bool found=false;
            for(int y=a;y<=b;y+=d)if((t>=x?(y>=0&&y<w):az(y-p)<Q)&&(p-y-t)%x==0){found=true;break;}
            if(!found)return false;
        }
        return true;
    }
    bool ok_core(int a,int b,int d){
        if(!hits(a,b,d))return false;
        for(int x=2;x<m+2;x++){
            const int t=mode[x];
            if(t<0)continue;
            bool found=false;
            for(int y=a;y<=b;y+=d)if((t>=x?(y>=0&&y<w):az(y-p)<Q)&&(p-y-t)%x==0){found=true;break;}
            if(!found)return false;
        }
        return true;
    }
};
int extra(int g,int u){
    int total=0;
    for(int x=1;x<=u;x++){
        int ct=0;
        for(int b=1;b<x;b++)if(g%b==0&&x%b==0)ct++;
        total+=mx(1,ct);
    }
    return total;
}
int midfee(int g){
    int total=0;
    for(int b=1;b<=g/6;b++)if(g%b==0){
        int h=g/b;
        for(int q=3;q<h;q++)if(h%q==0){total++;break;}
    }
    return total;
}
struct Spot {
    int danger,fee,limit,y,z,dir;
};
struct Status {
    int left,right,d,next;
};
struct Exterior:Policy {
    Spot slots[70];int ns;
    void add(int a,int fee,int limit,int y,int z,int dir){
        int count=0;
        for(int t=1;t<=2*Q-1;t++){
            for(int j=mx(0,t-Q);j<=mn(Q-1,t-1);j++)
                if(j>=r&&t-1-j>=s&&(a<p-j||a>p+t-1-j))count++;
            if(count>E){limit=mn(limit,t+fee);break;}
        }
        for(int d=2;d<m+2;d++)if(mode[d]>=0&&mode[d]<d){
            int t=mode[d],sz=0;
            for(int x=-Q+1;x<Q;x++)sz+=((x-t)%d==0);
            if(az(a-p)>=Q||(p-a-t)%d!=0)limit=mn(limit,sz+fee);
        }
        slots[ns++]={a,fee,limit,y,z,dir};
    }
    int labels(){
        ns=0;
        for(int l=0;l<2;l++){
            int side=l?er:ell;
            for(int i=2;i<=side;i++)for(int j=1;j<i;j++){
                int anchor=i-2*j,fee=anchor<0?0:i-j-1+side-i;
                add(l?w-1-anchor:anchor,fee,w+side-i,l?w-1+i:-i,l?w-1+j:-j,l?1:-1);
            }
        }
        for(int i=1;i<=ell;i++)for(int j=1;j<=er;j++){
            int g=w+i+j-1;
            add(g%2?-1:g/2-i,midfee(g)+extra(g,ell-i)+extra(g,er-j),w+o-i-j,-i,w+j-1,0);
        }
        int sum=0;for(int i=0;i<ns;i++)sum+=slots[i].limit;return sum;
    }
    int interval(int a,int b,int d){
        int cost=0,L=(b-a)/d+1,inner=0;
        for(int x=a;x<=b;x+=d)inner+=x>=0&&x<w;
        for(int i=0;i<ns;i++){
            int x=slots[i].danger;
            int y=slots[i].y,z=slots[i].z,dir=slots[i].dir;
            bool blocked=(a<=x&&x<=b&&(x-a)%d==0)
                      ||(a<=y&&y<=b&&(y-a)%d==0)
                      ||(a<=z&&z<=b&&(z-a)%d==0)
                      ||(dir<0&&a<y)||(dir>0&&b>y);
            cost+=blocked?slots[i].limit:mn(slots[i].limit,(dir?inner:L)+slots[i].fee);
        }
        return cost;
    }
    int go(int *ans){
        // Each candidate defines the highest multi-label count it permits.
        int upper=labels();
        if(upper>=5000)return -1;
        int head[5000],ordinary[5000];
        for(int i=0;i<=upper;i++){head[i]=-1;ordinary[i]=0;}
        for(int a=0;a<=p;a++)for(int b=mx(p,a+2);b<w;b++)
            if(valid(a,b,1))ordinary[interval(a,b,1)]++;
        Status rec[12000];int q=0;
        int thru[70][70]={},base[70]={},alt[70]={},best[70]={},top[70]={};
        int reg=0,W=A*T+1;
        int sum=0;
        for(int d=1;d<=(n-1)/(L-2);d++){
            int largest[70]={},all=0;
            for(int r=0;r<d;r++){
                int count=0,start=r;
                for(int b=r+(L-2)*d;b<w;b+=d){
                    if(b-start<(L-2)*d)continue;
                    if(!ok_core(start,b,d))continue;
                    count++;start=b;
                }
                int pos=r;while(pos&&largest[pos-1]<count){largest[pos]=largest[pos-1];pos--;}
                largest[pos]=count;
            }
            for(int i=0;i<mn(d,k);i++)all+=largest[i];
            const int c=mn(2*k,largest[0]);
            int mono=o&&c?mx(o*mn(2,c),c+o-1):0;
            if(d==1){sum+=mono;continue;}
            const int full=cap((n+d-1)/d,L);
            for(int a=-ell;a<w+er;a++)for(int b=a+(L-1)*d;b<w+er;b+=d){
                if(!valid(a,b,d))continue;
                {
                    int val=interval(a,b,d);
                    if(q>=12000)return -2;
                    rec[q]={a+ell,b+ell,d,head[val]};head[val]=q++;
                }
            }
            base[d]=mono-full;
            int main=0,out=0;
            for(int a=0;a<n;a++){
                main=mx(main,thru[d][a]);
                if(a<ell||a>=ell+w)out=mx(out,thru[d][a]);
            }
            alt[d]=(o?mn(2*k,all):0)-full;best[d]=mx(base[d],alt[d]);reg-=full;
            sum+=best[d];
        }
        int last=0,value=-1000000;
        for(int bar=upper;bar>=0;bar--){
            for(int i=head[bar];i>=0;i=rec[i].next){
                int d=rec[i].d,v=best[d];
                for(int x=rec[i].left;x<=rec[i].right;x+=d){
                    v=mx(v,++thru[d][x]+base[d]);
                    if(x<ell||x>=ell+w)v=mx(v,thru[d][x]+alt[d]);
                    if(thru[d][x]>top[d]){reg++;top[d]++;}
                }
                sum+=v-best[d];best[d]=v;
            }
            last+=ordinary[bar];
            // All smaller bar choices permit this number of ordinary members too.
            if(last>A*T)return -3;
            for(int t=0;t<=4;t++)ans[t*W+last]=mx(ans[t*W+last],t*(bar+sum)+(4-t)*reg);
        }
        return 0;
    }
};
}
extern "C" int pier262(const int *input,int *output){
    Exterior C;
    C.n=input[0];C.L=input[1];C.k=input[2];C.A=input[3];C.T=input[4];C.Q=input[5];C.m=input[6];
    if(C.n<21||C.n>69||C.L<4||C.L>8||C.k<2||C.k>10||C.m<0||C.m>8||C.A<C.Q||C.T<C.Q||C.Q<2)return -4;
    C.p=C.A-1;C.w=C.A+C.T-1;C.o=C.n-C.w;
    if(C.o<0||C.o>10||C.o>=C.w/2)return -5;
    for(int d=2;d<C.m+2;d++){
        int t=input[5+d];
        if(t<-2||t>=2*d)return -6;
        C.mode[d]=t;
    }
    C.E=input[7+C.m];C.r=input[8+C.m];C.s=input[9+C.m];
    for(int i=0;i<5*(C.A*C.T+1);i++)output[i]=-100000;
    for(C.ell=0;C.ell<=C.o;C.ell++){
        C.er=C.o-C.ell;
        int rc=C.go(output);
        if(rc)return rc;
    }
    for(int h=0;h<5;h++){for(int i=C.A*C.T-1;i>=0;i--)output[i]=mx(output[i],output[i+1]);output+=C.A*C.T+1;}
    return 0;
}
