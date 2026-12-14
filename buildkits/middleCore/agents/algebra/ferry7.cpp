using U=unsigned long long;
using V=unsigned __int128;
static int maxval(int x,int y){return x>y?x:y;}
static int minval(int x,int y){return x<y?x:y;}
static int weight(V v){return __builtin_popcountll((U)v)+__builtin_popcountll((U)(v>>64));}
struct Record {
    unsigned short loss[91];
    unsigned char i[3],j[3],count;
};
static int oldboard,oldlength,oldthreshold,allocated;
static Record data[370000];
static int price(int n,int threshold,int *v,int k,int p,int r){
    int pool[96],g=(n+p-1)/p,c=0;
    for(int i=0;i<k;i++)if(v[i]%p==r)pool[c++]=v[i]/p;
    int size=0,m[96]={},best=0;
    for(int j=threshold;j<=g;j++)size+=minval(j,g+1-j);
    if(!c)return size;
    g=(n+p-1-r)/p;
    int first=0;
    for(int x=0;x<=g-threshold;x++){
        while(first<c&&pool[first]<x)first++;
        if(first==c)break;
        int y=maxval(x+threshold-1,pool[first]);
        int z=g-1;
        for(int h=first+2;h<c;h++)if(pool[h]+pool[h-2]!=2*pool[h-1]){z=pool[h]-1;break;}
        for(int h=x;h<=z;h++)m[h]+=maxval(0,z-maxval(y,h)+1);
    }
    for(int h=0;h<g;h++)best=maxval(best,m[h]);
    return size-best;
}
static bool add(int n,int threshold,int s,int f,int d,int y,Record &v){
    int points[96],k=0; bool inserted=false;
    for(int x=s;x<=f;x+=d){
        if(!inserted&&x>y){points[k++]=y;inserted=true;}
        points[k++]=x;
    }
    if(!inserted)points[k++]=y;
    v.count=0;
    for(int i=2;i<k;i++)if(points[i]+points[i-2]!=2*points[i-1]){
        if(v.count==3)return false;
        v.i[v.count]=points[i-2];v.j[v.count]=points[i];v.count++;
    }
    for(int j=2;j<=13;j++)for(int r=0;r<j;r++)v.loss[j*(j-1)/2+r]=
        j*6<n?price(n,threshold,points,k,j,r):0;
    // Single totals and individual class minima.
    for(int j=7;j<=13;j++)if(j!=10&&j!=12){
        int base=j*(j-1)/2;
        int step=j==8?4:j==9?3:1;
        for(int r=step;r<j;r++)v.loss[base+r%step]=minval(v.loss[base+r%step],v.loss[base+r]);
    }
    return true;
}
struct Payment {unsigned short step2[2],rest[6]; int token;};
static Payment cache[3][370000];
static int current=0,sequence=0,signature[3][14]={},age[3]={};
static U pass[96][96][96];
static int setup(bool build,const int *held){
    if(build)for(int i=0;i<3;i++)age[i]=0;
    for(int i=0;i<3;i++)if(age[i]){
        bool ok=true;
        for(int d=2;d<=13;d++)if(signature[i][d]!=held[d]){ok=false;break;}
        if(ok){current=i;return 1;}
    }
    if(sequence>=2000000000)return 0;
    current=(current+1)%3;age[current]=++sequence;
    for(int d=2;d<=13;d++)signature[current][d]=held[d];
    return 1;
}
static int permitted(const Record &v,int *held,int low,int high,int excess){
    auto &entry=cache[current][&v-data];
    if(entry.token!=age[current]){
        entry.token=age[current];
        auto cost=[&](int d,int r){return maxval(0,v.loss[d*(d-1)/2+r]-held[d]);};
        for(int a=0;a<2;a++){
            entry.step2[a]=cost(2,a);
            for(int b=0;b<3;b++){
                int cur=cost(3,b)+cost(6,(3*a+4*b)%6);
                cur+=cost(7,0)+cost(9,b)+cost(11,0)+cost(13,0);
                int add=10000;
                for(int r=a;r<4;r+=2)
                    add=minval(add,cost(4,r)+cost(8,r)+cost(12,(9*r+4*b)%12));
                cur+=add;
                add=10000;
                for(int r=0;r<5;r++)
                    add=minval(add,cost(5,r)+cost(10,(5*a+6*r)%10));
                entry.rest[3*a+b]=cur+add;
            }
        }
    }
    int bits=0;
    for(int a=0;a<2;a++){
        int c2=maxval(low,entry.step2[a]);
        if(c2>high)continue;
        for(int b=0;b<3;b++)if(c2+entry.rest[3*a+b]<=excess)bits|=1<<(3*a+b);
    }
    return bits;
}
static int cap(int d,V* sets,V* lines,V &all){
    if(d==1){all=sets[0];return weight(all);}
    int f=0,g=0,h=0,best=0;
    all=0;
    for(int i=0;i<d;i++){
        V v=sets[i];all|=v;
        int top=1;
        if(d>=3)best=maxval(best,weight(v)+1);
        for(int j=0;j<d;j++)if(i!=j){
            V y=sets[j]&lines[i];
            best=maxval(best,weight(v|y));top=maxval(top,weight(y));
        }
        if(top>f){h=g;g=f;f=top;}else if(top>g){h=g;g=top;}else h=maxval(h,top);
    }
    if(d>=3)best=maxval(best,f+g+h);
    return minval(best,weight(all));
}
#include "cluster6.h"
extern "C" int ferry7(int n,int hmax,int A,int T,int o,int z,int e,int q,int low,int high,int excess,int shortcap,int *held,U* out){
    const int threshold=7,L=6;
    if(n<42||n>79||low<0||high<low||excess<high||shortcap<0||A+T!=n-o+1||A<1||T<1||o<0||o>60||q<0||q>n)return -1;
    const bool build=oldboard!=n||oldlength!=L||oldthreshold!=threshold;
    if(!setup(build,held))return -6;
    int used=0,H=6*(o+1);
    U pairs[96][96],through[96],base[96][96];
    int limits[96];
    for(int u=0;u<=T;u++){
        int rect=0,ordinary=0,t=0;
        for(int x=0;x<A;x++){
            int count=x==0?T:maxval(1,T-z/(A-x));
            ordinary+=minval(count,maxval(0,6-x));
        }
        if(ordinary>e+shortcap){limits[u]=-1;continue;}
        for(;t<A;t++){
            int count=t==0?T:maxval(1,T-z/(A-t));
            int add=minval(u,count);
            rect+=add;
            ordinary+=maxval(0,add-maxval(0,6-t));
            if(rect>e||ordinary>e+shortcap)break;
        }
        limits[u]=t;
    }
    if(limits[T]>=A)limits[T]=A-1;
    for(int x=0;x<n;x++){
        through[x]=0;
        for(int i=0;i<=o;i++){
            int p=i+A-1;
            if(x>=p-q&&x<=p+q)through[x]|=1ULL<<i;
        }
        for(int y=x+1;y<n;y++){
            U bits=0;
            for(int i=0;i<=o;i++){
                int p=i+A-1,e=i+n-o-1;
                if(x<i||y>e||(x<p&&p<y&&(x-i+1)*(e-y+1)<=z))bits|=1ULL<<i;
            }
            pairs[x][y]=bits;
        }
    }
    for(int d=1;d*(L-1)<n;d++){
        if(d>=24)return -2;
        V contains[366][96]={},valid[2][366][24]={},lines[24]={};
        for(int f=0;f<n;f++){
            U u=0;
            for(int s=f;s>=0;s-=d){u|=through[s];base[s][f]=u;}
            lines[f%d]|=(V)1<<f;
        }
        int inverse[96]={},col=T;
        for(int l=0;l<=A;l++){
            while(col>0 && limits[col]<l)col--;
            inverse[l]=col;
        }
        for(int s=0;s<n;s++)for(int f=s+(L-1)*d;f<n;f+=d){
            U mask=0,diff[97]={};
            for(int i=0;i<=o;i++){
                int p=i+A-1;
                int l=minval(A,s>p?A:(f<=p?p-f:(p-s)%d));
                int r=minval(T,f<p?T:(s>=p?s-p:(f-p)%d));
                if(limits[r]<0)continue;
                if(l<=limits[r])mask|=1ULL<<i;
                else{
                    int low=maxval(0,p-limits[r]);
                    int high=minval(n,p+inverse[l]+1);
                    diff[low]^=1ULL<<i;
                    diff[high]^=1ULL<<i;
                }
            }
            for(int y=0;y<n;y++)pass[s][f][y]=(mask^=diff[y]);
        }
        for(int r=0;r<d;r++)for(int y=0;y<n;y++){
            U first[6]={},second[6]={},ends[96][6]={},cover[96][6]={};
            for(int f=r+(L-1)*d;f<n;f+=d){
                for(int s=f-(L-1)*d;s>=r;s-=d){
                    if(y%d==r&&s-d<=y&&y<=f+d)continue;
                    if(used>=370000)return -3;
                    Record &v=data[used++];
                    if(build&&!add(n,threshold,s,f,d,y,v))return -4;
                    U mask=base[s][f]|through[y];
                    for(int j=0;j<v.count;j++)mask&=pairs[v.i[j]][v.j[j]];
                    mask&=pass[s][f][y];
                    if(!mask)continue;
                    int legal=permitted(v,held,low,high,excess);
                    if(!legal)continue;
                    int t=2*y==2*s+d?s+d:s;
                    while(legal){
                        int b=__builtin_ctz(legal);legal&=legal-1;
                        first[b]|=mask;
                        second[b]|=mask&ends[t][b];
                        if(d>=3)for(int h=s;h<=f;h+=d)cover[h][b]|=mask;
                    }
                }
                for(int j=0;j<6;j++)ends[f][j]=first[j];
            }
            if(d>=3)for(int h=r;h<n;h+=d)for(int b=0;b<6;b++){
                U bits=cover[h][b];
                while(bits){int i=__builtin_ctzll(bits);bits&=bits-1;
                    contains[6*i+b][h]|=(V)1<<y;
                }
            }
            for(int l=0;l<2;l++)for(int b=0;b<6;b++){
                U bits=l?second[b]:first[b];
                while(bits){int pos=__builtin_ctzll(bits);bits&=bits-1;
                    valid[l][6*pos+b][r]|=(V)1<<y;
                }
            }
        }
        for(int i=0;i<H;i++){out[(48+d)* (1+2*H)+i]=allsupport(n,L,hmax,d,valid[0][i],valid[1][i],lines,contains[i]);}
        for(int l=0;l<2;l++){
            int best=0;
            U* dst=out+(2*d+l)*(1+2*H);
            for(int i=0;i<H;i++){
                V all=0;
                best=maxval(best,cap(d,valid[l][i],lines,all));
                dst[1+2*i]=(U)all;dst[2+2*i]=(U)(all>>64);
            }
            dst[0]=best;
        }
    }
    if(!build&&used!=allocated)return -5;
    oldboard=n;oldlength=L;oldthreshold=threshold;allocated=used;
    return used;
}
