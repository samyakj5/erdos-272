using U=unsigned long long;
using V=unsigned __int128;
static int maxval(int x,int y){return x>y?x:y;}
static int minval(int x,int y){return x<y?x:y;}
static int weight(V v){return __builtin_popcountll((U)v)+__builtin_popcountll((U)(v>>64));}
struct Record {
    unsigned short loss2[2],loss3[3];
    unsigned char i[3],j[3],count;
};
static int oldboard,oldlength,allocated;
static Record data[1000000];
static int price(int n,int *v,int k,int p,int r){
    int pool[80],g=(n+p-1)/p,c=0;
    for(int i=0;i<k;i++)if(v[i]%p==r)pool[c++]=v[i]/p;
    int size=0,m[80]={},best=0;
    for(int j=7;j<=g;j++)size+=minval(j,g+1-j);
    if(!c)return size;
    int first=0;
    for(int x=0;x<=g-7;x++){
        while(first<c&&pool[first]<x)first++;
        if(first==c)break;
        int y=maxval(x+6,pool[first]);
        int z=g-1;
        for(int h=first+2;h<c;h++)if(pool[h]+pool[h-2]!=2*pool[h-1]){z=pool[h]-1;break;}
        for(int h=x;h<=z;h++)m[h]+=maxval(0,z-maxval(y,h)+1);
    }
    for(int h=0;h<g;h++)best=maxval(best,m[h]);
    return size-best;
}
static bool add(int n,int s,int f,int d,int y,Record &v){
    int points[80],k=0; bool inserted=false;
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
    for(int j=0;j<2;j++)v.loss2[j]=price(n,points,k,2,j);
    for(int j=0;j<3;j++)v.loss3[j]=price(n,points,k,3,j);
    return true;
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
extern "C" int project7(int n,int L,int A,int T,int o,int z,int q,int m2,int m3,U* out){
    if(n<42||n>79||L<6||L>7||A+T!=n-o+1||A<1||T<1||o<0||o>60||q<0||q>n)return -1;
    const bool build=oldboard!=n||oldlength!=L;
    int used=0,H=6*(o+1);
    U pairs[80][80],through[80],base[80][80];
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
        if(d>=16)return -2;
        V valid[2][366][16]={},lines[16]={};
        for(int f=0;f<n;f++){
            U u=0;
            for(int s=f;s>=0;s-=d){u|=through[s];base[s][f]=u;}
            lines[f%d]|=(V)1<<f;
        }
        for(int r=0;r<d;r++)for(int y=0;y<n;y++){
            U first[6]={},second[6]={},ends[80][6]={};
            for(int f=r+(L-1)*d;f<n;f+=d){
                for(int s=f-(L-1)*d;s>=r;s-=d){
                    if(y%d==r&&s-d<=y&&y<=f+d)continue;
                    if(used>=1000000)return -3;
                    Record &v=data[used++];
                    if(build&&!add(n,s,f,d,y,v))return -4;
                    U mask=base[s][f]|through[y];
                    for(int j=0;j<v.count;j++)mask&=pairs[v.i[j]][v.j[j]];
                    if(!mask)continue;
                    int t=2*y==2*s+d?s+d:s;
                    for(int i=0;i<2;i++)if(v.loss2[i]<=m2)for(int j=0;j<3;j++)if(v.loss3[j]<=m3){
                        int b=i*3+j;
                        first[b]|=mask;
                        second[b]|=mask&ends[t][b];
                    }
                }
                for(int j=0;j<6;j++)ends[f][j]=first[j];
            }
            for(int l=0;l<2;l++)for(int b=0;b<6;b++){
                U bits=l?second[b]:first[b];
                while(bits){int pos=__builtin_ctzll(bits);bits&=bits-1;
                    valid[l][6*pos+b][r]|=(V)1<<y;
                }
            }
        }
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
    oldboard=n;oldlength=L;allocated=used;
    return used;
}
