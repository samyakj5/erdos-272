// Count crooked projections with a fixed covered square and a list of central masks.
namespace {
int mx(int a,int b){return a>b?a:b;}
int mn(int a,int b){return a<b?a:b;}
int az(int a){return a<0?-a:a;}
int suffix(const int *data,int a,int c,int H,int *result,int *scratch){
    if(a<1||a>34||c<1||c>34||H<0||H>1225)return -1;
    const int stride=H+1;
    int *prev=scratch,*next=scratch+(c+1)*stride;
    for(int i=0;i<(c+1)*stride;i++)prev[i]=0;
    result[0]=0;
    for(int i=a-1;i>=0;i--){
        for(int k=0;k<=H;k++)next[k]=0;
        int best=0,total=0;
        for(int j=1;j<=c;j++){
            total+=data[i*c+j-1];
            int *dst=next+j*stride,*src=prev+j*stride;
            for(int k=0;k<j&&k<=H;k++)dst[k]=dst[k-stride];
            for(int k=j;k<=H;k++)dst[k]=mx(dst[k-stride],total+src[k-j]);
            if((i+1)*j<=H)best=mx(best,total+src[H-(i+1)*j]);
        }
        result[a-i]=best;
        int *temp=prev;prev=next;next=temp;
    }
    return 0;
}
int layers(const int *data,int t,int a,int D,int *result,int *scratch){
    if(t<0||t>69||a<1||a>34||D<0||D>1225)return -1;
    const int stride=D+1;
    int *prev=scratch,*next=scratch+(a+1)*stride;
    for(int i=0;i<(a+1)*stride;i++)prev[i]=0;
    for(int i=t-1;i>=0;i--){
        for(int k=0;k<=D;k++)next[k]=0;
        for(int j=1;j<=a;j++){
            int val=data[i*(a+1)+j];
            int *dst=next+j*stride,*src=prev+j*stride;
            for(int k=0;k<j&&k<=D;k++)dst[k]=dst[k-stride];
            for(int k=j;k<=D;k++)dst[k]=mx(dst[k-stride],val+src[k-j]);
        }
        int *tmp=prev;prev=next;next=tmp;
    }
    for(int k=0;k<=D;k++)result[k]=prev[a*stride+k];
    return 0;
}
struct Forecast {
 int Q,H,D,z,m,o,mode[10],*scratch;
 int factor,fee,L,h,K,reserve;
 int full;
 int marks[72];
 int good[72][70];
 void orient(int sign){
   full=0;
   for(int d=2;d<m+2;d++)if(mode[d]>=0)full|=1<<d;
   for(int c=1-Q;c<Q;c++){
     int mask=0;
     for(int d=2;d<m+2;d++)if(mode[d]>=0&&(sign*c-mode[d])%d==0)mask|=1<<d;
     marks[c+Q]=mask;
   }
   for(int c=Q-1;c>=1-Q;c--)for(int f=1;f<70;f++){
     good[c+Q][f]=marks[c+Q]|(c+f<Q?good[c+f+Q][f]:0);
   }
 }
 int clip(int l,int low,int high,int size){
   int best=100000;
   int virtualone=(low<=l+o&&high>l);
   for(int t=2;t<=size-3;t++){
     int price=size-2-t-virtualone;
     if(price>0)best=mn(best,l/t+o/price);
   }
   return best;
 }
 struct Paths {
    int t,l,f,groups,q,add;
    int data[36][8],length[36];
    int gcd(int x,int y){while(y){int r=x%y;x=y;y=r;}return x;}
    void reset(int x,int gap,int side,int free){
        t=x;f=gap;l=side;groups=0;add=free;
    }
    int put(int x){
        if(x*t>l)return add+groups;
        for(int i=0;i<groups;i++){
           bool ok=true;
           for(int j=0;j<length[i];j++){
               int y=data[i][j],d=y/gcd(x,y);
               if(d>t||d*x==f){ok=false;break;}
           }
           if(ok&&length[i]<8){data[i][length[i]++]=x;return add+groups;}
        }
        data[groups][0]=x;length[groups++]=1;return add+groups;
    }
 };
 int chi(int low,int R,int top){
    if(2*low>top)return 1;
    int best=1;
    for(int t=low;t<=top;t++){
       bool seen[71]={};int count=0;
       for(int d=low;d<=t;d++)if(t%d==0){
           for(int u=d;u<=R;u+=d)if(!seen[u]){seen[u]=true;count++;}
       }
       best=mx(best,count);
    }
    return best;
 }
 int side(int A,int T,int r,int s,int rev,int *out){
    const int width=T-Q;
    if(!width){for(int i=0;i<=D;i++)out[i]=0;return 0;}
    orient(rev?-1:1);
    const int a=Q-r-1,b=Q-s-1;
    int cells[71][35],data[2500],top=0;
    int lim[36]={};
    for(int i=r+1;i<Q;i++){
        int w=mn(width,mn(z/(A-i),D/(Q-i)));
        if(!w){lim[i]=width;continue;}
        int R=T-1+i,l=A-1-i;
        int t=chi(T+i-w,R,mx(R,l)+o);
        lim[i]=mn(width,(K-1)*t);
        if(K<h&&w>lim[i]){
           int val=0;
           for(int j=s+1;j<Q&&(i-r)*(j-s)<=H;j++)val+=good[Q-j][i+j]==full;
           int base=mx(0,mn(h,val)-K)*(w-lim[i]);
           int extra=mx(0,val-h)*(mn(w,(h-1)*t)-lim[i]);
           reserve=mx(reserve,base+extra);
        }
    }
    for(int k=1;k<=width;k++){
        bool changed=k==1;
        for(int i=r+1;i<Q;i++)if(lim[i]==k-1)changed=true;
        if(!changed){
            for(int q=0;q<=a;q++)cells[k][q]=cells[k-1][q];
            continue;
        }
        top=0;
        for(int i=r+1;i<Q;i++){
            int f=0;
            for(int j=s+1;j<Q;j++){
                bool active=good[Q-j][i+j]==full;
                if(active)f++;
                data[top++]=active&&(k<=lim[i]||f<=K);
            }
        }
        if(suffix(data,a,b,H,cells[k],scratch))return -1;
    }
    if(factor==2){
        int per[70]={},many[70]={};
        for(int i=r+1;i<Q;i++)for(int j=s+1;j<Q;j++){
            int run=2+(A-1-i+o)/(i+j)+(j+i+j>=T?(T-1-j+o)/(i+j):0);
            if(run<L-1||(i-r)*(j-s)>H||good[Q-j][i+j]!=full)continue;
            int cap=mn(width,mn(z/(A-i),D/(Q-i)));
            if(!cap)continue;
            int g=i+j;
            per[g]=mx(per[g],cap);many[g]++;
        }
        for(int g=1;g<2*Q;g++)fee+=mx(per[g],mn(h,many[g]));
    }
    int roots[70]={},nr=1;
    for(int i=1;i<=mx(r,s);i++){
        if(!rev&&i<=r)roots[nr++]=i;
        if(i<=s)roots[nr++]=-i;
        if(rev&&i<=r)roots[nr++]=i;
    }
    int price=0,corner[35]={},widths[35]={},single[70][35]={};
    bool valid[35]={},mirror[35]={};
    for(int c=1;c<=r;c++){
        widths[c]=mn(width,mn(z/(A-c),D/(Q-c)));
        int y=T+c-widths[c];
        valid[c]=(2*y>mx(A-1-c,T-1+c)+o);
        mirror[c]=(y<=A-1-c+o);
    }
    top=0;
    for(int k=1;k<=width;k++){
        int y=T-k;
        int weights[35]={};
        for(int j=0;j<nr;j++){
            int c=roots[j];
            
            if(c>0){
                int w=mn(width,mn(z/(A-c),D/(Q-c)));
                if(k<=w){
                    int count=0;
                    for(int f=j+1;f<T+c-k&&f<=Q+c+H/c;f++){
                        int bits=good[c+Q][f];
                        if(c-f+Q>0)bits|=marks[c-f+Q];
                        if(bits==full||f>=Q+c)count++;
                    }
                    weights[c]+=k-1;
                    if(valid[c]&&L>=5)count=mn(count,clip(A-1-c,T+c-w,T+c-1,L));
                    single[k][c]=count;
                }
                if(width>w+H/c&&y>Q+H/c)continue;
                
            }
            if((c>0||(c==0&&!rev))&&marks[Q+c]==full){
                for(int a=Q;a<A;a++){
                    int x=a-c,f=y+c;
                    if(x!=f&&(A-1-c)/x+(T-1+c)/f+o>=L-1)corner[c]++;
                }
            }
            Paths packs[6];
            const int f=y+c,l=A-1-c,R=T-1+c;
            int tests=0,all=0,paid=0;
            if(2*f>R){
                for(int t=2;t<=L-2;t++){
                    int exc=(R+o)/f-1;
                    if(t>2||f>l)exc+=(l+o)/f-l/f;
                    int price=L-1-t-exc;
                    if(price>0)packs[tests++].reset(t,f,l,o/price);
                }
            }
            for(int i=Q-1;i>=mx(1,c+1);i--){
                if(c<0&&i<=mn(r,-c-rev))continue;
                int x=i-c;
                if(good[Q+c][x]!=full||x==y+c)continue;
                if(l/x+R/f+o<L-1)continue;
                int cur=++all;
                for(int t=0;t<tests;t++)cur=mn(cur,packs[t].put(x));
                weights[i]+=cur-paid;paid=cur;
            }
        }
        int sum=0;data[top++]=0;
        for(int i=Q-1;i>=1;i--){
            sum+=weights[i];
            data[top++]=factor*sum+cells[k][mn(Q-i,a)];
        }
    }
    const int area=(A-Q)*(T-Q);
    for(int c=0;c<=r;c++){
        int best=0;
        int earlier=c?mn(width,mn(z/(A-c),D/(Q-c))):0;
        for(int ell=0;ell<=o;ell++){
            int a=mx(0,mn(A-Q,A-1-c-(A-1-c+ell)/2));
            int b=mx(0,mn(T-Q,T-1+c-(T-1+c+o-ell)/2));
            best=mx(best,area-a*b+(ell*a+(o-ell)*b)/(L-3));
        }
        price+=mn(corner[c],best);
    }
    for(int i=0;i<=D;i++)out[i]=0;
    int cand[2500],point[1226];
    const int th=8;
    for(int first=1;first<=r+1;first++){
        if(first<=r&&(!valid[first]||single[1][first]<th))continue;
        int upto=first<=r?(h<th?mn(h-1,widths[first]):widths[first]):1;
        for(int num=1;num<=upto;num++){
            if(first<=r&&single[num][first]<th)continue;
            for(int k=1;k<=width;k++){
                int off=(k-1)*Q,sum=0;cand[off]=0;
                for(int a=Q-1;a>=1;a--){
                    if(a<=r){
                        int pay=single[k][a];
                        if(valid[a]){
                            if(k>=h)pay=mn(pay,h);
                            if(a<first||(a==first&&k>num))pay=mn(pay,th-1);
                            if(a>first){
                                int lucky=mx(0,(mirror[first]?3:2)-num);
                                int cap=(mirror[first]?1:0)+clip(A-1-a,T+a-widths[a],T+a-1,th);
                                if(k>lucky)pay=mn(pay,cap);
                            }
                        }
                        sum+=pay;
                    }
                    cand[off+Q-a]=data[off+Q-a]+factor*sum;
                }
            }
            if(layers(cand,width,Q-1,D,point,scratch))return -1;
            for(int i=0;i<=D;i++)out[i]=mx(out[i],point[i]);
        }
    }
    return price;
 }
};
}
extern "C" int beam245(const int *in,int *scratch){
    int A=in[0],T=in[1],Q=in[2],r=in[3],s=in[4],z=in[5],e=in[6],m=in[7];
    if(A+T>70||Q>A||Q>T||Q<2||Q>35||r<0||r>=Q-1||s<0||s>=Q-1||z<0||e<0||m<0||m>8)return -1;
    Forecast f;
    f.Q=Q;f.o=in[8+m];if(f.o<0||f.o>10||f.o*2>=A+T-1)return -4;f.L=in[9+m];f.h=in[10+m];f.K=in[11+m];if(f.K<3||f.K>f.h)return -6;if(f.L<4||f.h<3)return -5;f.scratch=scratch;f.m=m;f.H=e-Q*(r+s)+r*s;
    f.z=mn(z,(A-1)*(T-1)-(Q-1)*(Q-1));f.D=f.z-(A-Q)*(T-Q);
    if(f.D<0||f.H<0||f.D>1225||f.H>1225)return -2;
    for(int i=0;i<m;i++)f.mode[i+2]=in[i+8];
    int result=10000000;
    for(int k=1;k<=2;k++){
        f.reserve=0;f.factor=k;f.fee=(k==2?f.H*f.o:0);
        int l[1226],v[1226],a=f.side(A,T,r,s,0,l),b=f.side(T,A,s,r,1,v),best=0;
        if(a<0||b<0)return -3;
        for(int i=0;i<=f.D;i++)best=mx(best,l[i]+v[f.D-i]);
        result=mn(result,a+b+(best+f.fee+f.reserve)/k);
    }
    return result;
}
