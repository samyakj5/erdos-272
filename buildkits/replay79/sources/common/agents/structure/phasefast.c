/* Integer-only implementation of phaseband4 and flank.reference. */
typedef unsigned __int128 Mask;
static inline int low(int a,int b){return a<b?a:b;}
static inline int high(int a,int b){return a>b?a:b;}
static inline Mask bit(int i){return ((Mask)1)<<i;}
static inline Mask bits(int n){return bit(n)-1;}
static inline int count(Mask m){
    return __builtin_popcountll((unsigned long long)m)+__builtin_popcountll((unsigned long long)(m>>64));
}

static void limits(int A,int B,int z,int e,int *caps){
    int K=A*B;
    int E=z>=K?K:K*e/(K-z);
    int u=A,cost=0;
    caps[0]=A;
    for(int r=1;r<=B;r++){
        cost+=low(u,high(0,A-z/(B-r+1)));
        while(cost>e){
            cost-=low(r,high(0,B-z/(A-u+1)));
            --u;
        }
        caps[r]=low(u,E/r);
    }
}

static int frontier(int A,int B,int z,int u,int m,int d){
    if(m<2)return A;
    int v=u+d;
    if(v<=0)return 0;
    int den=B-v;
    if(u>=0)return low(A,z/den);
    int k=A+u;
    if(k*den>z)return z/den;
    if(m==2)return A;
    return low(A,k+(z-k*den)/(den-d));
}

static Mask candidate(int A,int B,int z,const int *E,const int *G,int x,int d,int L){
    int w=A+B-1;
    int j=x<0?(-x+d-1)/d:0;
    int u=x+j*d;
    int m=u>=w?0:high(0,low(L-j,1+(w-1-u)/d));
    u+=1-A;
    int v=u+(m-1)*d;
    int l,r;
    if(!m){l=A;r=B;}
    else if(u>0){l=A;r=u;}
    else if(v<0){l=-v;r=B;}
    else{l=(-u)%d;r=(d-l)%d;}
    int left=frontier(A,B,z,u,m,d);
    int right=frontier(B,A,z,-v,m,d);
    Mask mask=0;
    if(l<=E[r]){
        mask=bit(w)|bits(left)|(bits(right)<<(w-right));
    }else{
        int start=A-1-E[r],end=B-1-G[l];
        if(start<left)mask=bits(left)&~bits(start);
        if(end<right)mask|=bits(right-end)<<(w-right);
    }
    if(d%2==0 && m>=2){
        for(int k=0;k<m-1;k++){
            int y=u+k*d+d/2;
            if(y<0 && low(l,-y)>E[r])continue;
            if(y>0 && low(r,y)>G[l])continue;
            int valid=1;
            for(int j=0;j<m-1;j++)if(j!=k){
                int t=low(y,u+j*d),h=high(y,u+(j+1)*d);
                if(t>=0 || h<=0 || (A+t)*(B-h)>z){valid=0;break;}
            }
            if(valid)mask|=bit(y+A-1);
        }
    }
    return mask;
}

static int score(int n,int d,int w,const Mask *m){
    int b=1+(n-1)/d;
    Mask top=bits(w),all=0;
    for(int r=0;r<d;r++)all|=m[r];
    int ext=(all>>w)?n-w:0;
    if(!all)return 0;
    all&=top;
    int uniq=count(all)+ext,best=d>=3?low(3*b,uniq):0;
    if(best==uniq)return best;
    Mask base=0;
    for(int j=0;j<w;j+=d)base|=bit(j);
    for(int r=0;r<d;r++){
        Mask R=(base<<r)&top;
        int inner=count((m[r]&top)|(all&R));
        int extra=(m[r]>>w)?ext:low(ext,b-count(R));
        best=high(best,inner+extra);
    }
    return best;
}
int masks(int n,int L,int A,int B,int z,int e,int *out){
    if(n<3 || n>96 || L<4 || L>n || z<0 || z>10000 || e<0 || e>10000)return 0;
    int w=A+B-1,o=n-w,E[98],G[98];
    int valid=A>=1&&B>=1&&w<=n;
    if(valid){limits(A,B,z,e,E);limits(B,A,z,e,G);}
    for(int d=1;d<=(n-1)/(L-1);d++){
        if(!valid || (d==1&&o>4)){
            out[2*d]=out[2*d+1]=n;continue;
        }
        Mask first[98]={0},second[98]={0},rows[200]={0};
        int span=(L-1)*d;
        for(int x=-o;x<n-span;x++){
            int r=(x%d+d)%d;
            Mask m=candidate(A,B,z,E,G,x,d,L);
            if(!m)continue;
            first[r]|=m;
            if(1+(n-1)/d>=2*L-2){
                for(int j=(L-2)*d;j<=x+o&&j<n-span;j+=d){
                    Mask shared=m&rows[x+o-j];
                    if(j>=span)second[r]|=shared;
                    else if(d%2==0){
                        int u=x+d/2;
                        second[r]|=shared&bit(0<=u&&u<w?u:w);
                    }
                }
                rows[x+o]=m;
            }
        }
        out[2*d]=score(n,d,w,first);
        out[2*d+1]=score(n,d,w,second);
    }
    return 1;
}
static int root(int n){
    int lo=0,hi=400;
    while(hi-lo>1){
        int m=(lo+hi)/2;
        if(m*m>=n)hi=m;else lo=m;
    }
    return n?hi:0;
}
/* Pool consecutive averages as in the scalar envelope computation. */
int stairs(int n,int o,int z,int countRows,int rem,const int *cells){
    if(n<3||n>96||o<0||o>n||z<0||z>10000||rem<0||rem>500)return -1;
    int sum[256],len[256],freq[512]={0},cur=0,used=0,base=0;
    for(int r=0;r<=countRows;r++){
        int tag=r==countRows?-1:cells[5*r+4]%1000;
        if(tag&&tag!=cur){
            for(int i=0;i<used;i++){
                int a=sum[i]/len[i],b=sum[i]%len[i];
                if(a<0||a>=511)return -1;
                freq[a]+=len[i]-b;
                freq[a+1]+=b;
            }
            used=0;cur=tag;
        }
        if(r==countRows)break;
        const int *p=cells+5*r;
        int v=p[0],h=p[2]-o;
        int a=low(p[1]-o,h<0?-((1-h)/2):h/2);
        int b=high(a,n+1-o-p[3]-a);
        if(a>0&&a*b>z){
            int u=z<=a*(b-a)?z/a:a+b-root(4*(a*b-z));
            v=low(v,(o+u)*(p[4]/1000));
        }
        if(v<0||v>=511)return -1;
        if(!tag){base+=v;continue;}
        int l=1;
        while(used&&sum[used-1]*l<v*len[used-1]){
            --used;v+=sum[used];l+=len[used];
        }
        if(used>=256)return -1;
        sum[used]=v;len[used]=l;++used;
    }
    for(int i=511;i>0&&rem;i--){
        int b=low(rem,freq[i]);base+=b*i;rem-=b;
    }
    return base;
}
