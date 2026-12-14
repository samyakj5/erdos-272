#include "sharp.cpp"
static inline int div2(int v){return v<0?-((1-v)/2):v/2;}
struct Plateau {
    int sum[320],len[320],freq[512],size,peak;
    void pour(){
        while(size>0){
            int i=--size, a=sum[i]/len[i], b=sum[i]%len[i];
            assert(a>=0&&a+1<512);
            freq[a]+=len[i]-b;
            freq[a+1]+=b;
            if(peak<a+1)peak=a+1;
        }
    }
    void put(int v){
        int l=1;
        while(size>0&&sum[size-1]*l<v*len[size-1]){
            --size;
            v+=sum[size];l+=len[size];
        }
        assert(size<320);
        sum[size]=v;len[size]=l;++size;
    }
};
extern "C" int staircharge(int n,int o,int z,int count,int m,int *cells) {
    assert(n>=100&&n<=300&&o>=0&&o<=n&&z>=0&&m>=0&&m<=200);
    Plateau P={};
    int current=0,base=0;
    for(int r=0;r<count;r++){
        int *p=cells+5*r;
        int v=p[0],a=(int)min(p[1]-o,div2(p[2]-o)),q=p[3],group=p[4];
        if(a>0){
            int b=(int)max(a,n+1-o-q-a);
            I f=I(a)*b;
            if(f>z){
                int u=z<=a*(b-a)?z/a:a+b-(int)ceilroot(4*(f-z));
                v=(int)min(v,(o+u)*int(group/1000));
            }
        }
        assert(0<=v&&v<=500);
        int tag=group%1000;
        if(!tag)base+=v;
        else{
            if(tag!=current){P.pour();current=tag;}
            P.put(v);
        }
    }
    P.pour();
    for(int i=P.peak;i>=0&&m>0;i--){
        int b=(int)min(P.freq[i],m);base+=i*b;m-=b;
    }
    return base;
}
