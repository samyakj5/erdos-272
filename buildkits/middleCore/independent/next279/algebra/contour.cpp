// Integer acceleration for contour.py, with local bounds before every array access.
#include "sharp.cpp"
// A simple table of counts avoids sorting potential charges on the paid cells.
extern "C" int outercost(int n,int o,int z,int d,int count,int m,int *cells) {
    assert(n>=100&&n<=300&&o>=0&&o<=n&&z>=0&&d>=2&&d<=12&&m>=0&&m<=200);
    int freq[512]={},largest=0,base=0;
    for(int r=0;r<count;r++){
        int *p=cells+6*r;
        int v=p[0], a=p[1]-o, b=p[2],w=p[3],mul=p[4];
        if(a>0) {
            b=(int)max(a,b);
            I f=I(a)*b;
            if(f>z){
                int u=z<=a*(b-a)?z/a:a+b-(int)ceilroot(4*(f-z));
                v=(int)min(v,(o+u)*w);
            }
        }
        assert(0<=v&&v<512);
        if(p[5])base+=v*mul;
        else {freq[v]+=mul;if(v>largest)largest=v;}
    }
    for(int i=largest;i>=0&&m>0;i--){
        int b=(int)min(freq[i],m);base+=i*b;m-=b;
    }
    return base;
}
